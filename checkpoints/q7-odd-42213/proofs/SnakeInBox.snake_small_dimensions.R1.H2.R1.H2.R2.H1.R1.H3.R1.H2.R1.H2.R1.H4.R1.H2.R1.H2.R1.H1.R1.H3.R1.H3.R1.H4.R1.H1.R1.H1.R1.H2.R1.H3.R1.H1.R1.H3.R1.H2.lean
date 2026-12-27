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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473719) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 15772336214) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672815) (lf 107598678076771388835266596)) (node (node (lf 756683911430455428) (lf 3457393) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288703013) (lf 56630687883271) (lf 62129856897071)) (node (node (lf 12147990677) (lf 131951865233436) (lf 12147990677) (lf 12147990677)) (lf 132504104607889) (lf 16040714439) (lf 8389566565)) (node (node (lf 8191210140627843104910) (lf 138549740404776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1116998273120780456) (lf 1794259) (lf 1157561459784024256))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 131956697071716) (lf 96218610196615) (lf 96218610196615)) (lf 35738356260913) (lf 131407143297191)) (node (node (lf 9961593105863934074886) (lf 3375485) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433647) (lf 14027366537) (lf 62129856946257)) (node (node (lf 118209782145171) (lf 15771877406) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 14027448465) (lf 17181909176)) (node (node (lf 35736342732817) (lf 105565330604086) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026781) (lf 2072733) (lf 3178765))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 1032299) (lf 57727649128487) (lf 57727649128487)) (lf 106115557105825) (lf 1925227)) (node (node (lf 97317584773257) (lf 9663963152) (lf 97317584773257) (lf 97317584773257)) (lf 16040583343) (lf 1925327) (lf 141303419117745)) (node (node (lf 1261025489326342152) (lf 14362001443) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 1499191) (lf 1761491) (lf 1711436586065756268)) (node (node (lf 1008911880453079196) (lf 123158187999296) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 95509714816837451367415836) (lf 123710025195679) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3424613) (lf 13355901063) (lf 13355901063)) (lf 828759099802173604) (lf 1614019) (lf 68726792429613)) (node (node (lf 12013723795) (lf 9664708624) (lf 12013723795) (lf 12013723795)) (lf 91882494582086001678942224) (lf 1679501) (lf 1007699)) (node (node (lf 10478020867438799962124) (lf 16912769148) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 855785096552530070) (lf 52232641372183) (lf 14093884496544365527102)) (node (node (lf 55528894308389) (lf 15436636262) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 15101321377) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 14362329174) (lf 1368103) (lf 1368103)) (lf 96114251522628260181950494) (lf 125909249589412)) (node (node (lf 42333143965709) (lf 3391859) (lf 42333143965709) (lf 42333143965709)) (lf 7315234853) (lf 13893165191) (lf 69826438291503)) (node (node (lf 2080563219) (lf 10603487262) (lf 2080563219) (lf 2080563219)) (lf 1466419) (lf 16040714383) (lf 8121147495)) (node (node (lf 2214846493) (lf 12080144436) (lf 2214846493) (lf 2214846493)) (lf 4228341787) (lf 14967070875) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 127004935774343) (lf 15435915366) (lf 127004935774343) (lf 127004935774343)) (lf 1441187619047702560) (lf 130857387475110)) (node (node (lf 96217938927759) (lf 3473789) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 13289160840) (lf 62129722695729)) (node (node (lf 118209782145159) (lf 10604232734) (lf 118209782145159) (lf 118209782145159)) (lf 11363716799950764785684) (lf 16174948557) (lf 2056315)) (node (node (lf 6509830161) (lf 123157516910646) (lf 6509830161) (lf 6509830161)) (lf 68723570860061) (lf 69825498701915) (lf 3293455))) (node (node (node (lf 4764803079) (lf 3293529) (lf 4764803079) (lf 4764803079)) (node (lf 10920940888539839889416) (lf 16107159664) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 141300197695649) (lf 1007723)) (node (node (lf 7674638247921714299016) (lf 100065222246416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 1679437) (lf 9445818464107209818288)) (node (node (lf 10404369013426366930962) (lf 15301640227) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437512784544503578662) (lf 14430134419) (lf 14020088513050675347516)) (node (node (lf 303139) (lf 15772155968) (lf 303139) (lf 303139)) (lf 103916399665309) (lf 122610245099679) (lf 3178789))) (node (node (node (lf 2751537159) (lf 3359079) (lf 2751537159) (lf 2751537159)) (lf 828759099802157192) (lf 1613893) (lf 132507057823917)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 6376005711) (lf 679987)) (node (node (lf 10805813397) (lf 100066832859176) (lf 10805813397) (lf 10805813397)) (lf 106115288719541) (lf 122060220809366) (lf 141304224751841)) (node (node (lf 88253503491431971867082756) (lf 16107044931) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244535) (lf 17248821409) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 15772418144) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 57731273252903)) (node (node (lf 95117487743109) (lf 3375481) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 127008023109831) (lf 132507191861423)) (node (node (lf 5838725143) (lf 100066161770526) (lf 5838725143) (lf 5838725143)) (lf 3959873587) (lf 53331750412305) (lf 8523800663)) (node (node (lf 2214846481) (lf 125356405981236) (lf 2214846481) (lf 2214846481)) (lf 12819325107) (lf 1794205) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 138553901154406) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421857) (lf 57731273498665)) (node (node (lf 113811198697607) (lf 3383707) (lf 113811198697607) (lf 113811198697607)) (lf 7449468943) (lf 745551) (lf 13577312605488242360368)) (node (node (lf 2214780949) (lf 12080930868) (lf 2214780949) (lf 2214780949)) (lf 101716973740197) (lf 16175079633) (lf 8523833435)) (node (node (lf 106113677910173) (lf 15772074038) (lf 106113677910173) (lf 106113677910173)) (lf 35738221912093) (lf 69825498701855) (lf 3408153))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (lf 101716705222823) (lf 9445602264933595480224) (lf 2056427)) (node (node (lf 1204243) (lf 123154966773776) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 7315497029) (lf 1007733)) (node (node (lf 120407194837147) (lf 1925155) (lf 120407194837147) (lf 120407194837147)) (lf 93696104730988573316399126) (lf 1613973) (lf 17249050861)) (node (node (lf 1351843) (lf 12885934144) (lf 1351843) (lf 1351843)) (lf 139101174472885) (lf 1008928926708908190) (lf 3227943))) (node (node (node (lf 9740061023700435124228) (lf 3539303) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532077) (lf 13758931077) (lf 139104127590573)) (node (node (lf 3557007381) (lf 10469531676) (lf 3557007381) (lf 3557007381)) (lf 106114751766697) (lf 5302181903) (lf 2056371)) (node (node (lf 6936696433977169445004) (lf 117659019165736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184567) (lf 8120967255) (lf 141304224555201)) (node (node (lf 125905692598437) (lf 16912449603) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 106993846205060452603936802) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 15033417824) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 864796144299327662) (lf 108203214755541699262988326)) (node (node (lf 918828892453707908) (lf 3473785) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 8486466157489704943750) (lf 1080995317913600174)) (node (node (lf 47832446984211) (lf 117658348077086) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 12396644407632502292496) (lf 7986667575)) (node (node (lf 53330676293663) (lf 131953475846196) (lf 53330676293663) (lf 53330676293663)) (lf 16845856923) (lf 1843357) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 16643981419) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 66528037642341)) (node (node (lf 44533509398543) (lf 3506559) (lf 44533509398543) (lf 44533509398543)) (lf 16040468655) (lf 1794253) (lf 141303419363537)) (node (node (lf 270359) (lf 12886237248) (lf 270359) (lf 270359)) (lf 846777897163571348) (lf 8855446076609906966672) (lf 16980598971)) (node (node (lf 123708011454623) (lf 12214845494) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810925) (lf 69825364418591) (lf 3277083))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (lf 97318121808009) (lf 565315) (lf 62129722662957)) (node (node (lf 10134659219) (lf 15771762704) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 15906513101) (lf 1007735)) (node (node (lf 981886983818403986) (lf 16107462768) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107859607) (lf 6376054855) (lf 69826438225983)) (node (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (lf 103915996946589) (lf 6510338129) (lf 3424553))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 15369609413) (lf 9298226494919463764140)) (node (node (lf 10537312403) (lf 125354795368476) (lf 10537312403) (lf 10537312403)) (lf 132503030833297) (lf 14966989007) (lf 137454121795762)) (node (node (lf 122606218043535) (lf 11275165736) (lf 122606218043535) (lf 122606218043535)) (lf 136901614280873) (lf 189124053827670) (lf 141303419248833)) (node (node (lf 99517413499013) (lf 123159664394326) (lf 99517413499013) (lf 99517413499013)) (lf 69823350956063) (lf 59930430971941) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 107598678076773038304034852)) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (lf 4094042157) (lf 12027664488512300269574) (lf 69826572574799)) (node (node (lf 12147925125) (lf 136349911810076) (lf 12147925125) (lf 12147925125)) (lf 7084346957107568115856) (lf 13893165199) (lf 8389566517)) (node (node (lf 8191210140627843072142) (lf 11275321384) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1116998273120764072) (lf 2056411) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260897) (lf 130857387704518)) (node (node (lf 9961593105864873598982) (lf 3391869) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288719399) (lf 13960265924) (lf 62129856946225)) (node (node (lf 100615985488007) (lf 131951999451166) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 132506252353743) (lf 17181909176)) (node (node (lf 53328528777233) (lf 12214362166) (lf 53328528777233) (lf 53328528777233)) (lf 68723839311931) (lf 16980222109) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 1925246) (lf 57727649128485) (lf 57727649128485)) (lf 141300197728433) (lf 893035)) (node (node (lf 114910844690577) (lf 10939924496) (lf 114910844690577) (lf 114910844690577)) (lf 16040452239) (lf 1794243) (lf 1153054011731837136)) (node (node (lf 17044376608787) (lf 14362632278) (lf 17044376608787) (lf 17044376608787)) (lf 34638307680295) (lf 1794259) (lf 14020088513050675347516)) (node (node (lf 1008911880453079184) (lf 125357211287616) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115557187765) (lf 123710025162959) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (lf 792726454291169416) (lf 1630403) (lf 110016824881924623630434348)) (node (node (lf 14161207443) (lf 86871887822876) (lf 14161207443) (lf 14161207443)) (lf 91882494649641645491191824) (lf 15906480269) (lf 1007667)) (node (node (lf 10478020867438799912972) (lf 1032227) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 828762948696850582) (lf 103367511432038389123694614) (lf 14093884494345342271550)) (node (node (lf 55528088969221) (lf 1925187) (lf 55528088969221) (lf 55528088969221)) (lf 9298023808194401632412) (lf 141302345490641) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 125359358771296) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 1062975421309026468)) (node (node (lf 9887797121270329483268) (lf 3424627) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 15503909063) (lf 110620845065368920025317422)) (node (node (lf 3691175955) (lf 10940039198) (lf 3691175955) (lf 3691175955)) (lf 3691421747) (lf 8781650092566125265038) (lf 8121147479)) (node (node (lf 18144022470673) (lf 13087703092) (lf 18144022470673) (lf 18144022470673)) (lf 12819341499) (lf 1843419) (lf 3252619))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 15772467302) (lf 100617059360903) (lf 100617059360903)) (lf 1441187619047604256) (lf 1071983720075411622)) (node (node (lf 113810124972175) (lf 3506557) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 13960265864) (lf 62129722499121)) (node (node (lf 819742003734659206) (lf 11274616867) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363716796102272647188) (lf 14027432081) (lf 8523849851)) (node (node (lf 6510092321) (lf 125356540198966) (lf 6510092321) (lf 6510092321)) (lf 35738221977645) (lf 69825498701911) (lf 3326223))) (node (node (node (lf 2617368583) (lf 3211615) (lf 2617368583) (lf 2617368583)) (node (lf 10920940892388331929608) (lf 138555109113976) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7121298999747529801888) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 105562780467216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 5436448837) (lf 1153054011731607728)) (node (node (lf 10404369013426501148690) (lf 15302156388) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437512784544503578646) (lf 14698569875) (lf 1711436585663037500)) (node (node (lf 319523) (lf 131954281152576) (lf 319523) (lf 319523)) (lf 139100906021045) (lf 122609976598687) (lf 3227941))) (node (node (node (lf 1140924421) (lf 3408231) (lf 1140924421) (lf 1140924421)) (lf 10994736881380318609442) (lf 1459208065340948484) (lf 139104396091565)) (node (node (lf 1946329107) (lf 98966515908636) (lf 1946329107) (lf 1946329107)) (lf 106114751783057) (lf 7449747535) (lf 111830139851395718072385586)) (node (node (lf 12684894365) (lf 105564391079976) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 118211594469526) (lf 141304224751809)) (node (node (lf 88255274378863047984037892) (lf 16107724912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 1153045214564843680) (lf 3326251)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 56627600613383) (lf 131956428636256) (lf 56627600613383) (lf 56627600613383)) (lf 106115691307167) (lf 56631493189671)) (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 118211393151111) (lf 131407143362735)) (node (node (lf 3691175943) (lf 105563719991326) (lf 3691175943) (lf 3691175943)) (lf 3691405331) (lf 62128917192781) (lf 8523800631)) (node (node (lf 4362346527) (lf 126455917625396) (lf 4362346527) (lf 4362346527)) (lf 12819325083) (lf 16980336797) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 15436071014) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 141300197744829) (lf 66528037642343)) (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (lf 11879702695) (lf 12175328519692063703106) (lf 13577312604388730732592)) (node (node (lf 1543675913) (lf 12214255651) (lf 1543675913) (lf 1543675913)) (lf 103916265447573) (lf 15101206673) (lf 8523833403)) (node (node (lf 123705863954589) (lf 131953610063926) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311917) (lf 69825364451415) (lf 3424537))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (lf 97318121824393) (lf 9445602264933327044768) (lf 1941613)) (node (node (lf 1543675923) (lf 125353990062096) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 7315496973) (lf 958563)) (node (node (lf 102815008776339) (lf 1335403) (lf 102815008776339) (lf 102815008776339)) (lf 101717107957927) (lf 14094467220) (lf 17249050813)) (node (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (lf 106115557073053) (lf 1008928926440472734) (lf 3309863))) (node (node (node (lf 92918464454791) (lf 3342701) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 1876165) (lf 130307497500845)) (node (node (lf 3556941829) (lf 13087506460) (lf 3556941829) (lf 3556941829)) (lf 97318390276241) (lf 7449862223) (lf 1859795)) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 794711) (lf 141303956250849)) (node (node (lf 99517145063557) (lf 16913031292) (lf 99517145063557) (lf 99517145063557)) (lf 69823350956087) (lf 15504023779) (lf 3424565)))) (node (node (node (node (lf 873787397950718084) (lf 3522881) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 126459138850916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 864796144299262110) (lf 108203214782563847118569510)) (node (node (lf 17043571204103) (lf 3539321) (lf 17043571204103) (lf 17043571204103)) (lf 12684992653) (lf 14027382981) (lf 1076488969238724782)) (node (node (lf 47832447049751) (lf 123155906297886) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 12396716465226540220432) (lf 2039929)) (node (node (lf 2214830097) (lf 136351522422836) (lf 2214830097) (lf 2214830097)) (lf 9224227824150620029082) (lf 15101173917) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 16644923512) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744817) (lf 62129454227497)) (node (node (lf 82208726765350394861289480) (lf 3539327) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12819226791) (lf 1925325) (lf 141303419363505)) (node (node (lf 188425) (lf 1597475) (lf 188425) (lf 188425)) (lf 828761849185206420) (lf 1728595) (lf 16846119099)) (node (node (lf 123708011454621) (lf 12885450816) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 69825364353055) (lf 3293467))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 581699) (lf 68727060930637)) (node (node (lf 10403094675) (lf 131951059927056) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 1679557) (lf 974931)) (node (node (lf 1286173) (lf 16643981347) (lf 1286173) (lf 1286173)) (lf 105015642841239) (lf 6376054807) (lf 14093884496544902529118)) (node (node (lf 29140078370853) (lf 15301640259) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 1585320401457250336) (lf 3457321))) (node (node (node (lf 9731907717) (lf 3375473) (lf 9731907717) (lf 9731907717)) (lf 1532067) (lf 15369543813) (lf 1957999)) (node (node (lf 12147925139) (lf 126454307012636) (lf 12147925139) (lf 12147925139)) (lf 106114751733905) (lf 16040730831) (lf 8389599349)) (node (node (lf 7010483411371519295630) (lf 15771959336) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136902151184553) (lf 1794139) (lf 1157563659344281792)) (node (node (lf 125906229502117) (lf 125358687682646) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705591) (lf 107598678076773038304280644) (lf 3359031))))) (node (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 136353804124246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216607263) (lf 129757741859012)) (node (node (lf 15944059559941) (lf 3539313) (lf 15944059559941) (lf 15944059559941)) (lf 7315267629) (lf 14430101703) (lf 69826572574767)) (node (node (lf 810733704834072708) (lf 138548935098396) (lf 810733704834072708) (lf 810733704834072708)) (lf 8855301943827497320616) (lf 16040845519) (lf 7852564533)) (node (node (lf 8191210140077751713934) (lf 100067638165556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228358203) (lf 1794203) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707719) (lf 138553766936676) (lf 100616656707719) (lf 100616656707719)) (lf 35738221944865) (lf 130857387704486)) (node (node (lf 87420906365063) (lf 3416479) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 114362498449544) (lf 62129856913457)) (node (node (lf 118208171532423) (lf 136350046027806) (lf 118208171532423) (lf 118208171532423)) (lf 11363464594523139899412) (lf 132505178595473) (lf 2039992)) (node (node (lf 53330676293661) (lf 13087719478) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 1135030266031079580) (lf 3211535))) (node (node (node (lf 1543577607) (lf 3211609) (lf 1543577607) (lf 1543577607)) (node (lf 10920688686960707141640) (lf 136355548954736) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115288670369) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 92368640737296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 1925339) (lf 1153054011731837104)) (node (node (lf 32437673631771) (lf 15033172003) (lf 32437673631771) (lf 32437673631771)) (lf 34638307581975) (lf 1728659) (lf 1711436586065756220)) (node (node (lf 1008911880453062800) (lf 126456722931776) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115557187741) (lf 123710025162911) (lf 3490079))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 828755251310133384) (lf 1728707) (lf 139104396091621)) (node (node (lf 12013756563) (lf 10469269532) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 1695823) (lf 811091)) (node (node (lf 10537361557) (lf 1335422) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 122609976533143) (lf 115457101795695841518534718)) (node (node (lf 55528894341157) (lf 1597547) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 17248821457) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 126458870415456) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 129757741613220)) (node (node (lf 9887797121271134789636) (lf 3539315) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686309) (lf 14430036103) (lf 132507192058063)) (node (node (lf 2080563207) (lf 92369580261406) (lf 2080563207) (lf 2080563207)) (lf 3959857203) (lf 1712209) (lf 8121147447)) (node (node (lf 35736342749213) (lf 117659824472116) (lf 35736342749213) (lf 35736342749213)) (lf 12685107355) (lf 16980386011) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 131956831289446) (lf 127005875364007) (lf 127005875364007)) (lf 1441187618913386528) (lf 62129454243941)) (node (node (lf 113811198713999) (lf 3539325) (lf 113811198713999) (lf 113811198713999)) (lf 7449468967) (lf 13960249480) (lf 13577312605488510992464)) (node (node (lf 963857191810515078) (lf 11275624488) (lf 963857191810515078) (lf 963857191810515078)) (lf 93091568025196665124454420) (lf 132506252353741) (lf 8389615707)) (node (node (lf 53330676293649) (lf 126456051843126) (lf 53330676293649) (lf 53330676293649)) (lf 35738221977629) (lf 53332690001951) (lf 3457297))) (node (node (node (lf 4764852231) (lf 3244383) (lf 4764852231) (lf 4764852231)) (node (lf 10920940892388331913224) (lf 16644030584) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 9445602264933595545776) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 13087408144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 7315529805) (lf 1153054011597390000)) (node (node (lf 87421711769747) (lf 15435874339) (lf 87421711769747) (lf 87421711769747)) (lf 11437512780695877238806) (lf 1728709) (lf 17249050875)) (node (node (lf 417827) (lf 136352327729216) (lf 417827) (lf 417827)) (lf 106115557138605) (lf 1008928926708973774) (lf 3309861))) (node (node (node (lf 2751537157) (lf 3424615) (lf 2751537157) (lf 2751537157)) (lf 1433773) (lf 1679557) (lf 132507057627309)) (node (node (lf 3556941843) (lf 100066027552796) (lf 3556941843) (lf 3556941843)) (lf 132504104607919) (lf 5436465167) (lf 2056419)) (node (node (lf 10537312397) (lf 11274838056) (lf 10537312397) (lf 10537312397)) (lf 136901614297269) (lf 122060220711062) (lf 141304224686305)) (node (node (lf 99517413531813) (lf 16643981379) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 1859683) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 136354475212896) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 108203214782563847118798918)) (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 127007486173319) (lf 1080995317913796814)) (node (node (lf 5838659591) (lf 10603749406) (lf 5838659591) (lf 5838659591)) (lf 12282405043) (lf 53331750395921) (lf 7986798679)) (node (node (lf 6509830175) (lf 12080472116) (lf 6509830175) (lf 6509830175)) (lf 16845889723) (lf 1843405) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 16107044971) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691389105) (lf 62129454243881)) (node (node (lf 927837190414786694) (lf 3441023) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 1695949) (lf 141303419363565)) (node (node (lf 188437) (lf 12215148598) (lf 188437) (lf 188437)) (lf 101716973625493) (lf 16174948497) (lf 8255135803)) (node (node (lf 106113677910161) (lf 136351656640566) (lf 106113677910161) (lf 106113677910161)) (lf 68723839311901) (lf 69825364451359) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (lf 101716168335497) (lf 9445602263833815416992) (lf 68727060930661)) (node (node (lf 1812111379) (lf 126453501706256) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 14027432133) (lf 958547)) (node (node (lf 120407194820755) (lf 1925283) (lf 120407194820755) (lf 120407194820755)) (lf 101717107957911) (lf 1761367) (lf 16980484285)) (node (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (lf 139101174472877) (lf 1004422578034032798) (lf 3375401))) (node (node (node (lf 9731907719) (lf 3211631) (lf 9731907719) (lf 9731907719)) (lf 1433763) (lf 1613957) (lf 8855504637150434525356)) (node (node (lf 29139004465157) (lf 117658213859356) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766673) (lf 7449731087) (lf 1859763)) (node (node (lf 86441664369572614550798358) (lf 125355600674856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288703145) (lf 991319) (lf 141303956250817)) (node (node (lf 125906229469349) (lf 1032259) (lf 125906229469349) (lf 125906229469349)) (lf 35738356146207) (lf 8634112179769926238370) (lf 3473717)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 15301697636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 860289795624386718) (lf 108203214782563297027211302)) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 13356277897) (lf 1974385)) (node (node (lf 100615985488019) (lf 125354929586206) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 15101206735) (lf 1693419988264583272)) (node (node (lf 4362346525) (lf 138550545711156) (lf 4362346525) (lf 4362346525)) (lf 1548349) (lf 2072781) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3293521) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 16912449643) (lf 22542605918217) (lf 22542605918217)) (lf 106115557171377) (lf 66527500738601)) (node (node (lf 82209907429036952849072136) (lf 85771570872336) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452263) (lf 1695939) (lf 141303419347153)) (node (node (lf 270357) (lf 1335363) (lf 270357) (lf 270357)) (lf 846776247694688404) (lf 6107586579) (lf 1135045110511911098)) (node (node (lf 123708011454609) (lf 13087801408) (lf 123708011454609) (lf 123708011454609)) (lf 68723570745373) (lf 105784551419033653416149022) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3375461) (lf 11208351879) (lf 11208351879)) (lf 101716705222793) (lf 680003) (lf 68727060930605)) (node (node (lf 12013707411) (lf 136349106503696) (lf 12013707411) (lf 12013707411)) (lf 62125695639569) (lf 15906480325) (lf 974899)) (node (node (lf 33537051025429) (lf 16644333688) (lf 33537051025429) (lf 33537051025429)) (lf 105015642742935) (lf 5839052823) (lf 14093884496544902529086)) (node (node (lf 55528357437477) (lf 15302418532) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 15101321425) (lf 3506473))) (node (node (node (lf 11342520453) (lf 3408241) (lf 11342520453) (lf 11342520453)) (lf 1925307) (lf 1630279) (lf 69826572574823)) (node (node (lf 99516339626117) (lf 10469859356) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607913) (lf 14027448463) (lf 8121131109)) (node (node (lf 8191075032088930599054) (lf 131952670539816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 864792845495992488) (lf 6376087635) (lf 1157563659344150720)) (node (node (lf 125905692565637) (lf 126458199326806) (lf 125905692565637) (lf 125905692565637)) (lf 69823216705567) (lf 107598678076773038304280612) (lf 3408183))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178813) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 138552827412566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96111964126363120197550110) (lf 129757741858980)) (node (node (lf 24740957921293) (lf 3359091) (lf 24740957921293) (lf 24740957921293)) (lf 4094009381) (lf 15503843527) (lf 69826438291535)) (node (node (lf 1237015) (lf 10470015004) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 14966972559) (lf 8523817079)) (node (node (lf 1318945) (lf 105565196386356) (lf 1318945) (lf 1318945)) (lf 4094124083) (lf 16846151899) (lf 3195139))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 15301853284) (lf 127005875314855) (lf 127005875314855)) (lf 1441187619047702576) (lf 127008761233574)) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (lf 3288719375) (lf 114362498449544) (lf 62129856716849)) (node (node (lf 118209782210711) (lf 138549069316126) (lf 118209782210711) (lf 118209782210711)) (lf 11363716799950764785700) (lf 15101206733) (lf 17181909176)) (node (node (lf 4362346513) (lf 117659958689846) (lf 4362346513) (lf 4362346513)) (lf 68723570860085) (lf 1826911) (lf 3244303))) (node (node (node (lf 2617319431) (lf 3227993) (lf 2617319431) (lf 2617319431)) (node (lf 10920940892388331929636) (lf 138554572243056) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 141300197695665) (lf 876643)) (node (node (lf 7674566190327676371080) (lf 98965710602256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 1053962173398220994) (lf 1085498367919390896)) (node (node (lf 50029859676187) (lf 15033720928) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579116744491030) (lf 14698602707) (lf 1711436586065690684)) (node (node (lf 1335331) (lf 12885778496) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 123710025097375) (lf 3522847))) (node (node (node (lf 1140924423) (lf 3539301) (lf 1140924423) (lf 1140924423)) (lf 828759099802173576) (lf 1859779) (lf 132507057823949)) (node (node (lf 7748434236364146507923) (lf 10940022812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 5436465223) (lf 811059)) (node (node (lf 12684861595) (lf 98967321215016) (lf 12684861595) (lf 12684861595)) (lf 855784546461073558) (lf 122060220809414) (lf 141304224751857)) (node (node (lf 55528894275589) (lf 1925315) (lf 55528894275589) (lf 55528894275589)) (lf 1564735) (lf 15101206689) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 30239321546759) (lf 15033262176) (lf 30239321546759) (lf 30239321546759)) (lf 106115691372719) (lf 1892455)) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 15503777927) (lf 132507192058031)) (node (node (lf 3691241495) (lf 98966650126366) (lf 3691241495) (lf 3691241495)) (lf 3557187603) (lf 62128917192783) (lf 8523800679)) (node (node (lf 53328528793629) (lf 123157382692916) (lf 53328528793629) (lf 53328528793629)) (lf 16845873339) (lf 2072795) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298439) (lf 136354877866086) (lf 127005875298439) (lf 127005875298439)) (lf 106115691421873) (lf 66527500755045)) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (lf 7449600047) (lf 745549) (lf 13577312605488510992432)) (node (node (lf 963870385950048390) (lf 12080021539) (lf 963870385950048390) (lf 963870385950048390)) (lf 11363716799950764670996) (lf 132505178579089) (lf 8389615675)) (node (node (lf 88521357631633) (lf 12214689846) (lf 88521357631633) (lf 88521357631633)) (lf 68723839311925) (lf 69825498701903) (lf 3375385))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335525) (lf 16912466044) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 117657408552976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 5436448781) (lf 974965)) (node (node (lf 102815008792731) (lf 15436374118) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503480342) (lf 1728661) (lf 16980599021)) (node (node (lf 811043) (lf 138551351017536) (lf 811043) (lf 811043)) (lf 106115557138589) (lf 1008928926708973726) (lf 3211559))) (node (node (node (lf 2751602697) (lf 3457383) (lf 2751602697) (lf 2751602697)) (lf 1417379) (lf 15369609413) (lf 139104127590605)) (node (node (lf 1946329093) (lf 105563585773596) (lf 1946329093) (lf 1946329093)) (lf 132503030849681) (lf 7449731143) (lf 2056403)) (node (node (lf 12684861581) (lf 13087604776) (lf 12684861581) (lf 12684861581)) (lf 106115288719529) (lf 999917328870719638) (lf 141304224686273)) (node (node (lf 95119098552453) (lf 16644595832) (lf 95119098552453) (lf 95119098552453)) (lf 35738356211759) (lf 6913040483) (lf 3375413)))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 56628540137479) (lf 138553498501216) (lf 56628540137479) (lf 56628540137479)) (lf 105015642808479) (lf 108203214782563847118798886)) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (lf 11611185293) (lf 127008023044231) (lf 1080995317913796782)) (node (node (lf 5838921751) (lf 13087522846) (lf 5838921751) (lf 5838921751)) (lf 12550840499) (lf 62128917192721) (lf 7986798647)) (node (node (lf 35736342749201) (lf 15772057652) (lf 35736342749201) (lf 35736342749201)) (lf 12550824091) (lf 2072801) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 16108052592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744825) (lf 66527500754985)) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 11879702671) (lf 1679555) (lf 132507192107217)) (node (node (lf 2214780937) (lf 12885426211) (lf 2214780937) (lf 2214780937)) (lf 846777897163571364) (lf 132506252353681) (lf 16980599003)) (node (node (lf 123705863954577) (lf 138550679928886) (lf 123705863954577) (lf 123705863954577)) (lf 33538661785629) (lf 69825364418639) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (lf 101716705222821) (lf 1597507) (lf 62129722662989)) (node (node (lf 3422773267) (lf 9664552976) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 1712333) (lf 958515)) (node (node (lf 981871590655615122) (lf 16107044899) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 6376054867) (lf 1153060609606910140)) (node (node (lf 1859747) (lf 15033172035) (lf 1859747) (lf 1859747)) (lf 139101174472861) (lf 1843297) (lf 3408169))) (node (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (lf 1532079) (lf 15369543813) (lf 9298240007368015970476)) (node (node (lf 99516339626131) (lf 123155772080156) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 14027448519) (lf 1728691)) (node (node (lf 86441664369572614550765582) (lf 126455112319016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136902151184565) (lf 991329) (lf 141303956119745)) (node (node (lf 125905424130181) (lf 1597566) (lf 125905424130181) (lf 125905424130181)) (lf 69823350956079) (lf 1876069) (lf 3506485)))) (node (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 15772450916) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 127008828350631)) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 14027382921) (lf 62129856946281)) (node (node (lf 118208171532435) (lf 126454441230366) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 16174948559) (lf 2097401)) (node (node (lf 6509830173) (lf 12080627764) (lf 6509830173) (lf 6509830173)) (lf 35738222026805) (lf 1679517) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3227987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 16913358972) (lf 26940786663433) (lf 26940786663433)) (lf 141300197728441) (lf 66528037642281)) (node (node (lf 82209907429036952849055752) (lf 86871082516496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226767) (lf 1794255) (lf 132507057660081)) (node (node (lf 270345) (lf 1597603) (lf 270345) (lf 270345)) (lf 846777897163456660) (lf 12470404365078690807826) (lf 2072701)) (node (node (lf 1008894837821505680) (lf 117660629778496) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 95507501207548606221221916) (lf 123710025195735) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3391845) (lf 11208417415) (lf 11208417415)) (lf 6789194545579406164104) (lf 811075) (lf 68726792429645)) (node (node (lf 10403111059) (lf 138548129792016) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 1941709) (lf 1007715)) (node (node (lf 10478020867438799962132) (lf 16912449571) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 855785096552530086) (lf 52232641470535) (lf 14093884496544902398014)) (node (node (lf 29139809902597) (lf 15435874371) (lf 29139809902597) (lf 29139809902597)) (lf 9298023808194401697964) (lf 17248821471) (lf 3522857))) (node (node (node (lf 11342585993) (lf 3441009) (lf 11342585993) (lf 11342585993)) (lf 1053944579064430754) (lf 56630687948871) (lf 62129856897103)) (node (node (lf 10537312389) (lf 15771861020) (lf 10537312389) (lf 10537312389)) (lf 132503030800529) (lf 14966972615) (lf 8121131061)) (node (node (lf 8191210140627843104918) (lf 136350717116456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424628740264) (lf 1827035) (lf 1157563658807279808)) (node (node (lf 125906229436549) (lf 14362173526) (lf 125906229436549) (lf 125906229436549)) (lf 34638307647519) (lf 107598678058756990325784612) (lf 3424567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x634528c3f10851 0x29562d0890294a7 0xf6419f4a57875a 0xd8252cc0fd03f2) (w 0x1cac3af4a5b862a 0x297e389840314bb 0x21f442fc8a510bd 0x298e45887fa94c3)) (q (w 0x228a532c5b114bd 0x29a64298a67914a 0x9ac200820b0691 0x1e2c3e487e503d6) (w 0x1c3c187890f0a 0xb0c05a4a6b8e26 0x29be33e875c94db 0x131c04c80a70191))) (q (q (w 0x326371834a814f 0x17042634a718ebe 0xc2c1a54a738b8e 0x29de45888ae94eb) (w 0x1d143af8a799142 0x29ee39587110b72 0x29f619e825b0671 0x29fe2e184850ad9)) (q (w 0x40c540c4750aa5 0x2a16533887c9507 0xca2543c6ad0e82 0x1b541d68a8981e2) (w 0x1da44e04a8b8dd2 0x1ddc4e74a8d8ed6 0x9fa546ca8d142e 0x1852206c40d0826)))) (q (q (q (w 0x22943de4a8f8bde 0x22bc45888908f7b 0x24940dc89cc9523 0x22944094a93942a) (w 0x293c3b589d0952b 0x2a661bd8726952f 0x1e9454dc89f1061 0x2142051c0a30966)) (q (w 0x1baa3d2c8af1162 0x1fca443c79b110e 0x227c3f14a9d912e 0x2a8631986b0953f) (w 0x1fba551ca971499 0x1c9c4da4aa594c6 0x2aa61138626954f 0x1fc242ac85710a9))) (q (q (w 0x122c2b54aab952a 0x2abe246856c955b 0x7b40fa8a1f04fd 0xfcc3af4ab183a2) (w 0x2ad61bc87269567 0x282a55bc8b11021 0x22c44504ab98c5e 0x2af653188109577)) (q (w 0xd2255fc2f104fd 0xc2c1954ac18ff6 0xc343ad84089587 0x1b5c19244098dc6) (w 0x22c443d4325865e 0x1ac4562c869065f 0x2b262d385da958f 0x1efa565cabd0855))))) (q (q (q (q (w 0x298435947978f2e 0x1fa442788348f7f 0xd8a566c26b0966 0xc6419c4acf844a) (w 0x3ec00d4ad181f6 0x2b5617e844c95a7 0x1faa56bc48d0035 0x224a3f5c26b0f22)) (q (w 0x17fa56cc7f1114a 0x1c445264adb8dce 0x176c3d28a5e95bb 0x16442cf84c68f4b) (w 0x12a426a84aa95bf 0x2b8e146827e95c3 0x6a572c8a50fe1 0x15aa4f7c95d13de))) (q (q (w 0xf7419c4ae7891a 0x2bae10f836495d3 0x10ac576cab7115d 0x2bc6555842c95df) (w 0x15aa56bc46315ad 0x225c44a4af38dee 0x1c7457bc81515eb 0x21a257dc42b15f3)) (q (w 0x2bfe42e8afd9162 0x9aa580c7310ebd 0xcbc45747e98fd2 0x99a457c75d065f) (w 0x1de43654b038452 0x2c1e17e86ca960b 0x2c263cd88690c29 0x2c2e3878aed14dd)))) (q (q (q (w 0x1fc41a587930ff9 0x1c3437f8ac30616 0x242c48b801a961b 0x7541b18934922f) (w 0xc545744b0f83a6 0x2c4617e826695d3 0x229a589cabd0851 0x1d141948a9d953a)) (q (w 0x2c5638180f10776 0x1d1258bc897114d 0x2c6e1928b19953a 0xc92569c10315a5) (w 0x2bc60f082db15e2 0x2c7621483f31411 0xca43f887931026 0xdec4d389bf0616))) (q (q (w 0x1d1258fc705044e 0x28245038b218e56 0x2c8a592c7671647 0x280c57889bf0ed6) (w 0x1fcc3ca88a7164a 0x2c7c4b881e1064a 0x1dac4df47958e0a 0x1fce1dd83ad140e)) (q (w 0x154c2a184df098d 0x93c14c82010072 0x27ec23986050c12 0x263407887f30f2a) (w 0x1c7c3928a0103a6 0xbc19e4795833e 0x167426b83e3095a 0x1514263801b08da)))))) (q (q (q (q (q (w 0x1be258fc6f70a86 0x131c18c8b238b06 0x154c23a846d0036 0x9dc58fcad3163e) (w 0xde41b6823104da 0x74c0ad879506ee 0x23d23cac7251402 0x122c500879515be)) (q (w 0x187c0318463090e 0x68e0d185da8f2b 0x1cf2592c5410ad1 0x2c9e13c82770b0e) (w 0x22c4594c8a10e89 0xfcc38983490ff6 0xfcc1a44b2b8e56 0xfcc5898348965b))) (q (q (w 0x2a544514b2f8e26 0x1f5a598c429152b 0xc9c12387f1114a 0x2cce0f082db0c76) (w 0x2cd63ec88971029 0x2caa3a6c74d0df1 0x12b2595c3af0e06 0x11cc3044b3789ae)) (q (w 0x2cee3958b189673 0x2c8a59ec73b0df1 0x2b7c58f4b3f8a86 0x2c7e118826d04ee) (w 0x2c7a3cac5730f29 0x74c1bb837906da 0x7641234b1f8e4a 0x6641fc842a9683)))) (q (q (q (w 0x1ffe44b87fe9687 0x1d7c1a48b45916a 0x1f944478788968f 0xa6433b4b49800e) (w 0x9fa5a5c6050c12 0x225c3ec4b4d87b6 0x2d325a7c87f0fb3 0x228c3a243cb8796)) (q (w 0x2d461da8b4d8f26 0x2d4e3cd87fb0699 0xc9a5aac47b1695 0x228c3a14b578616) (w 0x2d6e18a833a96b3 0x10aa337c66f0c09 0xc2c1a44b5d87e6 0x10625b0c71316bf))) (q (q (w 0x10660c1817d0726 0x39a3c7c7910f1d 0xa5413f47918632 0x296c19d8339082a) (w 0x1ec2564b63862a 0x2d9e394875e96cb 0x18ec5b4c1e1048d 0x2ba607e8ae896d7)) (q (w 0x2d1a5b0c3f316c1 0x1cdc37c4b6d87e6 0x16c42018b4696df 0xcaa5b8c72b0e26) (w 0x2cc43a24b7383b2 0x2dde555842896eb 0xa4c3614b798652 0x2dee36186790d96))))) (q (q (q (q (w 0x2df615982510461 0x10b45bfca950e85 0x1d0a5c0c3af0e06 0x1e4c5ac4b838cba) (w 0x2e16351874296b3 0x1a3dbc7990f6d 0x2b023c4c78b0f12 0xacc226478b8f36)) (q (w 0x53c0bf479b8576 0x2e1e32986c69583 0xcda5c4c4d10e81 0x1e643ef4b8b862a) (w 0x2e363cc88048fbf 0x88c13f4b8f8692 0x1e663cc87f89723 0x1d025a4cb4904d5))) (q (q (w 0xdb45ad4b938ca6 0x1f963f2826a96b7 0x17ea5cac6e70691 0x20cc2594b978dbe) (w 0x2e661e1827e9067 0xf261ec83c904fd 0x1d2a1ecc9c911de 0x220c4404b9b952a)) (q (w 0x293c3b38a489103 0x2e7e16d8b6a973b 0xce25d0c85f0fad 0xa5419c4ba38072) (w 0x2e9e3898b2c974b 0x1c4c1f98acb1659 0x39607283209597 0x296a5d4c36d1715)))) (q (q (q (w 0x19c43034bab86da 0x1c4c087834e975b 0x6ac0cf88ee975f 0x2ece371875e9763) (w 0x1e0c0034b2d965a 0x100c5d747838f0a 0x2ebe409842c8f0b 0x131a5dac8830fb5)) (q (w 0x225c3d9415182a2 0xe6e18d839a8f67 0xd1a5bec1d316f9 0x269a1a3c34f0dba) (w 0x21021a7c9bf06e2 0xc2c1a64841956e 0x118c2438b1e956f 0x1c9258fc61f00c6))) (q (q (w 0x11ec3044bb786f2 0xfcc36b8b749773 0x23ba5ddc72b165e 0x1d125dec9c915be) (w 0x2f061948bbf8dc6 0x1e4e3c987f11146 0x32a3f8c2c7170d 0xc7437c48a385f2)) (q (w 0x5340734b878a8a 0x1fdc5e04bc381f2 0x2db2455c7031156 0x22c43ea4b6d8e26) (w 0x5f25e2c7fb1783 0x2ddc1934bc781b6 0x2f2632a874096ef 0xe661cc83970df1))))))) (q (q (q (q (q (q (w 0x1d0a5b8c30b16e1 0x212a5e5c65d0772 0x10b2425c4b31536 0x220c4544a9b85b2) (w 0x2e7c37187db0e86 0x19541d787031666 0x2cce1e68b988fb7 0xf925ccc29507c5)) (q (w 0x1aba1f0c3e104e2 0xca21f2c75b065e 0x2af41a34b9f954a 0x140c0a84bcd8856) (w 0x118c539818302fe 0xbc339820082a3 0x11bc25686050c12 0x11cc5a54a738a4e))) (q (q (w 0x1f6c5138a73179f 0x187c0e982091306 0xc8c3b98a491486 0x1da4527877713a2) (w 0x187e38f87951432 0xca40788adf120d 0xd343fd88b10fde 0x121c5048719022e)) (q (w 0x290c23182090916 0x1ddc4e883af0e06 0x1e5450c8769149e 0x89c4dc830b0e3e) (w 0x1714592461f8c3e 0x182426e86068fb7 0x267c5218b1e8ff7 0x11bc302461f8c3e)))) (q (q (q (w 0x2b7e1be872494e7 0x10b258fc5410aa5 0x1d7a5e8c3b5033a 0x17f25e9c5b907f2) (w 0x2f5e1958bd58dce 0x207444b87f910c2 0x1b123fcc8ad114e 0x1aba5ecc6cb09b2)) (q (w 0xbac59948af915e 0xcda5edc453089e 0xa4c3ab86f1051a 0x2f7605480cc8527) (w 0x2b325efc67d0eb5 0x22d25f0c145028e 0x2a7c3e74be3912e 0x1c8a3e7c21d04d6))) (q (q (w 0x9c420d4a9f8eee 0x17cc3134be584da 0x2c004812c97cf 0x2fae58b886097d3) (w 0x2ea25f6c5c30acd 0x159a5d1c3151746 0x15aa5f7c5470b7e 0x2fce0908bf18a92)) (q (w 0x27ba5fac5410ad5 0xf4c13f4bf78242 0x2aec43443c5878a 0x17bc32a86170e86) (w 0x207e44f881e87a7 0xcda1e9c70107a5 0x2aee13883170406 0x2fe6030806306c5))))) (q (q (q (q (w 0x2e2c06c803913dd 0x1a625fdc3150672 0x1a245664bfd8a02 0x118c5694bff8d0e) (w 0x1abc562861495a7 0x30062f98624958b 0x21b4357889710fd 0x10042d98acc9807)) (q (w 0x13a4266865d07f6 0x1ac4357875d0eb6 0x22c444b887b116a 0x84430d886910da) (w 0x301633e870f0e56 0x1954601cc030c2d 0x1cac33e83d2980f 0x17bc33e8c0687a7))) (q (q (w 0x30262dc8a5e980f 0x20043b286e306a1 0x21bc44b8883116a 0x29843574c0b90da) (w 0x303e36f8614981b 0x2074373880506a1 0x302460588bb0c2e 0xd46201811b0b72)) (q (w 0x2182402cc0b0c2d 0x2fac2fe4861912e 0x1c0433081dd0e92 0x219642b88648e93) (w 0x10325f1cbe310d9 0x302e227845505ee 0x1864437c88310dd 0x1d261de87489823)))) (q (q (q (w 0x304e29185c30bd5 0x2f82434cbc110d1 0x2745a44bc1813a 0x5dc0a281430136) (w 0x1d0a04dc18b02ea 0x220c431409d8caa 0xce41c58b9890c7 0xacc2294b998676)) (q (w 0xf34599840d182b 0x115417a840c982f 0x2a41624c19889e 0x2ccc60b840d05d6) (w 0x9fa60bcc19079a 0x1154205840f05ee 0x8b41af4c1b889e 0x225658b8894983b))) (q (q (w 0x102c13f4b178e8a 0x308606c8338983f 0x308e016802f067d 0x2b8a612c6650ead) (w 0x16c3134ae3856a 0xcfc18b8ae2984f 0x1aca614c4550672 0x1822615c741150a)) (q (w 0x1bd419b4c2d8062 0x14c43654c2f8c0e 0x1e3e3c780069863 0x57c0b1808717c1) (w 0x1cac6154c338316 0xe741f3844e9857 0x30de1768b32986b 0x30562078c1506bd)))))) (q (q (q (q (q (w 0x30e631f863d1441 0x2cca61dc22f06c5 0x30f622a8453081e 0x3321a8c67d06a1) (w 0x2a40c14c3f8a66 0x310e05280cc9883 0x106a622c71117a5 0xfe453d4c478716)) (q (w 0x312613b83e294f7 0xd8a625c1ff0675 0x313618a8a5b0576 0x311a627c5ef0c2d) (w 0x12aa623ca5b189a 0x2e9419d4c51891e 0x314e33e86ae974b 0x315616d82d911b5))) (q (q (w 0x186240dc81d1035 0x2d8c6234c578bde 0x2d8e18a8339189a 0x80a623c0ab0a15) (w 0x316619d855308e6 0x12aa62dcaff0bfd 0x21943da4c5d8a62 0x16402e80c490cb)) (q (w 0x6e4206845298bf 0xd4638c835098c3 0x21b2631c05f06bd 0x199c539486d912e) (w 0xf541e3827e94e7 0x319e3418be098cb 0x272a634c5f30c45 0x1f1a635c8cb05ba)))) (q (q (q (w 0x1cac3ae47c7903a 0x2b763858adc98db 0x2f4a637c48f18b9 0xed44764bd38e56) (w 0xed447d4c71936e 0xfe45774c739462 0x30dc60d4c7597a6 0xbdc22a4c37987a)) (q (w 0x1bb43054c77879a 0x1bc4325875698f3 0xf4422783391852 0x31ee2dc8a5c9853) (w 0x31f601a82970405 0x31f2536c50914d9 0x74c1194c7d83a2 0xc860ea83208467))) (q (q (w 0x1a6a39ec6510e79 0x193434a469b8c9a 0x126623184988d2b 0x17d234bc64d0d2d) (w 0x74c11845f588ce 0x8de0e982368463 0x1a6211ac1d30469 0x192c33a46998c9a)) (q (w 0x19de32586768ceb 0x80a33cc64b0cf1 0x744100420383a2 0x8160e882048403) (w 0x392103c1d1040d 0x74457140e5872e 0x2b8e3268bfc872f 0x198a5fec7730e4d))))) (q (q (q (q (w 0x72c10c46638c86 0x8760e5821c8433 0x14fa10dc1cb0435 0x116c241453f88ba) (w 0x7a60e481e88907 0x1a2a235c45908d5 0x191c2f8468b8c8a 0x7ae0e481ea8be3)) (q (w 0x2c0a561c6ff1585 0x24e41ec4b0380ee 0x2e8e1b68ba287b3 0x29ba63fc377153d) (w 0x1c4c5594c818e1e 0x320e1b987249567 0xa4a5e9c71117a5 0x1c4463d429387b6))) (q (q (w 0x1fe638287f898f7 0x2aea0a8c1b302a1 0x6d460c41b384f6 0x301e3168c069577) (w 0x2d1a1e9c62d07a5 0x1c4463a4b478e26 0x2ffe3228bfe9833 0x2ef260bc1b5182d)) (q (w 0x1c5c4024bbd937a 0x29e00a80a6900b 0x3012204c30b0811 0x7245354c058c6a) (w 0x1e363c6800694d7 0x9aa003c787000d 0x1f8c13547878fc2 0x9ae3f3826a8fc3)))) (q (q (q (w 0x12ca3f1c82f0965 0x20d425947e79062 0x12ce41b84b2905f 0x17c229fc83f0a7d) (w 0x222437545f190b6 0x20d644586ea9063 0x1f0a375c88d0dd5 0x229441847c39162)) (q (w 0x1eb644187ac9063 0x1ed241ac8971069 0x215c3e247b590ae 0x1f0640e87c08f8b) (w 0x1f8a3c3c89d0f0d 0x227c00347e3913a 0x1f8644f87e0800f 0x1e7a3f3c89f0fcd))) (q (q (w 0x223c3e5479f911e 0x1f4644787d08f97 0x20a240ec88f1041 0x223c4234821911e) (w 0x14fe447853e9053 0x1e8a135c87704d5 0x213c3d447a3909e 0x1eee42787ba8f53)) (q (w 0x20aa411c84f1045 0x213c41e482b909e 0x20f64278848906f 0x20ba3c6c84f0f19) (w 0x203c3d5482f909e 0x203e4f3801a8f57 0x6a25ec4bd0035 0x118400d446588ca)))))))) (q (q (q (q (q (q (q (w 0x20fe49d801a88c3 0x6a423c9e50035 0x118c00d445788ae 0x119e233801a88c7) (w 0x6a25bc4b70035 0x25bc00d44c38986 0x213e4ee801a9093 0x6a42bc9bd0035)) (q (w 0x27dc00d485b93e6 0x220e4f5801a90ef 0x6a444c9d50035 0x278400d488b934a) (w 0x223e4ec801a911b 0x6a44bc98b0035 0x23cc00d489d919a 0x6600c84c68037))) (q (q (w 0x131a44fc93f098d 0x54263400f801e 0x131e4aa889e802b 0x17d2407c955101d) (w 0x75407245f583ae 0x20fe0e3883e81cb 0x115a423c953108d 0x75c2334457927a)) (q (w 0x17c60e785f088cf 0x213a424c92d1091 0x24e442b484f9296 0x216e4b0885a90af) (w 0x220a43bc96510ed 0x250c444488392b2 0x222e49a888a9113 0x223a446c94f1119)))) (q (q (q (w 0x24c444b488f928e 0x2276461889c912f 0x301a00dc8e70035 0x1c3c1e9489f8e1e) (w 0x29e00480a687a7 0x2f5a204c6dd0811 0x194c30548a583c2 0x22c62a986f30e96)) (q (w 0x180a461caf90859 0x2b6c19348cd83c2 0xfe457d48f383c2 0xeb41d789049277) (w 0xc3c1868b48927f 0xc9419481df129f 0x262e23984ac92df 0x217c47949a58a62))) (q (q (w 0x27ba479c70515ca 0x28ec00780150032 0x275642f85fc937b 0x1e644308bd5064d) (w 0x19543a188ad114e 0x276638181e10c76 0xd2a04ec7010139 0x278645d89dd971a)) (q (w 0x27964598a670e81 0x279e32a872b1812 0xc2c38e8ad90651 0x27ce18c833a93d7) (w 0x10a24fbc4690aa5 0xfe456cc71d15ee 0x266433e899295b7 0xfe41f889b895ef))))) (q (q (q (q (w 0x2bee0f9833a95f3 0x2f564cc86391321 0x2f5e1d783b511d5 0x17ea4f3c70113cd) (w 0x2f040bb4c0788d2 0x27e0bb809f02ea 0x1aca5e0c2270c49 0x1bc28b824d169e)) (q (w 0x299408789e0969f 0x2d3c46e8abb124a 0x115422782c707ce 0x27641ce83af139a) (w 0x18ec51d87130e56 0x278632a830b03c2 0x17f25a7c2dd169d 0xc9c36f87f510c6))) (q (q (w 0x784382863b13b2 0x27845264c758caa 0x32160788a5493c3 0x9343eb8ae50656) (w 0x321e185806f05ba 0x13d405087890f4d 0x3b4079820f0416 0xcac5b581770ec6)) (q (w 0x2b945da87c5116a 0x1ff440088030ffe 0x65408785b10696 0x2aec16383e7124a) (w 0x28ec4ad8455089e 0x2374389830b13da 0x7844f08a4b190e 0x24923d3c63b0e0a)))) (q (q (q (w 0x104c1a587ff821e 0x1fbc2298a6307ce 0xe74632832705d6 0x1c4c1858a3b0f4e) (w 0x27845258c8711ba 0x1e9e31d870503c2 0xd2c19581330499 0x20545318ae50fb2)) (q (w 0xfcc21588111026 0x1e9c4e681ab05b6 0x784382863b0e26 0x307a3d3ca4d0616) (w 0x115422782eb05ea 0xe741d789cd13c3 0x1cac5a789d911ba 0x78431d8a3b0caa))) (q (q (w 0x24942d885da9577 0x30525b5c44f0822 0xe7463283270612 0x1f74572885516d6) (w 0x145c16e824d0fae 0x2dae51d806f0352 0xbac60ac40f08a5 0x2dac46e89e118ca)) (q (w 0x1d642ed4b6b9476 0x205c43f842b0d62 0x1f745da87d910aa 0x6ac0378517049a) (w 0x295c4e6475985b6 0x1f746428af08fbb 0x292c5b589cd0356 0x1c1431d8a4d1576)))))) (q (q (q (q (q (w 0x29143d389b503c2 0x31d23d3c97f1446 0x266a3eec9d90dc6 0x317c1b147a78f4e) (w 0x2cd412349d98252 0xd8c1f382090856 0xa4c4ec8bfb14b6 0xe43ac820311ba)) (q (w 0x2e2c19c81d918fa 0x6ac511863b062a 0x1d724ecc97f05b6 0x1bb4394862b0cf6) (w 0xa4c14f80ce94af 0x137c35986750a1a 0x122c52b87570ca6 0x8241088065145e))) (q (q (w 0x1d64123824d11ba 0x29dc3898a230c76 0x220440a87d91022 0x6ac1f9842b102e) (w 0x2aca33aca4505b6 0x1acc2ec87e50e66 0x82c08586530f12 0x2b2c1a58757041e)) (q (w 0x78c19b83090de2 0x220433a81d903ba 0x204440b8a6314ee 0x26d41f987130856) (w 0x27b451c895b13b2 0xb6c0d58a230c76 0xcea33aca4512fe 0x27bc0628c7d0066)))) (q (q (q (w 0x48409482b5057e 0x1bc618a8c4d06be 0x1bcc4ecc57f0acd 0x13f426b862b137a) (w 0x13f606280cf0586 0x1bcc2868ac90acd 0xae415b862b018e 0xade2458a1509fa)) (q (w 0x4cc19d83090695 0x20c63e816301d2 0x1ef44088a63056e 0x10b440c88551026) (w 0x291416d8a150356 0x19437889b512fe 0xfcc3898211145e 0x82403286f1136a))) (q (q (w 0x1d64123824d11ba 0xf744818a230c76 0xe7421688150fb2 0xb6c50a81ab0cea) (w 0x2d22099c97f148a 0x1a456583110626 0x1bdc2a9423d847a 0x26407480370676)) (q (w 0x240c04184e102c6 0xcec06c856a806f 0x1d44f783190a92 0x28bc24582b700f6) (w 0x8f412582090422 0x6ac4f68a3912b6 0x29140ec82a105b6 0x40c4f742b7942a))))) (q (q (q (q (w 0x313419d81210252 0xdc15b44fd862a 0x21543ec88130f7a 0x76427e89b51032) (w 0x291416d842d102a 0x15aa01bca150356 0x16c405142b7820e 0x2f404485af0b52)) (q (w 0x237428b80bf0bb6 0x8f4125820f006e 0x7740f184fd136a 0x1eb442a813303b2) (w 0x205440b88190fb2 0xf2c21689030542 0x19d41ce83dd07b6 0x27b451d8a3912b6))) (q (q (w 0xb6c0d58a230c76 0x293450a8a4512fe 0x28e01c8336806f 0x9fc05ec1b3062e) (w 0x11542278293056a 0xdc4e683d11852 0x2e6c21640379476 0xb6c32a8701017f)) (q (w 0x11c2f787ce8267 0x9342fe83f707e6 0x1f7c430842b048e 0x1d0445688a71036) (w 0x1d020d9c7010e56 0x217c53385fd0dbe 0x6cc526423d8e02 0xb6c32a863b12b6)))) (q (q (q (w 0x6ac09983a30766 0x40419f41b39472 0xed448181b303b2 0x25fc0d58133073a) (w 0x122c31541339446 0x2f6c51782c10576 0x17f446e85ed0bde 0x6ce31d8a3b169e)) (q (w 0x2f84065808302c1 0x2f6c1758925057e 0x144c33d88dd182e 0x1abc28685170a1e) (w 0x28ec51c895b0d66 0xd1a041c2a113da 0x26d41f384130ffe 0xb1c11d8c3d08a6))) (q (q (w 0x22040d981dd0106 0x22a45c687c110c2 0x67c3a588ad114e 0xe741e78b331206) (w 0x1954380863b1476 0x26d45328a4c8107 0x237460b89e1124a 0x1acc35785170cf6)) (q (w 0x22844548a771102 0x58622a82c71476 0x6ce3a0872b1499 0x4cc4e6808302c2) (w 0xdc52587010caa 0x2914511863b142a 0x281450a87a712fe 0x8341098b48806f))))))) (q (q (q (q (q (q (w 0xc5c05e83388107 0xbd4175827e817b 0x58608587888267 0x17bc33e82110c2d) (w 0x122c34c862a8527 0x2c0215dc0a90156 0x144c25942eb8b52 0x1cc43ad44138a1e)) (q (w 0x19d632b86ac89fb 0x13f2378c6ef0ad5 0x13f635384130b52 0x104c3ae87330fd5) (w 0x313a3acc2eb0d4e 0xc445a447a78422 0x1ef6124834903c6 0x1aba3e7c2db0859))) (q (q (w 0x91a3ffc6430c8a 0x39a40cc1cb0392 0xc644f0c549023e 0x237252bc0f7029a) (w 0x2aee4ae8a3b0266 0xda41b0812917f5 0x1a43c74ac9862a 0x1a0c2594b0180da)) (q (w 0x2dae35986b10cae 0x1e3c188810b0695 0x774107820b0fd6 0x2e6e126824b03c6) (w 0x42c5edc3130695 0x2fec5808b9a97f7 0x49c20883609603 0x18fc31d8a229737)))) (q (q (q (w 0x307e1b48b8a982f 0x30a60ec80650499 0xf061e0826b1011 0x11d4092811f08cd) (w 0x17d424584a50ad6 0x2daa404c5410df2 0x2dae58082eb0826 0x30f646581af11dd)) (q (w 0x186263ac1270ad1 0x16c43b14c858422 0x40c22b4c878806 0x12242524c8981f6) (w 0x32360cf8a549917 0x2c065c687df1601 0x15ac2d3810714e1 0xa4a647c7130ace))) (q (q (w 0x136c4de42938e26 0x324e2c789bc9923 0x172c4de4c958b3a 0x172c2e489bc992f) (w 0x167409385691933 0x3ac3c64c9b8a82 0xd143f48141193b 0x92c0f181dd041e)) (q (w 0xd163ef87b7049a 0x84406682bb145d 0xc5c1a68abb0412 0x28ec40483090dea) (w 0x23740da8a4d0e26 0x1b8c45b875a8577 0x844149834d10de 0x325a404c7130cfa))))) (q (q (q (q (w 0x122c15d85670e6e 0x19409d8809145e 0x10041fd89cd068a 0x256c60b869d07e6) (w 0x240c51189ed1472 0x29342a0859d0b42 0x172c2b342bb971a 0x15ec4de8345890a)) (q (w 0x305c15d8b010826 0x288c4f68a3912b6 0x293438985410b3a 0xaee2ec85170a1a) (w 0x5d458081470825 0xaec492810f0806 0x28e44ad8c170f8e 0x16844818a2313da))) (q (q (w 0xaee2ec8a4d0e26 0x1ccc3f581dd0bf9 0x1a1420986d10dbe 0x321c175875f0d42) (w 0x159c64c89250806 0x22ec1498a2f0916 0x176415d886710e2 0x27b451c895b182e)) (q (w 0x1c4c2a0859d1446 0x121464942bb949a 0x15042ce8c990ace 0x19f456382928d43) (w 0x196432b8c669013 0x22dc44086b30d62 0x1e1464781750416 0x15ac0838b8d0f8e)))) (q (q (q (w 0x2b1e20185670b4e 0x2b1c580c8590bb5 0x1a842b389250b4e 0xaec4048a2f0916) (w 0x27b451c895b182e 0x16844818c8d1446 0x273215dca4d0a82 0x20261f383f91592)) (q (w 0x27bc104812906c5 0x76401c80fb048e 0x27341b48b8b0672 0xc5440d87df0856) (w 0x19f43878614958f 0x11f42458a2f0bde 0x4a454189ee9593 0x21c45648bf30ad6))) (q (q (w 0x326c4928809158e 0x305c52682bb136a 0x28142a08c8d1446 0x6442b42bb8aee) (w 0x323a404c00f002a 0xccc5404ac787e6 0x704094803713de 0x26d464d8bf30ad6)) (q (w 0x29343c08ac9158e 0x298c57e8a770a82 0x28144e6842d1022 0x2ec42bb895d1446) (w 0xaec1ce83d107ba 0x305c34e82390bae 0xaee3718348806f 0x290c007801510ed)))))) (q (q (q (q (q (w 0x23c03d80ce8667 0x2b2603a8c42958f 0x17bc621c67d0c29 0x324e1b4844a98cf) (w 0x1ec0078521019d 0xda41b04c97811e 0x324e2088c92993f 0x2522650c3fd0ebd)) (q (w 0x328e0e481cf0bfa 0x23ea0b0c11302c1 0xfec3f54ca58916 0x28ca27ec4fd0eb2) (w 0x1d662a085670916 0xd2a653c12910ed 0x2fe42b54ca9821e 0x3ec08189ef0252))) (q (q (w 0xf4418a83690672 0x4945574bf98a82 0x22ec3e38174955f 0x143c28984fd17c2) (w 0x13f62d884030e26 0x21445c68a7714e1 0x13f42ed8cab90b2 0x249408784030b62)) (q (w 0xb5416687130d42 0x32344f68a3912b6 0x16844818bf9136a 0xdc16d89cd140a) (w 0xde2bb8a4d0aee 0x27c427ec6550bf5 0x1a8622c845f13b6 0xefa5fcc72b0139)))) (q (q (q (w 0x19243a043bf900e 0x32360928ae6900f 0xea4397c72f0e89 0x2b1c56489ee995b) (w 0x3ec4fb85fa9593 0x123451789ef0bde 0x27de2a08a830916 0x6ce38086550365)) (q (w 0x32be08f812513dd 0x26d45fbc12917ed 0x15ac657892514ca 0x29dc43089f7149a) (w 0x2a0c0d988a1114e 0x19545028c170a82 0x15dc5258a230e02 0xaa43ae4037806e))) (q (q (w 0xc541c041b3854a 0x15aa4fbc33f067a 0x1e1c3f64cb1824e 0x1f8c41c42e385c6) (w 0x122c2b347e38a36 0x198e14286629073 0x2096235878f1049 0xce2659c459004e)) (q (w 0x241a65ac31506d2 0x49c5924cb78b42 0x32ee3c7882c9973 0x186265ec6470bf9) (w 0x48442d4cbf8dce 0xa8c1a34cc18252 0x190c4034cc3854a 0x72c0e48248900f))))) (q (q (q (q (w 0x331e141874a998b 0x1862664c3a30e5d 0xa8c6274ccb80a2 0x218c44c42a98552) (w 0x333e1e88cb4999b 0x11aa665c04f1995 0x13343314cd18996 0x334e2f785fa8cc7)) (q (w 0x33561b483d11715 0x12be25884af0a35 0x1d6a40fc81f08d5 0x5da66bc6490c8a) (w 0x188a153c2a5054e 0x17b42fe4cd98916 0x315e3848c5699b7 0x10a265ec6431979))) (q (q (w 0x2e5c3a14cdd87da 0x327e18a8c9e99bf 0x922670c03d08c1 0x544274ce3804a) (w 0x331a672c00f0032 0x1b41264cc7850a 0x7446704ce783c6 0x33a6093836699c3)) (q (w 0x2022675c5a70ad9 0x11f467548099392 0x33b62d7875e99d7 0x1d72677c3f50855) (w 0x43c1a64cf18e66 0x154c26d85a499e7 0x23604680ba99eb 0x2ee05585250195)))) (q (q (q (w 0x1a2a67bc01908c5 0xe8c66e4cf990f2 0xb2416987e899bb 0x1a3c116862499f7) (w 0x3c00a888899fb 0x113267fca010032 0x1a2a680c3690822 0x340e3af87610e1e)) (q (w 0x2492682c1af1591 0x2a5466e4cb99972 0x2cd41254d079992 0x82c1f78b358856) (w 0x1b3429a88dc9a13 0x15a2685c2c705b2 0x2e9462c4d0d97ee 0x3166541831901f6))) (q (q (w 0x27bc687c48d0acd 0x169c686838118b2 0x34462a08a8312ba 0x344e24681290ad5) (w 0x154c2c484851921 0x48407d80e717e6 0xc546868d1313de 0x342a648c5411506)) (q (w 0x299c21587410ca6 0x2acc45d88b31036 0x29343be872b07e6 0x1c046888c91136a) (w 0x288c11c85d70e7e 0x273401b8a45140a 0x206c2144d0b8aee 0xfb43998d029a2b))))))))) (q (q (q (q (q (q (q (q (w 0x340e3f38acd10ea 0x1d863b186d90ec1 0x24923b1c42b15da 0x32444da4d17824e) (w 0x346e5f187609a33 0x34766578c990ad9 0x14d468fc0750955 0x273416c88dd1a43)) (q (w 0xd2c3718ab29a47 0x2044692ca6314ee 0x24940878d230856 0x31644f7848d1a3a) (w 0x26d41c0871307e6 0x34446488a830b3a 0x342c5258a4d0a82 0x28144ae8239139a))) (q (q (w 0x324601b8577148a 0x92a685c7170f4d 0x29dc3af4d1190d2 0x349e5f585fa9a47) (w 0x1c0432f84cb0e82 0x34ae1fd87e89a53 0x15045418caf1649 0x29342d889251a5b)) (q (w 0x34be2bb8a050b4e 0x18c43d384ef0c31 0x34c610887170bde 0xc4418983ff1691) (w 0xffe0878cf3068e 0x77412382850bf9 0x217c67983ff0dae 0x21c44358b8d0fbe)))) (q (q (q (w 0x34ce236855287ff 0x20e269ac5771499 0x1eac0504d378a82 0x120c3e2882d02ee) (w 0x34c430c86891006 0x8441ff88050f0a 0x34dc2018a2f0bde 0x256c09d8d2d124a)) (q (w 0x1c4c51189ed1472 0x15dc5028d2f1a32 0x1bc034806d1a6a 0x18c469b8a2e8f57) (w 0x281451187ab1a73 0x32ec24147ab8aee 0x5d40f1804d01aa 0x92430c814102ee))) (q (q (w 0x2ed443787b50f8a 0x201440088030d0e 0x28bc2f782110f0a 0x249469b8403021e) (w 0x28144f6895b1a5a 0x34643d58d390e26 0x34bc2bb8a051446 0x122c25540d59a6a)) (q (w 0x32ee33d87648f57 0x34b628f85291379 0x1e1469ccb4514c9 0x6d427080ce9a77) (w 0x50c0034d3d9932 0x16840ba88271206 0x186452587c50906 0xffc69d88031a62))))) (q (q (q (q (w 0x34f449284030f0a 0x28bc31885ef0422 0x237418085350f56 0x1b4034806f0276) (w 0x27b451c895b00ca 0x17421ffca050e26 0x18a43468d3d8afe 0x34fe2eb8d3b0412)) (q (w 0x15c36583010101 0x34b42e887ab0a0a 0x34fc525876f0b1e 0x122c2b58caf124a) (w 0x35062a08a830bae 0x78c3de878d1a55 0x1f7c12582490596 0x120a165c713171a))) (q (q (w 0x1a243f4882b1a62 0x22b43d38619195a 0x1c04108871310e2 0x1cac31885ef0e92) (w 0xb2c08581408f4f 0x1d446e87a70f6e 0x1d24020848d094a 0x3a407d890313de)) (q (w 0x34b423685530b3e 0x34ec49285c91932 0x27b451c895b0e56 0x18c450285411506) (w 0x2d22165c2110bde 0x7740758145009a 0x5040ba817703c6 0x1ed43e282490c32)))) (q (q (q (w 0x200c3448bb510de 0x43c3c288051002 0x326448189250806 0xb2c525859d0b42) (w 0x28bc31885ef0422 0x346438983ff1a82 0x32446978d3501aa 0x27b451c895b0472)) (q (w 0x15dc5228a051446 0x14d4564404d806e 0x249446e8a570602 0x6540d48903139a) (w 0x1340c3819f0356 0xdc2bb8a05148a 0x1361c780bc806f 0x14942d281af018d))) (q (q (w 0x2c8206ac4bf0156 0x78e1f980eb9662 0x1e12165c7390ead 0x206c5c6842b047e) (w 0x249c2d88a4e847f 0x1d26347862887ff 0x4aa3d3c66b0ead 0x1ef62b4856700c2)) (q (w 0x21c2402c01519c1 0xed45ba4ac9971a 0x2dd65bf84289663 0x20be2d785a9105d) (w 0x20ca5bfc2c91a11 0x18a2648c5af0b52 0x1f52684c68d090e 0x2e842ff478b8f16)))))) (q (q (q (q (q (w 0x2e860e481cf198a 0xcce52180190665 0x2cb268cc7130eb9 0x2cb63898a6314ee) (w 0x1c04695c72b1661 0x350653b8a5c9a5f 0x350e2e485cb1011 0x1c5c1088d110c31)) (q (w 0x502688c6310bde 0x351e4018d458f6a 0x352617b82ed04fd 0x352e0ea81d1066d) (w 0x6a6a6c7750e45 0x238a6a7c1010206 0x35460808d4f024a 0x33de242848d19ed))) (q (q (w 0x1b1c19e82990cf1 0x1d020b5c16b0182 0x206c533842b0fe2 0x2acc28288bb1166) (w 0x33dc2b385a70ba2 0x4042a984db0b22 0x242c49085411506 0x24a41f9872b11c6)) (q (w 0x1d9c29a89270e02 0x32123f8c91d0bae 0x15046474d538e2e 0x29dc149891f0916) (w 0x10ac4088a6315fa 0x18ec16d892907e6 0x24743f88d559246 0x1cac1f98b308fe3)))) (q (q (q (w 0x24a46acc7011aaf 0x1fc46aa8767124e 0x244c48e88bf1222 0x31f40b847f186da) (w 0xbbc0654d55867a 0x5ac6aa83c902de 0x21dc0b5c31901be 0x12ac282850700ea)) (q (w 0xccc67b85670ad6 0x4042a984db0b22 0x259448385411506 0x8e447085351486) (w 0x222a26dc0370ece 0x1414283807502d6 0x159c2b584ab0ba2 0x4042c8859f19ee))) (q (q (w 0x2a0c47689b1126a 0x1fa26adc5350a82 0x1984276851b106e 0x1d042ed83110cbe) (w 0x21541a58177100e 0x22e45c687c714ce 0x72c10588bb1166 0x1c043958d3b14be)) (q (w 0x1c4c201810f0b62 0x1d40b5885a8a37 0x12ac2e885050a0e 0x28fc67b85670ad6) (w 0x11b42c8851b12c2 0x8e42eb81010aa6 0x14d42a08a830d3a 0x329469f8d3682d7))))) (q (q (q (q (w 0x241469d821111f6 0x159c69f8a1a9173 0x164469d8cf70422 0x252c50f8a2508da) (w 0x22e4080816b0aa6 0x2a0c11c85d71ab6 0x146c46f416b8a82 0x1a740b588d31192)) (q (w 0x1fc41b6876709b6 0x54230416b806e 0x16442cf85530032 0x26c449a84db8202) (w 0x220a45cc54111da 0x34fe51b8019002a 0x25844828a3f09b5 0x1dfa26dc5411506))) (q (q (w 0x323a6adc5d7196e 0x19f45318a77194a 0xb6c21587631022 0x23bc476890107e2) (w 0x356c2d8877f0b42 0x5ac647c5d70a82 0x5ae01b87f106da 0x356e4088a630695)) (q (w 0x2cc421486e30db2 0xfc408783b50e02 0x27444dc8a27173a 0x2be46974d5d8d3a) (w 0x34be4d089ab136e 0x8fc0ba815d0281 0x576201810f0f8e 0x1b7c68184cb0bf5)))) (q (q (q (w 0x22ec6438ab309d6 0x12bc331815d10ce 0x33ec3f5883710e6 0x146c38985b10742) (w 0x349211fc2d30592 0x18c411f44af8e26 0x21e4275868b047f 0x257c4f887eb0bb6)) (q (w 0xe84428851b147a 0x321c21582c90762 0x22ec55986d10e26 0x1ebc4088a5302ba) (w 0x16c40878403095e 0x132c1da8a248997 0x16c4257881114a6 0x273a265c403021e))) (q (q (w 0x34bc26589c30a36 0x132e34e87671aba 0x50c03481dd1691 0x5d459a8247028a) (w 0x15ac31481070412 0x1f0c3ec848b19ce 0x1a144088815135a 0x1d8c215867b0cfa)) (q (w 0x2be42d8863b05b6 0x26cc4d189af1266 0x5164d089b91356 0x13ac34586d1047d) (w 0x176c43c8c871566 0x57416487eb1176 0x294c21583a10762 0x12bc40887af10a2))))))) (q (q (q (q (q (q (w 0x255c52485b10e26 0x43c51089e9146a 0x104c358415d87e2 0x51c0a1867b0f1e) (w 0x169c24581750c52 0x1ffc4fa87591466 0xfc42d884ae83bb 0x18ec67381dc847f)) (q (w 0x844107823f144e 0x22041a381cb0412 0x205c3e18a630fb2 0xb6c2158811102a) (w 0x57608783f102ba 0x32a0eec7131955 0xcf463e8203051a 0x154403a88570632))) (q (q (w 0x159c25184ab0a0e 0x176c4048cf70a1a 0x100c0ee858f0ea6 0x272446589d10b62) (w 0x514087815d1272 0x2a0c265877f0b3a 0x1fc41b682390a82 0x5ac2eb815b0382)) (q (w 0x1504541415d806e 0x70623884ac82d7 0x2fa11fc72d0e81 0x10b2209c3b30cba) (w 0x11b467b44cb952a 0x154c592856b0b12 0xc6407d811f01ce 0x222a331c16b0a82)))) (q (q (q (w 0x15040b58663191a 0xcf23acc9351362 0x148425547f1862e 0x1ec2d1800f090a) (w 0xdc1b687588fff 0x131c230483782ba 0x47c6a8855308da 0x5cc2b3856b0b92)) (q (w 0x21ce2a0834502d6 0x131a43cc0fb1a9d 0x32ae00d84630b22 0x5c52b88ff0cc5) (w 0x154c2368caa99f7 0xd140b5887310f2 0x216a439ccfb0a82 0xb6c1da88830ece))) (q (q (w 0x12bc408842b0852 0x47c42b887707e6 0x159c2b585a7020e 0x21dc6ac885a99f7) (w 0x1692681c857109e 0x198c59285890976 0xc6407d811f01ce 0x5ac2eb8d03002e)) (q (w 0x1504646887302b6 0x7545b784c69a4b 0x1d326a7c46708c6 0x5c18c86630c9e) (w 0x33ec692859d1a9e 0x5ac1a28c8d10e6 0xfcc25746638a82 0x21ce03d84aa895f))))) (q (q (q (q (w 0xaf41184cfb8a6a 0x9fa692c6270c46 0xbe401e83d90fe2 0x31c06784ad0152) (w 0x14d403d80fd011e 0x272446588ef187a 0x164c3ff43d9801a 0x1fc64e488cb11de)) (q (w 0x20da3ffc5350955 0x57601b815d0cc6 0x15ac25580570101 0x323c45c84850a3e) (w 0x20de0b585410472 0x20dc69787670289 0xdb448889b90a82 0x5160ae80b7006e))) (q (q (w 0x20de2558ae10a71 0x12ac2bf851f0ba1 0x164400c48b98ace 0x247261ec8fb1456) (w 0x8446888a271a76 0x136c5de82d9187a 0x11f424584851956 0x2042a9846d1172)) (q (w 0x2dc11c85d710f2 0x136e0b5854100de 0x12342b580571171 0x15042eb84db10f3) (w 0x160c2fa86f889b7 0x22e42d2848b098a 0xc6407d855308da 0x15042eb80811a06)))) (q (q (q (w 0x136c43c815b02d6 0x2dc11c85d70ece 0x13e425544db8a82 0x20de2b3883710f3) (w 0x1d342fac64f0be9 0x122c2428d4f0632 0x16740b58081106e 0x15c41b474d8a82)) (q (w 0x1dfc3a6848d0ad6 0x8e42eb854109b6 0xc425144db816e 0x136c0a2474d8956) (w 0x1d620a2c15d006e 0x2044215415d8cc6 0x51226dc3f3095e 0x51601b836d02ba))) (q (q (w 0x154a0aec2111799 0x84459a466381f6 0xdc0a287248eb3 0x20de3ec8b40828b) (w 0x1d72051c0a30671 0x15c25248b994ee 0x1cac585842a9683 0x2ef656483469617)) (q (w 0x51601b81450e3d 0x1aba61ec5830e79 0x22042fe8c4f0476 0x1234094856c991f) (w 0x340e2a484649957 0x514688c3770e49 0x1cac3ad4145806e 0x33ec69088569a5f)))))) (q (q (q (q (q (w 0x35442d0877e9aa3 0x1dfa465ca571196 0x123423183d90fe2 0x295c49c871f1196) (w 0x1fc63808bc887b3 0xf6448948cb8e56 0x6ac0cf85d71762 0x51468881a9032a)) (q (w 0xf2419c4145806e 0xfe43b143d98202 0x1c926a8c5b11273 0xdc4d38d5d86da) (w 0x82c1224d5f828a 0x17e632f85f9159a 0x31f46b0c3190679 0x122406a888902de))) (q (q (w 0x11b423a859119fe 0x14d448c84ab095a 0x19403788cf0a36 0x40434e82390bae) (w 0x27ec3808b3111ea 0x281c504872b07e6 0x5144df81ab1abe 0x31f46b0888881ab)) (q (w 0x2ac06680cb00ea 0x2b1c2cf859119fe 0x146c29a8919035e 0x8e416382d9119e) (w 0x2cc447a81010d3a 0xfcc075839d0e56 0x281c4fd87011abe 0x146e0a289bf0356)))) (q (q (q (w 0x2cd41078ce70f11 0x20543ec8b7f0fca 0x33b43a085f90856 0x299c3ec8bfb05d6) (w 0x204c40a8a6314ee 0xecc28d842b1022 0xfcc68380d501d6 0x2504504872b0e26)) (q (w 0x357c0d589ff13a6 0x27ec5038701137e 0x2a5421540d5828a 0x282439583f30e82) (w 0x357c0d582db0caa 0x27ec5038701137e 0x354501451b828a 0x12aa06ac1450a36))) (q (q (w 0x1d9c38f451b88fa 0x2dfe01b80d50bf3 0x29dc3ec888116d5 0x204440a881714c6) (w 0x282438983f30856 0x2dfc501863b05b6 0x27ec4ff89d31282 0x357c0a289bf0356)) (q (w 0x2dfe1bb872696d7 0x2dac3ba803716d6 0x43c48c4c7d806e 0xdc6888b6a99db) (w 0x341e3b5872296d7 0x33ba6afc4fb0d31 0xaa421542cf859e 0x3586114826299df))))) (q (q (q (q (w 0x27326b1c0530905 0xfc40bb4d658aee 0x8541a44d67821e 0xd326b4c71707de) (w 0x1e340b08d6b842e 0x18526b6c7e90fca 0x32a6b7c4eb09ce 0x35b2015c0cd0056)) (q (w 0xebc3a14d6d8e2e 0x36400784629ae3 0x1842a985950b16 0xe561ca873c9ae7) (w 0x17aa6bac4730405 0x2a1a6bbc5c70a3a 0x2d26bcc67d0e56 0x2d60bf817d057e))) (q (q (w 0xf9215fc8311165 0xf96387867d0e56 0x2626bdc7690e45 0xa4401984e102da) (w 0x1262019c0c7019a 0x1cac457416d89fe 0x352460a44e18caa 0x22be60d83c718ca)) (q (w 0x1d1260dc8810d61 0x1646134d7d873a 0x35fe33386cc984f 0x176a6c0c02f1771) (w 0x349c3a54a6994d2 0x360e38283af0caa 0x36164ba863912f9 0x1cac6c3cb4d1165)))) (q (q (q (w 0x362e1dd8a5d1b13 0x1d82457c76f115d 0xfe42d88d8d8cfa 0x36465f5874a9b1f) (w 0x1d7a6bac4751ae9 0x1e543124d938da2 0x17cc3024d958c46 0x2a415980c49b2f)) (q (w 0x40c07d8848818b 0xc546318baa9b33 0x366e5f1861698c7 0x36526cec05f0469) (w 0x1c3c5ef4d9f8be6 0x17bc38084fc97bf 0x368624584a289fb 0x2f7c197c32f0d59))) (q (q (w 0xacc11a4da38cfa 0x14c43664da586ca 0x36a65f1875c9b4f 0x17f26d5c12917e9) (w 0x10b26d6c5ef0c5a 0x29fa663c3b3198e 0x165400a851d1682 0x2d06246858b0aa2)) (q (w 0x36be0e581cd0691 0x1f726d8c5f30df1 0x100c0ba4db3875e 0x29942d888bb0f8e) (w 0xce418c8ce09b6b 0x2e143ae4db7867e 0x204c45988a1084e 0xc2c1d78831110e)))))))) (q (q (q (q (q (q (q (w 0xfcc395845f08ba 0x36e633d8d9e970b 0x17ea6ddc57713ad 0x18e46dec71d199a) (w 0x195422f84590dfa 0x370624386229b7f 0xc2c1d788871651 0x27c2594c45f08ba)) (q (w 0x3c22b4dc38b2e 0x371e2918dc58032 0x370a6e4c4730aa5 0x224c38e4dc38df6) (w 0x373639588311b97 0x22c26e7c2990401 0x3212458c1d908e6 0x371a642c45f08b6))) (q (q (w 0x7cc22b452d8a5a 0x371e19c833f0632 0x15d46e4854113a5 0x374e24584a89ba3) (w 0x274a22bc0ff08ad 0x17cc59c4dd58aea 0x3766239860c9baf 0x15aa6edc79910cd)) (q (w 0x1fbc1944ddd890a 0xc2c6544ddf910e 0x378e2b989d69bc3 0x10aa6f2cd5b0851) (w 0x122c5704de785b2 0x14b64f1852c9bd3 0x18526f5c72b1565 0x19f46408ded97c6)))) (q (q (q (w 0x1d026f7c45f08b6 0x195435088631152 0x37c64f889db0e02 0x1c7a6f9c1ff1771) (w 0x100c6f04df58eee 0x37e63b9871e9bef 0x15b26fdc5410acd 0x343a6fec1250926)) (q (w 0x18d46f74dff8a82 0x38063e288029bdf 0x1852701cbb71311 0x27d433e83f31a36) (w 0x1d9c3b589e91376 0x52702c45f08b6 0x15ac2b684f90a8e 0x16402f84ab15c2))) (q (q (w 0x382602f856a9c0f 0x2e12339c6730401 0x18ec6f84b858e06 0x37c64f8872b13b6) (w 0x382e6f78bb712d9 0x38364388b8d174d 0x19f46f7861d0dc6 0xfcc108845f08b6)) (q (w 0x383e23986049bdf 0x384618587030651 0xd2a709c473163d 0x10a2700c1751c02) (w 0x385e1da8e15833a 0x10a270cc30b0651 0x38761f88e1b8326 0x1c72296c0150a59))))) (q (q (q (q (w 0x2ab270fcafd1122 0x34dc4e94e218a82 0x371600a8dc49c47 0x14b2165c6650595) (w 0x14b626b852313c6 0x1d142cc83b511e1 0x27d4449872b14ce 0x46c2b14e2593e2)) (q (w 0x304c2e389d3122a 0x46e2d3845d08b6 0x17aa6e2c9e31b89 0x46e2968dc50236) (w 0x217c2fd86530d85 0x46c6e288430a0a 0x370c386845f08b2 0x162c29685eb0c7a))) (q (q (w 0x1de44d185950237 0x21c45c687848a5b 0x277c642821113ea 0x24542ba89d31a6e) (w 0x1c3429685e10372 0x387a296c63d1346 0x15d471148439b86 0x210c64289df1c47)) (q (w 0x25b431e870d0bc2 0x389438e45e193b6 0x1c342f0811b0eda 0x276c4b6863d1b86) (w 0x25b429689bb0b2a 0x2d4208dc9db1346 0x27d444989bb0e56 0x3754609871d0ef2)))) (q (q (q (w 0x16544f88dc511e2 0x370c2cb858b0b32 0x2dec2ef8e228a5b 0x178631789df0d1a) (w 0x162c2ca8dc50a5a 0x1c344f185310b2e 0x78c4fa452d93b6 0x16644f888f1076a)) (q (w 0x15446e348438b2e 0x2ccc62e84a300ee 0x26ec348850106ea 0x16544218b7b1b8a) (w 0x278c49e85970b16 0x17a42f381871b86 0x46e4d1811b0a5a 0x128c02d8c891ba1))) (q (q (w 0x46c29889a508e6 0x14b614f86768237 0x18222f3c5451b91 0x2d046ea48438be6) (w 0x2d466e889e31912 0x1c342cb8dbf13e1 0x2d444d189db13d2 0x2b94194411b8236)) (q (w 0x299c458832696a3 0x3a444d88930f32 0x1bfc18589eb0e3a 0x276c2cc88f10776) (w 0x1c342cb89f11b7e 0x11cc24384a29163 0x276c458863313be 0x165c4f8870d1b7e)))))) (q (q (q (q (q (w 0x22c62ca858b1b8a 0x276a609c4851ba9 0x304c25184730bc2 0x162c6e2859713c6) (w 0x11746e645e18b2a 0x27a42f089f508be 0x1c342cb89f11162 0x2ca22f0c6ff0616)) (q (w 0x14746e248b18e56 0x26242f084d70b16 0x18a208dc9a30236 0x1c4c5c245e18916) (w 0x27c44f489bb1653 0x1da43b9877713ea 0x2e0e1d98b82970b 0x304e18583f30695))) (q (q (w 0x321608d871f13d9 0x27c43958e0b13d1 0x278c2f98bce9b7f 0x1c941bc896d1be2) (w 0xfcc6df89df13d2 0x26ec5c289890e26 0x16543b989f50eee 0x27b464287691346)) (q (w 0x151c41c411b8236 0x2f3e2b98b6a970b 0x1ac2642c11b1bc5 0xebc1934dbf85b6) (w 0x276c31d86a09b87 0x372407c84568d43 0x299448a8c8d0d42 0x217447888b30a82)))) (q (q (q (w 0x1c0c4438b151062 0x2624389872b0616 0xdec1bb89f512da 0x275c4d1845f08ba) (w 0x32144e9873f0236 0x2f9c7038d2488af 0xde44b681450be6 0x122c08d89d713c6)) (q (w 0x381c313414593a6 0x37ba22ec48b1a4a 0x1c1470146a18e26 0xb6c351896d0bf6) (w 0x2b2c352845f08b2 0x18a44ed82090356 0x22ec3b0867b1b3e 0xd2c2578b8d10ba))) (q (q (w 0x34dc24581070b4e 0xc2c08d89d7155a 0x1c4c64289d30a82 0x1dac4dd89f507e6) (w 0xd2a6e3c9a30e3e 0x169c5c68569020e 0x18b46338e0510e2 0xfcc389854108b6)) (q (w 0x37363b589bb13ea 0x1834242825b0951 0x11cc2c787511b8a 0x37344ed87250b3a) (w 0x371c4ef86a112da 0x1c7c3b589bb13ea 0x32144e989a30616 0x37163168d8293b7))))) (q (q (q (q (w 0x1dfc4f884570e49 0x1c7c34e811b13b6 0x276e2f9845c88af 0x26ec4ef86a113e9) (w 0xde41bb814512da 0x321422b89890e4a 0x323464444579346 0x34ec48a85411b92)) (q (w 0x277c4f88c7d0422 0x5143b389f512da 0x268c392871f06f2 0x115c4f4811b13ae) (w 0x1c4c45841458aaa 0x1c0c3ba89bb13ea 0x262438f876713e2 0x115c4f489a3028a))) (q (q (w 0x51464289d2828b 0x14bc04a80ce828b 0x1b3427d86c4812b 0x27b408d8dba88af) (w 0x11cc251411b828a 0x14be242851f028b 0x1292350c4870955 0x151c2b448b189f2)) (q (w 0x277e37986049347 0x27c63048dcf0c09 0x14c42564c7d8de6 0x2dce0748b72990b) (w 0x1742644c2090c31 0x116c6214dbb8972 0xa5c100445b88be 0x371e1d784289887)))) (q (q (q (w 0x15b42b484971a05 0x7d418b83369a07 0x2afe1728abe9b9b 0x12b4280805b0931) (w 0x10045664dcf8946 0xf41004dd187f6 0x378e1b987269bab 0xd2a623c521188d)) (q (w 0x1e426f7c6d70d9e 0x2f1a6f8c54501f6 0xe4c0ac4bc781b2 0x147429380149c07) (w 0x381e2d089009c0b 0x3c69f4e0b81e2 0x167c2c88d3f946e 0x253e4a783289c47))) (q (q (w 0x389639583bb0e89 0x98a713c3b90e89 0xbce03c81ef05e6 0x1d2a714c48b17cd) (w 0x2b941dc83270512 0x9dc1ef4e2b94ce 0xc6441f43df84da 0x2e9c5e288189c5b)) (q (w 0x258c16d863b178b 0x7340e5877312ae 0x38bc5e789449c5f 0x24cc1bb89370bee) (w 0x38be1bc892b06da 0x7346e14e318e3e 0xb6c5e24dc38392 0x370e3818dc2978b))))))) (q (q (q (q (q (q (w 0x20fa345c8750d15 0x20fa43ac33901b2 0x21a430b4e3381f6 0x38de32a85fc9c6b) (w 0x2bea71cc67d0c2d 0x4a45674afb8206 0x38ee2ba8940959f 0x28c43a4e3d8252)) (q (w 0x38fe16e881890eb 0x39065da88990e39 0x3ec721cafb107d 0xdac18a8363044a) (w 0x7cc01682649c8b 0x391c71e883e9c8f 0xdac6ae895b06ba 0x17c7214e3d81b2))) (q (q (w 0x391406c8e3d06be 0x256a71ec36b062a 0x391e6ae8e458aea 0xad441f81f304c1) (w 0x87c626835f0242 0x392618a836b159e 0xdac56781211c85 0x390e7238941062a)) (q (w 0x392e1b5831515f5 0x39c1c98ba504fd 0x296c725883f0a92 0x25045678e491c86) (w 0xc544a881c71c8e 0x20fa1c9ce3d06d6 0x2504094812102d6 0x2b3e6ae895b0aea)))) (q (q (q (w 0x300271ec5350959 0x40c7194c01845a 0x18f471489489c87 0x2e4e5c986049c93) (w 0x8bc5f9874d107d 0x391c4a08e490916 0x253431f89570a62 0x24ac6ae895b0c6e)) (q (w 0x15dc4a24e478726 0x35744ad8e471c93 0x392e2ff89489c8f 0x1b54256846908e6) (w 0x33da36ac1cf0392 0x315c4a64e4d8b7e 0x393e0e5847d0916 0x12b4255846918b6))) (q (q (w 0x316e37e81cf0392 0x256c62d85331c91 0x3312728ce471aba 0x20fc5f98e4f10d2) (w 0x3944032807500f6 0xe4c4958d5d12b6 0x344c0404cc59c8e 0x393e1c9816b0a82)) (q (w 0x5ac5928e4d0951 0x2e844a284690a4e 0x316c2bb8acf00de 0x1bf466288c11c9e) (w 0x256c4a881c71292 0x391c1c9892b1aba 0x11cc2ee84ac8727 0x15dc5678945164a))))) (q (q (q (q (w 0xe4e1c98d5d12b6 0x15245f9849d0cc5 0x393c03a807b107e 0x35744ad8e3b0726) (w 0x177616d88188727 0x2b3e400886f0c2d 0x3c00a8019107d 0x33162d38d3698b7)) (q (w 0x9fc55f822304c1 0x25341ba81f51b9a 0x255c31f86331256 0x25440e386650ce2) (w 0x45c1a6467187a2 0x165c2b989449b9b 0x391e2cb8e489c77 0x39360e681cb174d))) (q (q (w 0x1c7c723ce4712b5 0x30be0fa8c2e9c9f 0x366a728c5f319b1 0x73c0e58c810cfa) (w 0x10ac55e8dae9b37 0xdd43388c2e9ca7 0x18fc31c892b1292 0x1dbc3b5895712b6)) (q (w 0x256a338ce4f07a2 0x39561bc8c2f8aee 0x251472a87251c8d 0x6ac7294e478b2e) (w 0x258c4ab83f305b6 0x24ac2bb895b0ece 0x24cc33889371c8e 0x393c2cb89450726)))) (q (q (q (w 0x258c5e289568ce3 0x72c3b58767126e 0xe4c4998c2f039a 0x19c47278597128a) (w 0x2f1668d86168ce3 0x19c63388e471255 0x19c468dc71312c5 0x24ca338c3931266)) (q (w 0x252268dc3931a36 0x254438f8e2f13b6 0x366a723c3790726 0x255c39583f30c6a) (w 0xe4c499877312c6 0x24ac68d867112be 0x366e1bb893706f2 0x391e723894d0e3e))) (q (q (w 0x393e338869d0efd 0x1864032847d0ffd 0x2ed443788c10492 0x2e9c565880105b2) (w 0x1c7c727895712c6 0x73c0e481cd0396 0x391c4a281ab1a36 0xde44958377126e)) (q (w 0x20fa3ffc3931266 0x6bc29a8a57158e 0x169c46088e5155e 0x2d1c16382d9076a) (w 0xfcc5658b2f1212 0x255c4b1872b1a76 0x7340e587ff0c6a 0xde449583931266)))))) (q (q (q (q (w 0x25140d5867112be 0x1ffe1bb89371c8e 0xfcc41fcb450eb9 0x7340e5872b174e) (w 0x19c44af83931266 0x1ffc4ed894c94af 0x24ac723894501aa 0xe4c4a8837906ee)) (q (w 0x35639285550ce2 0x316a3ffcafd0c2d 0x2d1e4a885c90b96 0x30fa723c5a717bd) (w 0x23041188b7d0152 0x194037818700c6 0x91456586250c46 0x295c16d89090cf6))) (q (q (w 0x258c4ab85f31812 0x366c3b98949129a 0x19c44af81c91c5e 0xddc49b83791256) (w 0x2e3445d8801176a 0x3544a08117069a 0xe4c4998d1b0e4a 0x91638f81cd0396)) (q (w 0x177432a89d50fad 0x257c38081cf0392 0x72c71c49d58ce2 0x344449b4a57839e) (w 0x22ec3ef85dd187f 0x1d6a2eecbb71256 0x258c6cdc72b0b56 0x9144a285dd1a36)))) (q (w 0x19c44af80d51282 0x177433e89628bbb 0x25244ea8c3e9a37 0x19ec68d894d1b3e) (w 0x25145db892b0bba 0x5dd848a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019703812),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,7674638256168252850309),(25,7674566192526900969608),(27,9150611980787290652713),(38,9261292448533922095272),(65,17614360195764927671581866039235985412),(70,370271745889421828350556932640439307141124),(74,72845344589573134576918664),(77,3189150858733221330172583010611119795462086660),(78,14020088513050473963580),(79,26125523834744210752942738446213621525698821931025),(81,846777897163571333),(83,38884340957047103400135936313234882695),(90,549707643026093256057979797638),(93,72845418376549429549342860),(94,8412562077158187901096),(95,37783211994006760236384288),(98,52896666541324006669254792),(100,11437535333329435811862),(106,136903627546659),(114,100067639189659),(117,38388006981236198748946464),(141,1491011),(153,8633945523490613641361),(162,15369633990),(168,579423947990079194407487381654),(174,255035295425001063863829135382),(176,14647012062339642089476),(181,14429888645),(182,1035950524204638342),(209,12986944728737794727953),(217,14093884496544902029359),(224,114362967720069),(238,13023973324872827199510),(241,38388006981236198614687776),(244,10773132750418941878276),(245,10773348923201055662084),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(268,10846928735012546469894),(269,10847144907794660253702),(270,10847144912193109417990),(280,819750800968704134),(281,1035927981531660455),(282,1035923583082487942),(283,1035927981531652230),(286,15385147566807795408932),(287,1711436585663037531),(290,136904298635299),(309,14794766160564486242338),(329,886403455692537632955302338601),(339,86441664311034065799340054),(340,108203214755541699464142895),(347,118211594469399),(349,11437535333329435811878),(351,115759148765143262890180658),(357,9445872508951535780027),(359,11806208966990563106833),(369,2271892338242268744948661323317264),(373,14093884494344469831742),(377,779215655408902277),(400,837769598330101906),(402,1387141674136010772),(407,14130714927699797540944),(409,119860593524862),(418,118211594543263),(419,1396149973036613654),(423,9187442420738211446838),(424,2576175538829575279709225532833823),(457,12282404899),(458,138555311210687),(459,1053947328648847525),(460,124258908332187),(461,9224227824150620070042),(479,117268165960611931365933084),(480,2515281252579394438835855339831324),(482,8633945525139679756445),(484,8633927506343123763357),(485,9335106447525834768546),(489,38388006967746293205008422),(492,70728949664524332602507421),(495,1135012671898681519),(496,1135012671898681500),(498,314474553079800153585719427120),(511,1134993975838253151),(516,7748667831708851914846762539794462),(518,8633945526239057166495),(521,37783212016524757567905824),(524,549703412597448901392638066830),(555,1153054011597381808),(557,108203546859990918779166787),(558,8634116682269236576424),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,124804368744580),(565,178125984538628),(577,1468220762757849094),(588,1035945575865442438),(599,15237582613718174720022),(601,15053020595190753755202),(603,923326993851793540),(606,932334193106534532),(609,986377388634980484),(611,119860593524899),(613,1715907196182986784),(621,38386863053414549262958614),(624,2576175540341064627155385100779568),(638,107599010140684363347304516),(653,13959757895),(662,1135039063399170189),(663,132506520838351),(671,1787978535861379090),(750,1121495820601720867),(752,130857387614374),(755,15369142419),(760,1837524729771876418),(762,15436906723),(764,16980582641),(783,1121523314164293758),(817,115461875736723),(823,1139536614974398660),(824,16980025379),(825,71637304344289428509073540),(826,111225344864159682825683021),(827,1135039063399170220),(828,1135037413527748780),(837,14462751817976295047214),(842,131957436235982),(843,131957436235950),(844,131957436039342),(845,131407076245678),(848,127007553347720),(874,13135018603977464504355),(885,130568490055422470280331314),(888,138003139313814),(919,1711436585662644283),(926,138555311210682),(932,1085494517078286502),(934,13960265861),(940,2109625634075198725154377962881032),(944,1720444884026638398),(945,38387453479834795660148768),(961,14351864145614343290884),(962,1396185707164516383),(963,14352044302795457003554),(964,14647012050793696116740),(965,10957897438628055236646),(966,14942159955973048942596),(967,15089733908562725355524),(968,7748447747163028619411),(969,15385147571202888736788),(970,1121523314164293729),(971,3514653),(972,3547445),(973,9445602263833815408807),(975,3252489),(977,3318029),(978,314474552489441279634869321759),(979,9445872513900143411373),(980,3318031),(981,127008023117960),(982,3481873),(985,3449113),(986,3514649),(987,3547417),(989,3318043),(990,8191322758107861598354),(991,13171484234767120597040),(992,3547421),(993,3383583),(994,3514655),(995,3547423),(997,3252517),(999,11806425149670160670752),(1000,3252519),(1004,3449129),(1005,123709487833238),(1006,4612194980714644938793),(1007,3547433),(1008,14499618255385133416482),(1009,277330608654923736974124138512),(1010,14610298719827390726178),(1011,14499618272979467206722),(1012,14905446625006743552034),(1013,15089914065743839068194),(1016,1711436586065731685),(1017,77682671352606235182931997),(1020,115154169283443240294711316),(1021,125909249663140),(1023,124825944802264998271008806),(1026,70730204155725630730969234),(1027,208915598835819),(1028,981897982156210240),(1031,129202415255684),(1036,1333122667527872547),(1037,3547457),(1038,3252549),(1039,216059135696900),(1040,3252551),(1041,3318085),(1042,22972136520616394549673988),(1044,3252569),(1045,3318087),(1047,122408425186410819356295234),(1048,126035018231867610875183154),(1049,14610298737421724516418),(1050,127243944051482240049889330),(1051,15532901661179784798246),(1052,127008492937426),(1054,3318105),(1055,11474446838078146199614),(1056,2810177),(1057,127008962543780),(1059,80273342496875),(1060,756685010740740136),(1061,12950091770787864870978),(1063,1026900988382969956),(1066,3514721),(1067,864771401797632064),(1069,1134987379439861884),(1071,3416421),(1072,3449189),(1073,3481957),(1074,2924825),(1076,2941225),(1078,3449191),(1079,3481959),(1081,114362498031749),(1082,56826302738956095549653027),(1083,80273342496894),(1084,122609439654024),(1088,3481969),(1089,1080944183911415920),(1091,124826092412252981700476978),(1092,963850593599782998),(1093,819735405523927094),(1094,1035908187637710950),(1095,1008886589873487968),(1098,3121529),(1099,810728206269186100),(1102,657604719426961424),(1103,38388006967746293204910118),(1105,72845455256526777146785932),(1106,7221300425027028199148616788811796),(1109,1927609364018274324),(1111,626470506292979722898237571232),(1112,1004416529646256264),(1116,15237582629114894729278),(1121,299617157098853693286259228704),(1125,1711437685778686053),(1126,881448370804924729786653646889),(1145,126034354072493372836585513),(1163,711649014467035166),(1180,38387453479834794720493599),(1181,2576165636820860997534586367115295),(1183,1134992872366907445),(1191,3434472669205577010996348624683278762053255172),(1207,3434472669205577010996348624683282611283591174),(1221,15369633928),(1233,122060489285782),(1234,132506520920200),(1246,1117012568181407864),(1260,120410953367750),(1261,8634116683918504018088),(1262,15975411826677053276182),(1263,129757741736132),(1264,7932901679850289528979),(1266,1724947384947867756),(1267,38388006967745192753815583),(1269,299617157098853690537144655892),(1271,1116972980930379896),(1272,8449626707038980866180),(1273,828761848245551251),(1275,74960485212607560323203220),(1320,11806208974138932199455),(1321,11806208974138932191261),(1322,139104864895004),(1323,108203546859990918779166755),(1324,828761848849604741),(1325,855785096552554646),(1326,14093884498194169839678),(1327,14093884498192558907423),(1328,3023205),(1329,3383607),(1330,14093884498192760234015),(1331,3416445),(1332,1715924790650994720),(1333,28318010464902690997973752619012672195767316824068),(1334,131401304367238),(1335,115457101795695841719935038),(1336,945879886451055134943434170390),(1337,132506520928461),(1338,11437512784544503603222),(1339,3383679),(1340,3137917),(1341,38388006981248293578178591),(1342,6936791021115222950025),(1343,123709488226454),(1344,14094073989),(1345,14094344325),(1346,3121521),(1347,309521886338996907253506572368),(1348,11363716799950764785693),(1349,1387154319325175837),(1350,1157562001754161216),(1351,108203214782563847118823494),(1352,3137913),(1353,9150310206077084893214),(1354,3121473),(1355,1157562001888608320),(1356,140754200043689),(1357,11806208974137992675345),(1358,3121461),(1359,136904298733752),(1360,111225640025578959729721392),(1361,1157494381789249600),(1362,2548021),(1363,1153022671891398710),(1364,1040455772025577641),(1365,2629941),(1366,127008023134358),(1367,122060220391559),(1368,6863004042621361627236),(1369,14093884496543291547703),(1370,140754199945385),(1371,11437512780696078565398),(1372,8412724170455587283040),(1373,9150454357554480742416),(1374,2629943),(1375,8633945523490613698722),(1376,67102393593621030745907350),(1377,11363739315200122454036),(1378,2393604140929220610521119093997616),(1379,7674638256169058181253),(1380,2941239),(1381,38385793097219529056239648),(1382,2150158270771006118241827568320546),(1383,93998336402091954316001318),(1384,103366442524819),(1385,896315842521899142),(1386,77380144655278989490192553),(1387,968383332164452484),(1388,299617157098853693286393544736),(1389,2576165636820860997534587172421663),(1390,16643973207),(1391,1121501872546807976),(1392,13758939272),(1393,131957435981998),(1394,3416373),(1395,118211594076295),(1396,9334881264245931221125),(1397,7010591510958125162646),(1398,3137857),(1399,1724914395571945504),(1400,279804976653788186213557207060),(1401,118210789007510),(1402,3449209),(1403,8855473082259450224692),(1404,100059920719903),(1405,828761849185247365),(1406,3383655),(1407,2941285),(1408,1945608371646890016),(1409,1040432680804884615),(1410,8892402623948336406704),(1411,9445818464105330647209),(1412,124825944802264998271008838),(1413,314474553079777614144353992736),(1414,36572293687334791498874900),(1415,101166009729078),(1416,8892199939422498898056),(1417,1400655222401368096),(1418,563017027187785757),(1419,1697925787183644732),(1420,1391681012522451004),(1421,37783433390961692521037844),(1422,96721961162979187773333536),(1423,14430011540),(1424,1711437685778710588),(1425,124259512500402),(1426,14899929238),(1427,138555311251631),(1428,38388006967726499579748405),(1429,38388006751547119590850598),(1430,124826276771579287776452646),(1431,38385793119740276106379296),(1432,37783433390964441904054301),(1433,8633945525140149616802),(1434,257511175503540295367743766536),(1435,13758922888),(1436,15369781412),(1437,1391682112235405372),(1438,1017933926403367090),(1439,15168397490),(1440,1053966022292447367),(1441,11806488217657465503775),(1442,3137847),(1443,1004420928095117347),(1444,2150098843603384418178676142686212),(1445,76171182126845240645615812),(1446,1878069772278464572),(1447,34156139369260885760835601),(1448,15385107008019447037972),(1449,15237542059880044871702),(1450,76171182126845240645615749),(1451,11363716799950899028004),(1452,15385147574505182167100),(1453,1121496924677243028),(1454,11806488200064608370720),(1455,11437512784544503603238),(1456,11437553318590417379366),(1457,579413973614125548226775007380),(1458,114362363814021),(1459,14094442945647475408958),(1460,89464348029142593159110694),(1461,1026920227353051177),(1462,38387896201692564219641894),(1463,1139534965237235890),(1464,38388006895662307666608159),(1465,11363937525265001259058),(1466,309521886338974364513270726688),(1467,287221736446443471758726299680),(1468,287221736446443471758726266900),(1469,633901471333153051283839123660),(1470,833265998501306502),(1471,140754200043701),(1472,37783433354935644281241632),(1473,114852565098911132782436397),(1474,127008492970199),(1475,137454121574547),(1476,14020088513050675093573),(1477,846777897297813668),(1478,3547447),(1479,15975411826677053276198),(1480,70730683680981960566825122),(1481,114856402490096806886588532),(1482,11437512804885938495526),(1483,107598936367221066481573956),(1484,623979815286658158755778363540),(1485,7932969247590541836447),(1486,1157562001888608368),(1487,11474397264393022095380),(1488,35062686146492526164729864),(1489,1121499673590669445),(1490,828761849185280148),(1491,11437553318590417354790),(1492,1121499673590669476),(1493,1121500773102297238),(1494,1139536614974136484),(1495,1873533183140954144),(1496,105563586043937),(1497,14093884494344268267571),(1498,3481897),(1499,16711590057),(1500,125909249327237),(1501,38388006751549868504039456),(1502,1616826354777767958),(1503,1711436585662644275),(1504,1071983720075288745),(1505,7748434239113395355795),(1506,2576158206762330919680454995460134),(1507,8191075032088595030158),(1508,14020088513050675388517),(1509,114852565098911132782338093),(1510,19647332212727234408218646),(1511,125356473065513),(1512,1441220604597764125),(1513,14093884498192089227295),(1514,8855464075059792781364),(1515,810733703222796349),(1516,1153054011731583152),(1517,11437512784544503349267),(1518,62870636662092569238446216),(1519,14093884496544566927454),(1520,17613853160286055090968586459025743899),(1521,3137895),(1522,105565935476894),(1523,127008962560166),(1524,117658348609669),(1525,3121509),(1526,1013428127752904902),(1527,123709756727494),(1528,118210788769939),(1529,118210789040275),(1530,14430027926),(1531,9150553435095270719608),(1532,14020097521898996146236),(1533,1396180759832092691),(1534,136905372737720),(1535,2576140873485644109582156943425570),(1536,1071983720276615343),(1537,2393604140929220610521119093817382),(1538,1416267480067650669641118391654492923136122914),(1539,107601666485343975495213154),(1540,14093884498192089145375),(1541,5192893616363044919269152202686623),(1542,13171484235866900856880),(1543,108203399286036679835312198),(1544,128452722234086737939316774),(1545,93696437024588977114882070),(1546,77378373727311667630825632),(1547,1117018059497611305),(1548,38388006850631808615448607),(1549,15680241429891131244592),(1550,8523251547150365376687),(1551,869298094457921700),(1552,6936804533563976507539),(1553,846777897163235461),(1554,9445872513900143747260),(1555,127008760733831),(1556,10921215660898096906281),(1557,314474553190503138225203839024),(1558,1031448570488758405),(1559,16643792931),(1560,1153054011731746992),(1561,3166850110876437549465608523531967169692860433),(1562,9445602261633180622909),(1563,5192893616363044901254205212475552),(1564,1080989263015518249),(1565,8523224525002509566087),(1566,16913490106),(1568,67102393539577835217404049),(1569,810740302977540228),(1570,14093884496542821785631),(1571,8781650092015765151889),(1572,9298023808193663434908),(1573,8449437547608159715461),(1574,828762948898250902),(1575,108203214782563847118823462),(1576,127007552766087),(1577,111225861386506744800010288),(1578,1080943079768596521),(1579,108203325436006141721624614),(1580,7748461272806525780115),(1581,1053962173398220835),(1582,132506252263560),(1583,6494006103054195196039),(1584,5192876282482411811793592086970527),(1585,9187334333803909259399),(1586,9335106449725394895010),(1587,886403455877045606638934597702),(1588,130857387729094),(1589,8855301925678172479529),(1590,14093884498194169970750),(1591,1085494518889906311),(1592,9297978754048064987190),(1593,9298194926832661831741),(1594,999917328870596767),(1595,77380144655275690485457056),(1596,1130533264211607716),(1597,14093884498192089202719),(1598,8449559153044570308740),(1599,136904298733749),(1600,14093884496544566927422),(1601,16711606441),(1602,132506252247176),(1603,115457101777677044089806879),(1604,108205022599511867673821254),(1605,936862535100989575),(1606,118211594150023),(1607,38825129559574344707721234465485113576522139844649),(1608,119688342092277903713206338),(1609,58337607596435821894566047),(1610,139104865599608),(1611,579421832369791269522193391749),(1612,9150589481488032718968),(1613,9335169512214403211384),(1614,122406174359337265258348548),(1615,869299193969549462),(1616,115457101795695840444506143),(1617,13135108664975164244003),(1618,968383331761438748),(1619,7932924193449842868350),(1620,11437512784544503578655),(1621,122060220588167),(1622,1711436585662636061),(1623,9150553421901131186296),(1624,968389381894627487),(1625,2804215866271247515654),(1626,869298094457921684),(1627,16979574812),(1628,9150584977886995742750),(1629,115461233888888550155075646),(1630,13134604256868827963428),(1631,108203214755541697383784486),(1632,9298127387684947132540),(1633,1396146124343336982),(1634,15503908959),(1635,114859759342610675168288800),(1636,1711436585662685243),(1637,108203214755541699262603271),(1638,3088741),(1639,1139516820879220884),(1640,178126320082948),(1641,107598678076773038438522948),(1642,1139516820879220900),(1643,1720444884563615838),(1644,130857387704535),(1645,107602773289988398068310052),(1646,11806488233050628382752),(1647,7708197100478817945883887129886780),(1648,108312969494662),(1649,89464347758918367367462917),(1650,8634103167071704154212),(1651,10920940921525859852293),(1652,7932955736241568268447),(1653,118207567093831),(1654,963857187447693335),(1655,59489443474633438990124932787513712672),(1656,14093884494345342009403),(1657,11437512780695877238815),(1658,9298167939327006572692),(1659,70730204196258027511496836),(1660,15053047628335000698926),(1661,132504439890053),(1662,1085494518957400239),(1663,981902380337037398),(1664,77378373745326066475860127),(1665,8523395679379461947524),(1666,614081130122138649675026276472),(1667,139104932602040),(1668,132506654990502),(1669,108202919607636520111366185),(1670,74961592138865116760277112),(1671,122060220809351),(1672,16711688373),(1673,118211594346631),(1674,1950094376940568608),(1675,9150553435095270621214),(1676,14093884496544365264951),(1678,74961333834901890245099640),(1679,114362498031751),(1680,132504439890055),(1681,15237582629114894598206),(1682,8523413684433464918150),(1683,115154464449364470646194244),(1684,37783433336941040001228877),(1685,38388006981236198748717085),(1686,1117025213370474616),(1687,14093884498194169970782),(1688,13208332683068297371689),(1689,14094540948),(1690,16644030561),(1691,15503966423),(1692,11474446839726003904543),(1693,4686035998005652668447),(1694,123160269275294),(1695,1080983771162443888),(1696,15237582630764162039870),(1697,8228216242957416915008),(1698,1932061833804546056),(1699,1400637077774827528),(1700,8892384591956164354210),(1701,103366442524835),(1702,136905372475576),(1703,626461136084909589234153734276),(1704,38387453493345593602605087),(1705,108202698242201285109932073),(1706,4624854909797813294788254985568404),(1707,38388006981236198278955037),(1708,38388006913682203868397597),(1709,11843341154166113714198),(1710,16711606453),(1711,131957436063918),(1712,8523188488507969568903),(1713,1468220762757849127),(1714,136352327540800),(1715,86441664383096057883779086),(1716,11437445232199360462895),(1717,93696104915636158038458375),(1718,3456759802610970293228846808983953707645419524),(1719,108203214755541699263078479),(1720,114852565098911132446892085),(1721,579423948211471653439678988439),(1722,108313439436965),(1723,1153045213557817503),(1724,314474553190503138225204027472),(1725,139104932864184),(1726,1711471770639220852),(1727,9445818459157528420528),(1728,125909249106053),(1729,309519165813126866773551358005),(1730,8855464068462723014696),(1731,1724947384947867708),(1732,1724948484660822076),(1733,314474553264303617619523969053),(1734,14093884491596093440062),(1735,115457101755155197662339103),(1736,1607853794233516092),(1737,14093884494345812033598),(1738,1121527164602957921),(1739,129757876101316),(1740,815243901531111464),(1741,115457101809206640400670807),(1742,1035923583082487959),(1743,1121527164602982497),(1744,127008023118020),(1745,314473646385435442613838397520),(1746,569509848836932696514374058118),(1747,1153054011597529264),(1748,13245334269154263154750),(1749,118210789040263),(1750,107598678099293235598630948),(1751,1396180759832092707),(1752,1126026915805282482),(1753,4612194980714980483113),(1754,314474552489265612859512143894),(1755,7268863942938726662278),(1756,1121523316177100897),(1757,1008928925903593630),(1758,299617157098871729127997325380),(1759,111225344864159681416273961),(1760,130857387704527),(1761,1387177409069359139),(1762,309519165776233378626132254773),(1763,11806479192865823432736),(1764,15369650324),(1765,1873563973359403112),(1766,11437512798288398925862),(1767,1076486769141743812),(1768,21103644591356310488466181658901839906),(1769,127008023019656),(1770,887308094182588581),(1771,15504023716),(1772,15839568036),(1773,2924853),(1774,118211594543254),(1775,2474746160557239841457292339200020),(1776,11437512784544503603231),(1777,140754199961769),(1778,292173496603584993957834391574),(1779,11806208975237504303121),(1780,127008023093384),(1781,14093884498192558989367),(1782,115759001155155279460712518),(1783,1396180210076278806),(1784,99516138307731),(1785,125909249466501),(1786,16711950529),(1787,11437553347727475515423),(1788,16712081633),(1789,14899929286),(1790,999917328669073543),(1791,14899929223),(1792,2393557084698662332589892580884502),(1793,981889732597473426),(1794,1053966022494265479),(1795,139104327958556),(1796,968389381894496391),(1797,1139542654636695573),(1798,13245334237813953413158),(1799,15839568098),(1800,11363757332347545362452),(1801,15369691284),(1802,1441187619047702557),(1803,1441220604597878813),(1804,11363716799950899027988),(1805,1441187619047702559),(1806,1441187618913443871),(1807,1616858794599284840),(1808,15503909014),(1809,131955221045360),(1810,14020097521899197079581),(1811,14020088513050674896941),(1812,127008962699430),(1813,15385147571202418950189),(1814,815249947838414883),(1816,1121498024188354595),(1817,815233455163998243),(1818,89767096033440752204529702),(1819,881451091183207301929778298916),(1820,886403455877045606638934573094),(1821,16979255331),(1822,132504305672328),(1823,10920981455571303817233),(1824,1337635617702314088),(1825,99515802632227),(1826,16643711011),(1827,14094316844858177626215),(1828,15033376803),(1829,881482221023021842933630664739),(1830,1396185707835744291),(1832,130857387729111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x365c2f984df1695 0x252431a8473129a 0x1c941bc8e311256 0x177434e867112a2) (w 0x1cac2d58b6c8bbb 0x24cc0e681cb12c6 0x251406a89410726 0x356338895f048a)) (q (w 0x35449b83771a99 0x391406ac5dd12ae 0x2e347268962848b 0x177644d83931266) (w 0x169c4b1872b16d9 0x19c44af81cd0396 0x38ca4eac3931266 0x25244d28dc900ee))) (q (q (w 0x18cc317892b12ae 0x275469b894d0c6e 0x15dc4a2854102d6 0x1bec38685dd0e3a) (w 0x3544ad867112be 0x9144a083931266 0xcdc6118e2c8bbb 0x9a411482231666)) (q (w 0xdd44a881c704c2 0x1d224eac5dd126e 0x20fc6d747498446 0x256c1c989330e1a) (w 0x19c44af872b01aa 0x24240dc8e4896db 0x2db41f384030896 0x177449b867b12c6)))) (q (q (q (w 0xe4c49980d512b6 0x1bd443a8e2096db 0x1d245998b6d0c46 0x25440e382fd1606) (w 0x177449b83750916 0x1c746668ca2838f 0x1c344a486390caa 0x257c37d83931266)) (q (w 0x1d2606a895b0ce2 0x275423782f10ced 0x17cc0fa86070c12 0x19c40e389570e92) (w 0x3320e3c5dd126e 0xb1c46081b51abe 0x33cc40c8e3f1212 0x1f7c15e8c2700ba))) (q (q (w 0x189c3118d25171a 0x1d2438e85f31136 0x7340e589570c7e 0x19c44af86fb0e1a) (w 0x3544ad85dd126e 0x24ac24583931266 0x17c710405d838e 0x122c1c986271a4a)) (q (w 0x1945d041b5838e 0x14c42518c5d08d2 0x252401b863d128a 0x24ac02e81b50be6) (w 0x1bec2aa848b038e 0x19c44af80d512b6 0xdc1228940806f 0x1762a28c58806f))))) (q (q (q (q (w 0x6d64a486551945 0x25442bb8b411289 0x256c12289411c86 0x9144a08e1301aa) (w 0x120c40f8826838f 0x185c30c865f09de 0x217c57e8ca30bfe 0x72c38e88931122)) (q (w 0x73c0e480050006 0x19c44af86fb0e1a 0x18bc1c98933048a 0xdc4a681c71292) (w 0x24ba001c0d512b6 0x6d2002c0031b86 0xde001892f0e06 0x25442cf859118b5))) (q (q (w 0x11cc2f98b9281ab 0x18dc31e894d1292 0x6d6001892f0e06 0x392a0e3c3711c89) (w 0x7242a98dc908d2 0xc4978703039e 0xe4e3ba871e848b 0x37244a4863b12ae)) (q (w 0x1c920dac1b512b6 0x24ac72285dd86f6 0xcac0748245036a 0x20c429d8005126e) (w 0x1c0c0e781c9039a 0x217c5728003125e 0x2b9400241b594ce 0x6d43958962848b)))) (q (q (q (w 0x19c60f78268836b 0x23044ab85350da9 0x92416c82db00ca 0x1f5c0e481cb1032) (w 0x73444387f510c6 0x370c39587ef039e 0x1b56001892f0e06 0x1d6c3b9869f12ad)) (q (w 0x15cc2ab871f128a 0x1cac44387430daa 0x1c0c0e781cd12c6 0x22b43f783af1166) (w 0x15d44ad8dc30f32 0x24ac001892f036a 0x24dc2ba895b06e6 0x373449941c7838e))) (q (q (w 0x1ff40e681cb038e 0x18fc38e41b5836a 0x73e26c8604838f 0x1c9236aca571299) (w 0x6d62ba895b036a 0x23923a4c7690e3d 0x21c240fc3ad0b42 0x38ec4af48758f32)) (q (w 0xdc468341b5836a 0x6d438889629183 0x256e4568b20836b 0x1c0c1d78b3b1b85) (w 0x24bc3b3895f12c6 0x154a4eac71f0006 0xe4c49b4a5781d2 0xd1406a49d593aa)))))) (q (q (q (q (q (w 0x1cac4848b1511ca 0x257c4a2896316e2 0x24cc38f876b0eee 0x15040e681cb06e2) (w 0xc49781b51282 0x49c5a38b2481ab 0x167421583f91212 0x1da44b189450356)) (q (w 0x20645da88170e3e 0xc1be81b51282 0x27544ab82db0472 0x35449b800512be) (w 0x11cc3a88d9691cb 0x18d438f8949129a 0x144af88e50c76 0x27544ab80d5126e))) (q (q (w 0x1dac38f40058e4a 0x255c16d893701ab 0x1c4c36a48e593aa 0xdc44b1848b1266) (w 0xdc23987250952 0x19449b88e512be 0x72c40c824905b6 0x25044ea89570392)) (q (w 0x2ed43f78afd036a 0x1600287f510c6 0x122c4ed835917cd 0x1c944a4894d1c42) (w 0x8e4002863b0c6a 0x255c0da894112a2 0x207c597400593aa 0x257c3b489450356)))) (q (q (q (w 0x72c5b087fd048a 0x1c7c001892f039a 0xdec49b8c831266 0x258c002892b0e4a) (w 0x164a88c5a8007 0xde400847d1821 0x1b1436684fb0d35 0x72e03282488393)) (q (w 0x30ba0e6c5411501 0x162c00240038006 0x12142b340058b2a 0x1b56319871c848b) (w 0x14122c5c30489 0x25042a08003128a 0x2f8c5ef4003836a 0x6d65a987ee800b))) (q (q (w 0x14b222fc45f0be1 0xdb463144e389c6 0x17c63178c568a5b 0x321a22dc70f08b5) (w 0x18d414948198e26 0x207e3168c668527 0x172466c7051199 0x64c6b3405d802e)) (q (w 0x65e0cb82ce91cb 0x30da167c7031c49 0x1c344f5490986d2 0x24be1f98b2c9257) (w 0x3542499c1a51661 0x1c1c56d49378332 0x229638288a49283 0x337a49dc7071275))))) (q (q (q (q (w 0xb5c20949458e02 0x173c25f85d28827 0x174e3188d0a8b9f 0x366a40fc70f103d) (w 0x1bfc49549498e22 0x25363818d8a9257 0x254631b863d1435 0x255e4bf807f11b9)) (q (w 0x257e4bf807713dd 0x33524b1c0d917e1 0x1c3c5e249d583da 0x78438285fe93d7) (w 0x3bc64e4adb8bde 0x6440240ef8006 0x34c6658b48900b 0xcac19382a5070a))) (q (q (w 0x1e645af834d048e 0x1c5c1858b8d0fbe 0xc9a581c0030422 0x1e6458182470506) (w 0x2c0e108830b0fbe 0xaa4157878b048d 0x174c10887170c62 0x332c069878c8553)) (q (w 0xcac2ff834d004e 0x1f54572885f14c6 0x46c18587050fae 0x78438b85ef0682) (w 0x9e00182110c62 0x1e64581801f0655 0x1e2e1a0811b0616 0x17f401184d108d5)))) (q (q (q (w 0x9243c588670bfe 0x1c143f48823004e 0xaa42f782110c62 0x174c32281e10616) (w 0x14f437548238006 0x207423546eb8e6a 0x1cd6268846b9066 0x208c39a86eb1049)) (q (w 0x17fc2fe84d1050a 0x46c382878b10ce 0x174c3228d310682 0x18641248049048e) (w 0x17bc38b82110c62 0x79c19546eb8006 0x84c03482488e6b 0x19ac17c86cc80d3))) (q (q (w 0x20962fa86f88f17 0x17fa419c573137d 0x2c0e382832b1bb6 0xd261c283870691) (w 0x357a596cb950c2d 0x287c6724b318572 0x2bec37b8a829683 0x16c42d68a0895f7)) (q (w 0x24642d589288b5b 0x36446d645ad8b5a 0x2d2632a8d78968f 0x2272595c30b1655) (w 0x236400a800f0032 0x229642f88a496a7 0x109a5b6c3b30e89 0x1c4c1858b719ab6))))))) (q (q (q (q (q (q (w 0x2e42ed4b9387e6 0x15c02d856c972b 0x2a46548871c9743 0x2c2e2811f1a05) (w 0x122c5f74bc5802e 0x1cc42d9875a97e3 0x16cc2db8acc9823 0x206c2134c238006)) (q (w 0xc04d4c2f915a 0x2f860018be08137 0x3012619c0031865 0xc5ff4c058006) (w 0x25be001896e97ff 0x1e0a041c0030105 0xc00347838006 0x1e3e001878e800f))) (q (q (w 0x1e323c4c0030f11 0xc3f4478d8006 0x27e001809e8fd3 0x1f923f5c0030fd5) (w 0xc3c347e58006 0x1f8600187e08f0f 0x2b32135c00304d5 0xc1714acd8006)) (q (w 0xf0600183c085c7 0x58261bc0031965 0xc6b641618006 0x315e0018dd0987f) (w 0x386a001c003129d 0x15cc4b8494f87f2 0x316e07c884898b3 0xeb44c085a111d1)))) (q (q (q (w 0x204c4a78c63875e 0x321e1d78b2098cf 0x25d42d087051302 0x3a40788dc911d2) (w 0x25c42a08c6714ce 0x1b745d94c9d8ae6 0xca43678d929767 0x253c4088a771766)) (q (w 0x16c41fc8c9d18c6 0x12a2631cc6715ca 0x6645bc4c6788ea 0x16c43af86d11766) (w 0x1f4c10d4c9d87f2 0x2954525421b8f1a 0x16c452e80f10aee 0x34f23e9cc9d07f2))) (q (q (w 0x27f252ac56b09fe 0x2ce2651c9fb1bae 0x27ea659cdc90de6 0x320c4764ccd88e6) (w 0x320c4db4cdf8b42 0x9ac0ed8c6319be 0x5dc0a482b10f72 0x3c409a8de102ea)) (q (w 0x6642d883f901da 0x1e343f447b98c8a 0x1f0c53187b898c7 0x1d840cc84291022) (w 0x1d7c39982eb14ba 0x1f4c64e83f90b62 0x1b445d9819916ee 0xbae1fc85b10ebe))))) (q (q (q (q (w 0x1ee64bf81e116ed 0x288c3dc82270bc1 0x281451789b51ca2 0x168407589b68bc3) (w 0x320c5bc80f111da 0x1c3c38387130bc2 0x19ec17586cf0e22 0x6642d88bb30ec2)) (q (w 0x384c50d47b987f2 0x1f0e4bb89fd03c2 0x388424583590c51 0x27ec0f089708fa7) (w 0x1f4e3e98724993b 0x1f4c4b481e11355 0x3a43e18d9f193a 0x17843dc8b7916ee))) (q (q (w 0x1c4438787070e26 0x2ecc33d82eb0d9e 0x6642d883f90ec2 0x178668a88ba85d7) (w 0xbae0cc83f905d6 0x1ee614c828d0d8d 0x17bc33e862d13d5 0x1c43c1879c8f87)) (q (w 0x7ac3c687cc8f07 0x1f943e882188f3b 0x3c00a888e8433 0x185a3e6ca110032) (w 0x2bf41a68cdf8dce 0x20fc5af4ce5971a 0x33ce10a86890802 0x342e2a481210ad1)))) (q (q (q (w 0x129268ac1e10655 0x11b4699802d09ae 0x99c01782609a37 0x2e460e98b909a63) (w 0xc9c19480250f39 0x1cac194899e804b 0x1ab23cec7450dc6 0x29dc341875b09d2)) (q (w 0x354644c88811122 0x189a6adc36b1715 0x294a6b3c229092e 0x35b61f8834b157a) (w 0x22d26c5c02d0949 0x8443ae82470fb2 0x1cac389867d0c6a 0x1c6408b834a9b23))) (q (q (w 0x10d43914d938616 0xbf44bd4d9b8876 0x18e431e8daf946e 0x193429886c29b87) (w 0x19443ab4dcd8c96 0x192c7074dd18c96 0x41c7104de18c9e 0x1c7444d8b8d0696)) (q (w 0x386e37f830b0e1a 0x130420885d11a6d 0x386c4d84e25898a 0xf9c2b88cff1c4a) (w 0x13043e68d9b1476 0x23fa70dc4c50976 0x166453387450776 0x24843958c7b1166)))))) (q (q (q (q (q (w 0x28041f384111486 0x226c5c68d929c4b 0x1c2c71289b10e3a 0x389637f83e70aaa) (w 0x9e41908bc50839 0xd6c7104bc584fa 0x33fc2a086f9178a 0x130425d86511c4a)) (q (w 0x386c191864f098a 0x374451f8d9b1476 0x287a1adc43b085e 0xd6c6e18bc59bc2) (w 0x37421adcd9b1476 0x188a6e1c42f0876 0x338470dc62500c6 0xce437b83190aa6))) (q (q (w 0x3896327864d067e 0x386e327864d1c35 0x389407d8103101e 0xd6c4cb8435085e) (w 0x10be6e88a3e86b7 0x36ba21ac21116bd 0xd1a6d7c6330c6e 0x29ba712c211021e)) (q (w 0x15dc3e64a6f8e56 0x138633e84e09c5b 0x28dc6f08b411486 0x36bc2bb8a111b9a) (w 0xb1c3848dc3147e 0xd6c515843b07ce 0xd6e25d84c1098a 0xd6e1ad8d9b1475)))) (q (q (q (w 0x28fc4cb83d10ead 0x192c32886fb0dfe 0x1cac58b871c8877 0x2d06720824c962f) (w 0x824108835f1361 0x370e239860a9b37 0x28026cdc3151b35 0x1dc47164dcd8aea)) (q (w 0x1c2438e86fb147e 0x38be26284c10976 0x370a718c7251475 0x2b326e1c64f0c96) (w 0x8441254e338cba 0x30de0768c369c77 0x28dc255847d103d 0x1bc46c83010a66))) (q (q (w 0x290c5e2897b00ca 0x366c71d89b09c7f 0x93412581e1132e 0x387c71f4e438c62) (w 0x1bf4521870f0c62 0x390a70fc97b178a 0x15dc5088e1f1c82 0x25ec318835b058e)) (q (w 0x2f1437e8a430e1e 0x7841b489969c7f 0x1f7c71d824d1362 0xb1c70f871d1136) (w 0x290c387897b0c62 0x13147168bc50dfa 0x387e71f84bb0982 0xaa414583a70fd1))))) (q (q (q (q (w 0x2bf419385fd004e 0x1f5c3ea8ae510be 0x28fc38281e1048e 0x37444cb82110616) (w 0xdc421e83771362 0x17bc32082c7088e 0x9e4bd8bc50c62 0xc9c1fd828b1045)) (q (w 0x2b94387830b086a 0x17f43ea8afd14c6 0x17bc0f087d710be 0x1dac6e842a98c62) (w 0x19546a68a369ba3 0x35361ce8dd1147e 0x36761af8d9d06c1 0x26c46a683270612))) (q (q (w 0x2b9442f85fd0552 0x183c1ad82790fae 0x9c52186310bde 0x25ec0f08e1f1476) (w 0x16c41f24d4d978a 0x1ddc51f87cd0caa 0xc043918a370ed6 0x49c490806f11b2)) (q (w 0x82410889b106ca 0x7846a6824d048e 0x2f14318835b058e 0x131467f8a4312f6) (w 0x28ec01384bb0982 0x366c4d84d4d9c3e 0x227c51f4d9b8422 0x1c8c3ba876b146e)))) (q (q (q (w 0x1c146a64d9b9b36 0xd6c1638d9b132e 0x9c5218bc512f6 0x28ea1adce1f1476) (w 0x16ac1f24d4d9c3e 0x1ddc51b87cd0caa 0x131426084bb0eea 0x28ec6838723147e)) (q (w 0x290c31882c71c3e 0xd6e5e2897b06b6 0x35326cdc2a9048d 0x10ba013c35b004e) (w 0x2ce450f435b8caa 0x22644408c5306b6 0x1bfc38b864f0e3a 0x265c51d8daf1486))) (q (q (w 0xdd421e837b1362 0xb1c1b7844704ae 0xd6e01382fd146e 0x2842217c0f111fd) (w 0x220455085170b2e 0xb1c21d871d1132 0x131426082fb16a6 0x28fc33e870f0976)) (q (w 0x9c17e8a371b5e 0x2bd4717443b9486 0x1f3428b8aa110fe 0xb1c6d7843b0ee2) (w 0x131426082fb16a6 0x28dc521867d0976 0x10ee51f802705fa 0x28ec3b5835b0e4d)))))))) (q (q (q (q (q (q (q (w 0x2f1221dca3f0876 0x19545e2443d8c5a 0x1dc644c888118a6 0x193c32885410df1) (w 0x1dc438e487f862a 0x28dc38782c70df6 0x10ec21e8e311486 0x9c17e8a3706b6)) (q (w 0xd6e6ca87cc804f 0x130425d864d0eee 0x34da21dc64f098a 0x33fc508843d8bbe) (w 0x10ec51d85750aee 0x10ee26284c10976 0x19342ba8cd919fd 0x193c26284c10976))) (q (q (w 0x130638f8a3a8977 0x9c515843b0976 0x10ee3958740804f 0x23fa262c597147e) (w 0x18123b8ca3f0b42 0x9cc550c6071baa 0x27725a9c64f0c96 0x12ec51d49dd820e)) (q (w 0x189412887248977 0x353625d864f0c9a 0x28443b985370d85 0x353418183051b2a) (w 0x9e432682730976 0x12ee013864f0c96 0x16ac0d5811709b5 0x24840c9893a89b7)))) (q (q (q (w 0x272416385c51486 0xebc51f493b804e 0x287c55886069a9b 0x193c325827d04f2) (w 0x193c3268bc09563 0xebc1d687709783 0xfe40c9842a8ee3 0x37461f98a429b5f)) (q (w 0xa1e143828b0bf9 0xa2e0138dd11391 0x37560d3807f11b1 0xe744078319066d) (w 0x3754461807700fa 0x2724163825d04b2 0x12ec5158709004e 0x154c2468ad29bab))) (q (q (w 0x26c270fc5410952 0x10ac1ce8d5b1ba2 0x9c4e482c71186 0x1c2438e889b1036) (w 0x23fa6adc4bb1456 0x356c0ce88ff8b32 0x387c23485ff03b2 0x284438e889310be)) (q (w 0x25542ba85771402 0x17bc38480271392 0x12ec515862f1baa 0x203a558cab10dfa) (w 0x18bc5e24d5b98ce 0x248449d8c749bab 0x26c42bb81931422 0x226c40d84270516))))) (q (q (q (q (w 0x1dc46ea871d1186 0x28ac38482c70a82 0x2ac44cb86ff0976 0xa2e6e680271392) (w 0x109a49dcc831361 0x18b42704ab19556 0xa2c5db8a3a89c3 0x205c2ec8c1a98eb)) (q (w 0x28440d5842b0ec6 0x19f4163871f0ed2 0x9c4e484bb1456 0xb1c270862d147e) (w 0x290c25d8a2b0e1e 0xca22ecc28b1476 0xd2c09a85f91a9a 0x12ec515870f0616))) (q (q (w 0x2b9449d80271392 0x10ac408881314c6 0x28dc17f88d9034e 0x290c4e482c70bb2) (w 0x1c14013828b1476 0x24ea2eccc75132e 0x95c39248d987e6 0x23642ec8a1f0c0e)) (q (w 0x192c1458a3b1486 0xa2e01389c90c9e 0x136c2ecc5411401 0x1c7c37c87731422) (w 0x181c5a987250662 0xb1c327864b0ca2 0x272413c8273060a 0x136c5b5493b804e)))) (q (q (q (w 0xdf438f87731422 0x9e41398305058e 0x25ec01389c90682 0x7843828d9a89b7) (w 0x136a60dc6310422 0x20a26dc7251276 0x91c49dc30d061e 0x2b943ec832719ce)) (q (w 0x2e0440988150cc2 0x1c0c31881e1085a 0x287c0d5872b075e 0x1d9c5a98a11147e) (w 0xb1c4f186410ee6 0x25ec25d8a2b1392 0x9e40138273060a 0xdb438f8641932e))) (q (q (w 0xa2c39284db1362 0x84465f8ba689b7 0x2bf444d8b8d0e1e 0x1e3c4164c759122) (w 0xc4c2b084ef0906 0xd1c3ae80450042 0x38ec5d38c75048e 0x1cac10883f31bd6)) (q (w 0x29dc44d87df171a 0x18dc37d871d1122 0x348423040218e1e 0x1162518cfb17e6) (w 0xc742e2841b06cd 0x9f413c81211a16 0x123423a880e84fb 0x123413e880f16ca)))))) (q (q (q (q (q (w 0x844d88955008a 0x14dc361876d147e 0xc14326864b0606 0x28ec508827904e6) (w 0x28ac145897b09b6 0xb1c01389c90976 0x136c51d8dcd13c6 0x28ec2b88a008043)) (q (w 0xe0a022c02109b6 0x9ce1b38365062a 0x9ca13ec6fd1789 0xf9c1f989b1024e) (w 0x2d0c49081ab0856 0x9f438e889b1036 0x18dc38782c7008a 0x12ec515828b12f6))) (q (q (w 0x9c4e484db1476 0x15dc50840218042 0x860108a42804f 0x1f92022c6fd0e39) (w 0x28fa139c1e90f96 0x28ea181ca110b2e 0x94c11a43138aea 0x18c6d5425380b2)) (q (w 0x38221c1c2350466 0x2fcc6ad441b80c6 0x28ac384871c89b7 0x17c457e88910976) (w 0x106c11b84db08fa 0x9f46ea8de1143e 0x94c1048a2b0a82 0x373413c84bb0042)))) (q (q (q (w 0x9f63408acc84a7 0x190226dc2531c61 0x28ec52184db06da 0x9e4145823304a6) (w 0x1302010c4bb0042 0x313a010c02104a6 0x8c2119cb6910d2 0x208a129c6251c36)) (q (w 0xa2e0f08dad15fe 0x193c13c864d04a5 0xee41d3828a84a7 0x9e638186550fba) (w 0x94c5158b53143e 0xddc1bd899712f6 0x2c4c6c9428b9362 0x130639587428977))) (q (q (w 0xa2a26dc5731421 0x28fc3ba8a3706e2 0xa2e392871f0ed6 0x136e38f876909b5) (w 0xcc44bd8dc316d5 0x1be43b48a1106f2 0x194426d8a010a82 0x13be38f87250c9e)) (q (w 0xfcc2d0842f16f1 0x10be3b883091362 0x203c578847514ad 0x10bc1b98b8712f6) (w 0x37846468a1f0e0a 0x1be40d58767146e 0x194426d8a010a82 0xbac49087250c9e))))) (q (q (q (q (w 0x290c14589c90ee2 0x1da450884ef132e 0x34c012442f8e3e 0xc2c21a83290696) (w 0x2d845c1809d042e 0x2e343958703075e 0x22cc53388bb0f32 0x2d82012c3f314de)) (q (w 0x2f0431289b10412 0x25ea069c64f0c9a 0x85e3928379179e 0x176a26dc1e31361) (w 0x169c19387f710aa 0x49c4bd8b2503c2 0x1be418484db06e6 0x24842b98a010a82))) (q (q (w 0x85c4cb83af05d6 0x1c9432885f70e02 0x193c4e481ab147e 0x1dfc363850d1486) (w 0xa2c38f842f0bae 0x85e325864d0042 0xcc437c85730bb1 0x370c32787250ca2)) (q (w 0x2dda198c217143e 0xdcc4d888d90616 0x265c5a98703075e 0x287c6e181d90662) (w 0xa2c4e481ab042e 0x290c392842f147e 0x28ac16d84e0842f 0x94c4bd871307e6)))) (q (q (q (w 0x27241b683791362 0x1c942178a3f0516 0x28443b98a371486 0x28aa198c71f042e) (w 0x34c26dc713004a 0x22b41b98b8d1362 0xebc3ee809d12f6 0x27244f18331132e)) (q (w 0x290c39587250516 0x1dcc51b842f147e 0x34e38f82171422 0xfcc51582db1b21) (w 0xde44d8825312f6 0x28fc14589c906da 0x28dc5218725085e 0x1c7c10b8a110ee6))) (q (q (w 0x34c50f8dc303b2 0x26c431284da84a7 0x265c5a98373049e 0x34c50f8dc304a6) (w 0x85c5088773146e 0x10bc51f87251486 0x193438f828b1392 0x323a069c9e30c9e)) (q (w 0x229c4548afd10c2 0x320210bc5ef1142 0x22dc04e86af0842 0x2bf44378a6710f6) (w 0x1cac33e865510d6 0x196432b8acc84a7 0x78432a823c8517 0x78438283268663))))))) (q (q (q (q (q (q (w 0x10be1f987588843 0x272012c70f0049 0x2bb421344db985e 0x38da277c70f14de) (w 0x158638185ef03c2 0xc9a2b8c1610fc9 0x1a1c3ad45d9861a 0x14c401345f18b5e)) (q (w 0x84325864d0d8e 0x2f0a013c0d31476 0x19062a2831d023a 0x33c2013c027146d) (w 0x1954262464b87da 0x224c5338de1143e 0x25ec38386fb038e 0x165c51f80d31476))) (q (q (w 0x1e22262c0271422 0x13123acc7e5041e 0x13160698a3b0aee 0x290a3b8c2db084d) (w 0x2f0451544c5898a 0xc4e0698312901f 0x34c51d8633101d 0x1f6a411c4c5004e)) (q (w 0xa0c56647db824e 0x21a63958bde905b 0x224453b8bdf101d 0x290c383872b0e3a) (w 0x9c18186fb098a 0x203e41180d31476 0x1bec3838a9114b9 0x21a246cca431047)))) (q (q (q (w 0x28ac31989559522 0x100c49085c51a6e 0xc0c37d8a111486 0x1c341898a01004e) (w 0x34c51d880f1362 0xd2c18486f8901f 0x19442a08b25020e 0x34c51d870d0c9e)) (q (w 0x18cc66c8a2a8ca3 0x34c51d864f0c9a 0xc4c500880f11b2 0x9c0698a3b0606) (w 0x1ac414286ac8627 0x193e31c8bc48c9b 0x1c6038879f0fc9 0x34c51d85770625))) (q (q (w 0x1ab60d58dc68627 0x34c51d85770605 0x299c32d87408607 0x373451d479f9126) (w 0x3744328480f81a6 0xc4c2d3887f1362 0xe7404e8bc491b3 0x100c49081b90896)) (q (w 0x1cac013802107ce 0xdd44498a670606 0x21fc4d88651098a 0x226c5c688d91392) (w 0xc4c2d387070e3a 0x34c51d83030df6 0x86521880f1422 0x28ec18186fb0e89))))) (q (q (q (q (w 0xeec47f431381a6 0x1c744498a670626 0xc0c37d87070e56 0x265c50880d31476) (w 0x1fa2010ca430042 0x82181c3f707da 0x193c0698a3b0aee 0x860698a3b004e)) (q (w 0x186a013cc0f1901 0x8241a340d38412 0x131636f86168627 0x185a327c67d17be) (w 0x2b32155c2ab055e 0x1ac20cbc1970a22 0x1d0a157c4f309d2 0xa8c10e44e98cc2))) (q (q (w 0x93210ec249049a 0xb6c12544f380de 0x7841d683248ca3 0xeac0f28324901f) (w 0x13a61d984e890ff 0x128a46cc23b189d 0x8bc31348ff8a62 0x103c0e9827e9243)) (q (w 0x841b083630816 0x265e00f8ce292f7 0x26c60ed83ab0649 0x29aa4e4c7331941) (w 0x278e0f0830b03b6 0x280616a82cd0fc9 0x1762508c6650c19 0xfd43f245d9874e)))) (q (q (q (w 0x1dbc4e043eb87d6 0xd462143f58eda 0x20e0418616806b 0x1db60ea81d306bd) (w 0x287e0ed83b70649 0x1812515c2110c35 0x4645ed4a378dda 0x9fe010827e8233)) (q (w 0x1032053c021014d 0x845aa440d8042 0xf2601083c89477 0x2cca51fc0211695) (w 0x841e24a438042 0x5460108150878b 0x302a52bc02116f5 0x844844a6b8042))) (q (q (w 0xe5e01083969213 0x3192589c02118c1 0x841e54b338042 0x2d0e0108b628797) (w 0x4ca007c021001d 0x8400a41338042 0x660108018802b 0xf625a5c021192d)) (q (w 0x846a443d98042 0x2d560108d7296a7 0x33da457c021115d 0x8422e4b638042) (w 0x2afe0108abe88bb 0x38124edc02113b5 0x844024b7b8042 0x860108b90900b)))))) (q (q (q (q (q (w 0x24225c1c5f3147d 0x3c44b4b918ef2 0x2f0e09183649783 0x1fa25e2c2db0d65) (w 0x1e1c1df4bdb87de 0x3c00c888a877f 0x30be00c885a9817 0x310e293851d0665)) (q (w 0x2f0600c80151781 0x31860f886690c0d 0x319600780191091 0x1154227840b157d) (w 0x2ccc55f8c14889f 0x17f2227c44f078e 0xebc3a54abf8bde 0x31d63718326982b))) (q (q (w 0x30be0078015185d 0x323e1cf83ab0fd1 0x1d1264bc3b511d1 0x69c45e4c7598ea) (w 0x7540e8833a917b 0x32fe2f785fe9943 0x9fa301c6550c05 0x6e44884ce3829e)) (q (w 0x105c20a827e99cf 0x6400a801a99ef 0x7941934cfb801e 0x546324d498756) (w 0x302e00a8c0a98cb 0x22326a6c40b04fd 0x339c4d44aa99552 0xbf46e78c3099cf)))) (q (q (q (w 0x35ce1f381829ab7 0x223a6a6c40f1a99 0x2aa26c8c11d0246 0x1a143ae4aa988ce) (w 0x33dc560827e8d0b 0x28de3328a369583 0x366e698820704c1 0x11426e1c415072d)) (q (w 0x4744f7445196a6 0x2b8c3124dc78246 0x374608e801a9b9b 0xc545d2897b1685) (w 0x3756360877e9687 0x378619c83cb1731 0x2f7c3ad8db91325 0x2eb60f88bac9b73))) (q (q (w 0x1892542ca850139 0x171c4de4e058d1e 0x386e34886c89c13 0x2f22607c67d181d) (w 0x137433b4b97972e 0x18c11b4bc98c0e 0x38be3fe834a9c3f 0x33c2718c2810d5d)) (q (w 0xafe3998311057e 0x313a71bc6e30eb9 0x85430b4e3b9592 0x196c7194e3f8d02) (w 0x199c237860c9c67 0x9fc0108e049c83 0x12b427b84988043 0x11dc3064e058952))))) (q (q (q (q (w 0x36a46274e4383ee 0x39260ec8dac9c8b 0x1b321f5c78907d5 0x1c644d64e4b8a52) (w 0x2f8c6c64e4d8e2a 0x6b416f842a9c9f 0x395605580cc9ca7 0x36325edc3e917b5)) (q (w 0xb5c10c4e5787f2 0x1baa72cc3ed07ee 0x77c4f14e5b95fa 0x1414284841893c7) (w 0x1f7c72d4e5d8d26 0x7842fe886710ba 0x280272dc30b0bde 0x87610e824d0fa2))) (q (q (w 0x1e6e1af879b1b39 0x26123e8ca1f12dd 0x1b2a4b7c37706e2 0x17c3134e5f8d1a) (w 0x11bc22b88049cc3 0x181c302873716a6 0x25cc31e8a0a88af 0x30e661c8d84900b)) (q (w 0x309416586ed08ad 0x18e450544578cca 0x7dc4214d859426 0x29dc3274e6388ee) (w 0x2246194e6595fa 0xae46004c3382c6 0x37366e686269ccf 0x1b5c3698acf0699)))) (q (q (q (w 0x27564ea8d4c959f 0x366e1b7821f1b35 0x19ba165c2cb16a5 0x147c72f466f88de) (w 0x39a634683329cbf 0x3702177c2ef17b9 0xacc3624bdd8d1a 0x2afe3188abe8d8b)) (q (w 0x1b126e0c6910d85 0x2bb45d946c5857a 0xfcc59784291cd7 0x39be00482009cdb) (w 0x9fa738ca770eb5 0x39ce376873919fa 0x3632606cc0d1b59 0x9f273ac435168a))) (q (q (w 0x76c193427d8cfe 0x39de0ce8af08cff 0xca2735ce6b16f1 0x39e618583f31562) (w 0x304256dc63115b5 0x1c1c6974c118e22 0x10ee37d843a9cf7 0x304a08cc7190231)) (q (w 0x1bfc70c4c138e26 0x389e3818e269c33 0x1cd20e3c6fb038d 0x18cc62947358e0a) (w 0x138638784e09cfb 0x29ba129c62d04a5 0x1c5c21a4a6f8e1e 0x28ae38b8a2a886b))))))))) (q (q (q (q (q (q (q (q (w 0x15825e5c7031795 0x1c3c2f845618c5a 0x35263828d488be3 0x35c2301c7010c05) (w 0x1c0c60a4d718e06 0x38fe38b8e3e982b 0x38aa227c36f089d 0x1c4c6794e2b8e06)) (q (w 0x38ce3218e3299e7 0x3992145c6430515 0x1c5c5674e658e1e 0x9f6322827c959f) (w 0x193a119c6310465 0x32846f0464f8e1e 0x396e3188e5a9bc3 0x303215fc3fb057d))) (q (q (w 0x7843754c0d8c5a 0x85e31a82168dd7 0x27a73ac7131ce9 0x1c14154409f8316) (w 0x396e3828e5a8553 0x28aa15fc713057d 0x1b9c5c74e7f90de 0x19f46c689eb1176)) (q (w 0x147c34886ca93d7 0x39fe2ac8e7e971f 0x3a0657e8bb50dd5 0x2b02704c5c11c11) (w 0xcaa560ccf71882 0x39ac2144c4183be 0x304c2ae881e9cd7 0x22ec45a8b8d10da)))) (q (q (q (w 0x18545648c129d07 0x3a0c6c685590ab6 0xfcc2f7867d0c5a 0x8445de82929593) (w 0x3a0e2f78a2e977b 0x25444ba862f12ed 0x25cc31b8a0c92a3 0x25cc31f8a129d0b)) (q (w 0x264431789929d0f 0x2ae655c8a0c9d13 0x5400c800f08cd 0x266431989929d17) (w 0xc940f380029d1b 0x2292747c70510fe 0x166448148a595ca 0x29143a48a129d23))) (q (q (w 0x1d7c3428c229d27 0x195c371830d0846 0x29dc4d8832b064a 0x1f5c3ea8ae5114a) (w 0x1d245054657849a 0x165c50a48a59446 0x23da74ac5f91363 0x3a661d68e978b42)) (q (w 0x4fc32b4e9b95e2 0x283c4eb87111d36 0x78431d87691432 0x229438f82db0e0a) (w 0x26c42b98e951d26 0x1d244b946578ae6 0x1d244c748a592fe 0x229432b899b1d27))))) (q (q (q (q (w 0x1d4430246578ae6 0x22962f984730e3e 0x15cc4d846578cae 0x319232bc6571d2b) (w 0x1c8a74dc58f0b3a 0x2a3438f4e9d86e2 0x195c39f85731d3f 0x74c1b146579d2a)) (q (w 0x2ac0c14ea183aa 0x15d432b4ea38b8e 0xad615a827e8caf 0x195c2b98c831429) (w 0x3a962b989a88caf 0x156c0a046578cae 0x195e2cb86569d4f 0x341a754c5731429))) (q (q (w 0x167467d4eab86f6 0x3a3a756c5a10b1e 0x1fa2757c3f70846 0x195a1d0c3a10762) (w 0xc3419446578aea 0x3ace29984ac9d63 0x3e444b4eb588e6 0x2e3445d875e9d6f)) (q (w 0x3aee2ba8e949d73 0x3af61f881930975 0x1da475fc19d1d2d 0x3b0639f871f151a) (w 0xfcc7608e990975 0x1c7c54687691432 0x15cc32b8ebb0e7e 0x3aee2b9898e8caf)))) (q (q (q (w 0x195c4cd8ec18e92 0x1c1468a46578aea 0x3b0e1a08ade9a2b 0x131c00a801908c1) (w 0x3a5a23cc47b08f2 0x195c07885730b2e 0x195c2cb8eba8caf 0x163c2ce8bc08caf)) (q (w 0x10041058b5e9d77 0xb6c16f88c49d8b 0x231462a897c918b 0x135427d80149d8f) (w 0x33e63f58cf889ab 0x3722558cab10841 0x277e332847313be 0xb1207ac0f50e69))) (q (q (w 0xdd4226473586b2 0x7b419b4ec985fa 0x9c420e4ecb86ea 0xeb4476441d84da) (w 0x265c68a4ecd9342 0x2afc43387df0f32 0x1c1431881e11cb6 0x1b224cbc2110616)) (q (w 0x2d4c70d4e5b8a0a 0x12aa1e3c3c71666 0x147c2554ecf80b2 0x163c2ce87cc9da3) (w 0x38660788e189da7 0x7541e88375066d 0x3640824ed583a2 0x2e7e5cf8d929daf)))))) (q (q (q (q (q (w 0x39226c9c4c708c9 0x194c55f4e4990be 0x3b6e23687cc9db3 0xfcc4d48d9106cd) (w 0xa3c1824edd87ce 0x3b7e117835e860b 0x24c2732c2111cc9 0x67447b4d4b9a96)) (q (w 0xec4169842c9dc3 0x14ac2908c648763 0x14ac29083329dc7 0x182e379860a9dcb) (w 0x1a82608c67d1821 0x148472a4ee78a42 0x3ba623984a69cab 0x157e372855f0c29))) (q (q (w 0xf444ea876f1d91 0x3b26007846493ab 0x3bae0e881d71671 0xe82776c1171825) (w 0x16c25140ef81de 0x48c1b343a1895a 0x147c294800e9ddf 0x1e36079878c9de3)) (q (w 0x12b2779c45b13d1 0xb742794ef584b6 0x1424282818089e7 0x56410483e70c56) (w 0xc6418b834d0696 0x12920acc3090dea 0x102c1cd45098a42 0x3bbe1178eee8737)))) (q (q (q (w 0x3bde3b3876f1399 0x3be617087870fd9 0x3bee4c183f312d1 0x1d7a479c8f3175d) (w 0x2dd2399c73307f6 0x225438e4baf875e 0x3bf623a8b54912b 0x540078019108d)) (q (w 0x27fc2428dfa9dff 0x3c0e3468c689e03 0x3bf2782c371153d 0x343c423854112a6) (w 0x342c2a08b251bf6 0x3bf678089af13fe 0x2ebe0c983f9175d 0x170c2df85951dfd))) (q (q (w 0x211a77ec9ff1dfa 0x28e277fc1210252 0x3c065078d5d0aee 0x3c1e77e8577141d) (w 0x271c784c3710e49 0x2bfc65e4f0b8356 0x1c1431881e1151e 0x18d45624aff8c8a)) (q (w 0x1ec71e4cbd85b6 0x28f45c082d911ae 0x32f438f8a350ece 0x271c57f8a1d08ee) (w 0x1c941b9837112f2 0x191c32286490c86 0x28a4387847d1e16 0x9043b148d78916))))) (q (q (q (q (w 0xdc41f38979138e 0x8241b1836706e6 0x22d4436861d0c2a 0xc7468585a719ae) (w 0x1c3c46b8eff108e 0x11f4245848d1452 0x90678586470c8a 0x159c2d389e519ad)) (q (w 0x1c0c12086490c86 0x13e46c546478a82 0x163c007855311af 0x159c423859d08ea) (w 0x191c51e85411a26 0x34f2120c24117e6 0x38843e981270a0a 0x9043878a291a6e))) (q (q (w 0x3c044ca8f071472 0x27fc5208efd141e 0x342c24c4241935e 0xb425f857f0986) (w 0x128c25685a500b6 0x75c37986bd1b92 0x375c59c8e410c1a 0x199c2d2464788e6)) (q (w 0x372437985430c0a 0x1a6c3dc484788e6 0x279613684b50a52 0x1ee429a81c50169) (w 0x169425f857f0d36 0x8d41b38be513ca 0x36c13686691b2e 0x804008831d01b2)))) (q (q (q (w 0xdf43238039020a 0x2d642384730e4a 0x160c5928db10931 0x3742d284bf0afe) (w 0x16c231854501b2 0x199c25184ad00fa 0x1dcc42384730d7a 0x15fc2b446479dd6)) (q (w 0x13dc29480190932 0x4406c84a9095a 0x7d4392810504b6 0x365c302860d0de6) (w 0x211c23986471c86 0xcd405a41f58ee6 0x11cc3ba860d0e4a 0x2d60fa8773108e))) (q (q (w 0x1d620fac4731b2d 0x194c6b846478416 0x285c3b98a468eb3 0x1d743518d70908f) (w 0x1fbc3cc8a77115a 0x1c0c18583291cf2 0x1fba50ec7130e56 0x84431a827d0ffe)) (q (w 0x365c0ec8a33064e 0x181a13ec30b0c1a 0x91c30b81d90bda 0x22a3ffcbb510de) (w 0x18ec35744d389a6 0x5841a64a298caa 0x100410a8e4495ff 0x18c1184be58e26))))))) (q (q (q (q (q (q (w 0x37da031c6250c46 0xf0c5a94cbd8e26 0xf0e63b8a6b1626 0x29ae0ea81d70df1) (w 0x27444948a511371 0x69c0c988be94a3 0x2c4e42f8cd2917f 0xdbc2188aeb1665)) (q (w 0x31de28086c895d7 0x119266bc7071411 0x9146558d0b0e9a 0x32ae2e1851d090a) (w 0x23fa342c4050d09 0x3c69f846116c6 0x4aa6c5c0150032 0xdec5534df78b8a))) (q (q (w 0x4aa553c969136a 0x1b443a54e3d8012 0x1a0c3b047478e8e 0x484230474b8b5e) (w 0xeec70c4e458252 0x10a455e8dee9c33 0x308a55ec3f301d6 0x1f9273cc3b30746)) (q (w 0x2dc2663ccc71992 0x6f40664b7197b6 0x21b446c85fc97b7 0xf9445988b510be) (w 0x1c042f788690cfa 0xee433f48d98caa 0x3bf637b8d328cff 0xf8a0a9c15307c5)))) (q (q (q (w 0x39a0b3c167071a 0x39e2a4831d0242 0xe3623184650acd 0x136e1f9872b09b5) (w 0x204233ac5130ce9 0xeb41754d239a46 0x3c061d782ea9dff 0x13ba783c31b16a5)) (q (w 0x3640964f0b85b6 0x3c363ba8e9c825b 0x1832787c1a71535 0xca40ec86e30eb2) (w 0x2e7a3acc3af064a 0x2dac4b84b9f8616 0x74c0eb86269e23 0x3c564a1848b1e27))) (q (q (w 0x109a78bc5751319 0x2a443ae4427875e 0x3c6637d872b0e0e 0x16f278dcbd71641) (w 0x12146a7484b9096 0x353e009800d002e 0x3c762e485cb098d 0x236278fca9d059d)) (q (w 0xf446a54f218c62 0x7443fd4f239262 0x1fee303867703ae 0x352c19d810107c5) (w 0x222c674890a87c7 0x75400b83f307f2 0xf9c0e98013001a 0x74413787fa9217))))) (q (q (q (q (w 0xeec3ee47fb83ae 0x3c961fd8cf09a97 0x22242a08c3d14d5 0x4c00680170ae6) (w 0x15dc4f74f2784f6 0x3cae33e89369e53 0x215c424888d05b6 0x14144608c830c46)) (q (w 0x3c7426389170256 0x25942b585670e6e 0x16742a08d4f14d6 0x3400b85731112) (w 0x3ca479381d70026 0x353e009800d002e 0x358e30b8d630c29 0xc2c3f78e810fe9))) (q (q (w 0x3c763bb8a989d03 0x3c9e6a78df5128d 0x318e07980ed18c5 0x39d2796c5990209) (w 0x1a746e64e758806 0x74e13a81d703a6 0xf8a13ac5c31bf5 0x9ec0e881d504de)) (q (w 0x67405f41d19262 0xb6c2cc801b076a 0x251c0e883791092 0x5c79388571a9e) (w 0x1c0432a8013001a 0x1aba00dc32312c2 0x18b433e872b150a 0xf9c67840bf8caa)))) (q (q (q (w 0xdcc3b6821914ee 0xa8c16b80531142 0x2fc547809d1116 0x1c3c395802507a6) (w 0x254c49e82530cfa 0xebc0e9888d0c5a 0x3c9c42b8db3125a 0x2594009800d002e)) (q (w 0x5c4b0801b112e 0x252a00dc013001a 0x165c34e801b0ff6 0x27ba00dcd4f128e) (w 0x3400d81d18aea 0x131a00dc013002e 0x74e2ca858b048a 0x22242a08d4f128e))) (q (q (w 0x3400b80130036 0xb7c0d3842c8037 0x74e2a081d283ab 0x9be093841106cd) (w 0x2232151c1271581 0x18ae10483e38c56 0x1db6319867d1e31 0x245a3fdc01b0719)) (q (w 0x1fee3fd85c50326 0x130c3fd81ab0f99 0x1fee00d84b7097a 0x24f62b58de30255) (w 0x37924a5c07f0951 0x21224a9c30b075e 0x17441c64a859552 0x6c25e84c30bae)))))) (q (q (q (q (q (w 0x19ec33e83e29553 0xd6442482db0ec6 0x119c6bd8769127a 0x21dc48b83f90ff6) (w 0x11942b385a70ad6 0x188a1f1c01b08c6 0x2c2c3b1888d0cf6 0x6c231846705b6)) (q (w 0x24f46418848927b 0x159c2d383e310b6 0x245c1fc8aa90f9a 0x12dc25e84630986) (w 0x21dc3fd801b08ca 0x6c23284631962 0x363433d862a87c7 0x118c2338763125e))) (q (q (w 0x10ac4088a770036 0x169c1c6462b87e6 0x6c16d862b125f 0xf8c44588770ff6) (w 0x24be00d892e927b 0x18ac16f894b1139 0x222c49e8849125e 0x6c231846107c6)) (q (w 0x1f321f1c8770ff6 0x15dc2b3856b1bee 0x12dc25e84630986 0xf8c4f7801b08ca) (w 0x216c2cb87cc8c57 0x18ae1a0862a8ff7 0x208c31f86331509 0x165c48b885b07f2)))) (q (q (q (w 0x15ac3e685a7024e 0x18ac44585770ace 0x118c26183e313de 0x6c23284b7097a) (w 0x1bec3fd43e390ee 0x1a62315c71d0aee 0x1fee3138623057a 0x119c00d8463097a)) (q (w 0x169c73d492f8d3a 0x224442d856714ee 0x27bc315c62b0b2e 0x2024232846318fe) (w 0x12dc26184bd07c6 0x18d4387867d0036 0x24f6497888d1092 0x12f423284630c55))) (q (q (w 0x19f400d84b70986 0x27bc319862a9297 0x118c49e8375153e 0x12f41f1880908ca) (w 0x19f400d84b70986 0x38b4497888d0e1e 0x6c26184b7097a 0x18ac68889bc8c57)) (q (w 0x12dc25e83e31012 0x358a315c01b0986 0x18cc4a5493d9042 0x38b4497888d0e1e) (w 0x6c25b84bd0986 0x2a1631a8e649297 0x26f41f185dd1011 0x12dc26184bd1296))))) (q (q (q (q (w 0x22ec3274aa98036 0x193e4008b8d10de 0xade18582b70699 0xadc1c685a70c9d) (w 0x2aa442486350422 0x1c3c23284631116 0x18ac44b892f111a 0x32c42e842b78036)) (q (w 0x2a7c2328463071a 0x12f41f1880906e2 0xadc00d84c3096e 0x12dc25e894b137a) (w 0xade43b801b0986 0x33fc1f1c5730f99 0x130c25b84bd056e 0x1fc29c462b8036))) (q (q (w 0x18aa497c4a30952 0x119423085531e5a 0x24ba315c01b0646 0x1a7455a84a30bca) (w 0x12dc25e846308c2 0x74431588970036 0x12f426182b719fe 0x33fa0e8c01b096e)) (q (w 0x12f425b82b70aea 0x22324a5c01b0986 0x228457e82931a4a 0xd0443b872b0fe2) (w 0x213c0e8884908c6 0x118425b873f147e 0x213e34e84670036 0xc5437c804d0e79)))) (q (q (q (w 0x28fc427888b06da 0x119c34e894b137a 0x12f4261846508c2 0x18ac44b801b096e) (w 0xf8a026c73f03a2 0x33fc026885b0b2e 0x12dc25e84c3056e 0x170c687404d8036)) (q (w 0xade2df8d0e83a3 0x28fa1f1c1931831 0x18ae25181cf839e 0x1364100802f094d) (w 0x129e51f86050532 0x136615786831cf5 0x33ba341c0ed000d 0x132427c5ef0556))) (q (q (w 0x64446cd3f001e 0x18324a5c52716f6 0x289c23984ad1852 0x1f643a386530caa) (w 0x1f3c409881514ce 0x1dcc52482db0c6a 0x1d1a3ecc71f1306 0x28ca554c81314ce)) (q (w 0xed40ce84870fb2 0x16544838c430666 0x1f3a3ecc5990b16 0x6743a38ac1952a) (w 0x2efc2104c29876a 0x2a6a5dfcae514ce 0x299c63a41ad835a 0x15cc50c4a9b95ca)))))))) (q (q (q (q (q (q (q (w 0x29345db899e98eb 0x28247098b6a99df 0x267c19a89830ae6 0xa3414c81c89a9f) (w 0x353c39241c984da 0x241a6a7ca4d19de 0x378e32a85991852 0x11cc2f287d90945)) (q (w 0x1dcc5248de3144e 0x260c3a4871f149e 0x353c50c8c7f13a2 0x31fe526899f19de) (w 0x128c3a684730409 0x293c2c58c430fb2 0x27423ecc3230b2e 0x26e23ecc7d91bea))) (q (q (w 0x11cc13e8cef9e12 0x1b6436f872d144e 0x194c32d86550cba 0x32b43a387451492) (w 0x1e64456871f0eea 0x27d407883bb064a 0x238213ec7031306 0x19541028b4f1696)) (q (w 0x260c0ec85f70c76 0x2ed40e584a88bef 0xcac43b87f50912 0xe407c82110c6a) (w 0x17cc6e48a3301d2 0x289c2398a3f0de6 0x111c4dc830b0bee 0x260c0ec83710892)))) (q (q (q (w 0x292419987030e7e 0xc8c3ec8a190eea 0x16442cf871f0e4a 0x72e0ec827d120e) (w 0x27440e58a970e3d 0x9f63e78b9c8397 0x1e84102801d09a5 0x29241c48787016a)) (q (w 0x10a439f86530592 0x3c3c21683b10f9e 0x290438f827d182a 0x2b9440989830646) (w 0x58c0af8799115a 0x76419287f70f2e 0x1f6450c81ab075a 0x2ada13ec90701e2))) (q (q (w 0x21cc10242c98422 0x15cc50484850a5e 0x3c3c52488e10a6a 0xebc54d88130f9e) (w 0x167c52783330e06 0x6ac13e85a10b22 0x260c19181d90396 0x72e52687d91432)) (q (w 0x8166e4847318f9 0x2dda13ec5c91345 0x109a1d8c703075e 0xc2c1d8442785b6) (w 0x28221d8c9b915f2 0x17744e844d38ae6 0x1e8652681cb0bef 0x1f6650c8eb5040d))))) (q (q (q (q (w 0x1f6414b85e5019d 0x204c0ea88e1036e 0x95c4dc8b5715ca 0xc8c0ec837304b6) (w 0xebc38187731492 0x1c7c50c8769149e 0xc9c371809c84af 0x219c43187991152)) (q (w 0xa5e38186551b5a 0x1e6432a88ad1829 0x26e40fb8b57144e 0xebc392837304ae) (w 0x1da45248a4f0e06 0x1c7c0ec8a190ee6 0xe458f84d284af 0x72c3d08257007a))) (q (q (w 0x9f23ecca4d18fe 0x21dc1998a97823e 0x1504646859d068a 0x1dfc3ec85731412) (w 0x95c2eb841f0d3a 0x31fc0e5871f0f42 0x49443b47d9949a 0x15045568ab7823e)) (q (w 0xf401c85529697 0x1724199403d8a82 0x2adc5a589e5164a 0x150401e8345040e) (w 0x1f6452485731412 0x72c3d082570646 0x134a3ecca4d18fe 0x172c1994b4b956e)))) (q (q (q (w 0x15045928d330afe 0xccc23c8b3696ef 0x2c9412d85cb0b92 0x2d2c2b98a090e4a) (w 0x1f640fb87a104ae 0x95e5268c7f0396 0xec23d0c77f0e3d 0x17744e881931906)) (q (w 0x29340ec85a1149e 0x29423ecc9290396 0x204c64189290312 0x107c1d6832515ca) (w 0x241c2fb80f103b2 0x31fc0e582570fb2 0x91419941cb949a 0x95e2a085950b16))) (q (q (w 0x95e12b85771431 0x13fc23c45f78396 0x1504681856b0afe 0x188c28285668fb3) (w 0x1404282856c966f 0x2e760908ca69697 0x3a63fce611a49 0x2fb2653c59f0b22)) (q (w 0x162c0074bed8922 0x2daa6a7c5951a07 0x17bc5814df78aaa 0x39962bf83329cc3) (w 0x5c606c80df02e1 0x3ad607883bb0649 0x2822331c5450cc5 0x72c2fb8f278aea)))))) (q (q (q (q (q (w 0xed40d0842c8397 0x39860f08e608bef 0x1d62796c5bf1345 0x226c449879914ce) (w 0x3cbe24588fe8eb3 0x1c7a798c7251a69 0xb452684ad0d7a 0x159c5698ed70aee)) (q (w 0x15fc2c885691a1e 0x39044b2852f0666 0x2ce4379860d0aa6 0x12b2799c4730396) (w 0x3ccc2694f358d7a 0xdfc1c9837c9e67 0x8e41918f310682 0x11f436c8a8e86ff))) (q (q (w 0x1b1c251867b0e8a 0x194c47082c70a6a 0x2afc787842d08d2 0x218c40988ad15b6) (w 0x1fd4572879915fa 0xebc0f087050fde 0x39146ee4f378c62 0x34cc2c884750666)) (q (w 0x3ad407489070aa6 0x3ce62a08965064a 0x238435c88731739 0x3c3c24587d3155a) (w 0x2b9479b88131466 0x27441d781ab1e72 0x17e4786871f149e 0x28242a08577149a)))) (q (q (q (w 0x3ccc51381e10ae6 0x30fa1bfc37f1372 0x299c5198d691992 0x204c31481e514c6) (w 0x141412a83b11022 0x159c255892914a2 0xccc5b1851f068a 0x34cc48384750b22)) (q (w 0x3b407880f30aa6 0x27d4520896501d2 0x293c1d787050a82 0xc2c1bd89d10bf2) (w 0x1d321d8cc831372 0x159c55b85c91de2 0x82457f4a518ad6 0x7403e8263198e))) (q (q (w 0x1be43948b1495ff 0x2ddc07c80dd120e 0x1c5c57f8ab710ee 0x29442458a330bea) (w 0x24a42168c8d058e 0xfbc5318813115a 0x1fbc572879907e2 0x6ac1d8832916f2)) (q (w 0x26e44e883af0616 0x17e4641837b149e 0xdfc4c18577149a 0x3cc44fa8a410e0a) (w 0x15047998a270396 0x34d21bfc5731412 0x37dc4c143b186f2 0x28241bf899f0762))))) (q (q (q (q (w 0xdfe7988f330ae6 0xc2c0ce80f116f1 0x27d638181e28763 0x19b47254a51876a) (w 0x12d425f85a48cdb 0x2bfe03f88c6956f 0x15ac02f82550101 0x1c9431486f3131a)) (q (w 0x19ec57b8d950cae 0x47c4874b77933e 0x26342a28aad1032 0x320c32b8897130a) (w 0x18b44b3899300ee 0x267c5bb86b10c76 0x29dc44085771336 0x2dc34e8811102e))) (q (q (w 0xfcc72982df0a2e 0x320c7558985130e 0x5144c8863b12ce 0x2dde4cf874d0956) (w 0x2d8c5cec5731319 0x331e498858f0b3a 0x34d624586571319 0x11cc256807d198d)) (q (w 0x18d431689671322 0x2dde5bb8d351326 0x1a7427b859d0a71 0x13e45928b9c998f) (w 0x179c2ce80d9125e 0x12a403e8077112e 0x18b44b3899108e6 0x175c34e89930c6a)))) (q (q (q (w 0x35a627c8538925f 0x195c4c6859d1a6e 0x175c34e8cc7125e 0x11cc6d0492f816e) (w 0x266c78b8bd51d1a 0x24be34e892f16ee 0x2d8e5b18485001d 0x16742b38b778b1e)) (q (w 0x331e4988bd58a82 0x11cc4978aff0959 0x18d431689671322 0x2bfe24384f71326) (w 0x5144978521118d 0x2bfc4c9862d1322 0x331c4c686571d76 0x1a7469b8e8c925f))) (q (q (w 0x26446eb899295ff 0xbca663c63b0c6a 0x14e433b826d046e 0x2434e85d7125e) (w 0xbcc5aa898e85e7 0x264c31689911c86 0x159c0958d37068a 0x1c941b98931164a)) (q (w 0x12b426b80090016 0xbce2a0847500fa 0xbcc254857f16c5 0x11d403e84ad09ae) (w 0x135c5e042f39262 0x2642497c57f09f2 0x264c26f862d1bb2 0x12b42458b6304b6))))))) (q (q (q (q (w 0x24c42bf892f0946 0xfcc3b14b558e4a 0xb7c0d3899f0cf6 0x1fc12a88c70c52) (w 0xdcc4c2837b130e 0x12aa6fbc48b0e4a 0x122c6fbcdf7125e 0x11cc4c8862d1326)) (q (w 0x26425aac5a716aa 0x3644c98e130c5a 0x37fc592838d1a6e 0xa646cb4e439262) (w 0x26444c9820108e6 0x259c31d8635198e 0x1fc25aace4316aa 0xfcc2774cc794ce))) (q (q (w 0x392e2c58bc09c87 0x30d605f8c3509c1 0xf9c3a18a7914dd 0xb1c22a8453073a) (w 0x1cac3808655186a 0x2f5c6c48dea88a7 0x18d466f8ba6986b 0x2e9e33e870f0422)) (q (w 0x337e3878da90ba5 0x3aa6c4caa90bed 0x29e43f84da987f2 0x2f02755c72b14be) (w 0x94c40f4f318b2a 0x12bc1ac89849e67 0x10ac33d88110c52 0x41c1fc85b1126e)))) (q (q (q (w 0x3ce606a899c9e6f 0x1f9c648873117bd 0xd9a3f3c8271042 0x1854104847d15e6) (w 0x24f43f248218c2e 0x1c4c15d8cde927b 0x174c4388b8d0422 0x1abc106828a8577)) (q (w 0x29dc4408c4f19e2 0x205c2da85bb15fa 0xfe421587631022 0xa2e16d870f0326) (w 0x2e72579c5971339 0x2e744c74c91824e 0x33c65b1856a99bf 0x15042ce8b250b92))) (q (w 0x263c6488cdf1e77 0xdf44ce893115e6 0x32460938f3a95e7 0x26344c78f371c41) (w 0x267432b87491a6a 0x66fc193133e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,13245334269153927553118),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1335409),(16,72846304045459243500118178),(18,314474553079777614694311190581),(19,63477898215840277688793395428265082942),(21,7674638256168252850309),(25,7674566192526900969608),(26,98967322140813),(27,94001324810660692282327078),(30,14429757573),(34,1693419988264484965),(38,80273342496881),(46,101167217836179),(49,8781690634856698331304),(52,10920940922624901677063),(56,2150079032935904588249800676261892),(65,32702415028987521927355516847590045967915260461060),(70,370271745889421828350556932640439307141124),(74,72845344589573134576918664),(77,389300641935207681905832873525591345864708),(78,14020088513050473963580),(79,389300641935232441916208542080267184160785),(81,846777897163571333),(83,4422080338314117699579800034803847),(90,77682782190781888294854812),(93,72845418376549429549342860),(94,8412562077158187901096),(95,38388006967746293205008432),(98,52896666541324006669254792),(100,11437535333329435811862),(105,108205022599515166275854406),(106,16980582593),(114,100067639189659),(115,968374535534575763),(117,38388006981236198748946464),(119,262463238002875734110222065670),(122,11363649242107862032389),(140,1396163717401862163),(141,1491011),(150,963857191810539654),(153,869296994543485073),(162,15369633990),(168,68009604521225754697244822),(169,623979815212817127169307402387),(172,28319170256117296072983805770198671697196708454422),(174,255035295425001063863829135382),(176,1787965339640979460),(179,1135012671898615963),(181,14429888645),(182,1035950524204638342),(184,6936696433976968110220),(203,3568263527607189246879915393821370851401130001),(209,12986944728737794727953),(214,11806353092076122742801),(217,14093884496544902029359),(218,11400619292548458135574),(224,114362967720069),(227,13872514559911377379369),(228,1153054011194450085),(229,1351806),(230,14429618309),(231,9298240002969432629444),(232,1013428127752904839),(233,15101255843),(234,1441214007528095761),(238,13023973324872827199510),(241,38388006981236198614687776),(244,10773132750418941878276),(245,10773348923201055662084),(250,15839584485),(256,810742502202318980),(257,1026915284316102788),(258,1031423281989845124),(259,1026919682631049348),(267,7727890247903576009709022910128169),(268,262460819745340580137078677510),(269,252559716987521837668862312452),(270,402913099930024543022337191212044221743110),(280,819750800968704134),(281,292187098531873319065309487142),(282,1035923583082487942),(283,1035927981531652230),(286,15385147566807795408932),(287,1711436585663037531),(288,7181353014),(290,123709488251087),(297,108505778346419773397311553),(299,14429438073),(309,1806001728584532012),(311,7932969247040450379935),(313,262460819671553603842240454660),(314,123709488226502),(316,37783101291044110716018729),(318,120410952949910),(319,102266259734690),(323,107598678058756990325727277),(325,21103786617748996635683662992473661471),(329,108203546837467422882455593),(331,37783101291044111051563044),(337,4503227301542266204636248473313425),(339,86441664311034065799340054),(340,89767428043307229095829545),(341,108203214755541699262930991),(343,13577312602189103489072),(346,860289795288826018),(347,1013430327111729287),(349,38387453520386983515840553),(351,38387674912839417496821815),(356,93696104915636158239940630),(357,633901773564567400001813487778),(359,1711437685778194461),(369,277330607695589446404865884176),(373,4685909879624235917343),(375,72845455265533977341075592),(377,616559125968512711215475925044),(385,14905541226988472623148),(386,8855301950424768430248),(393,1396207697866973206),(400,837769598330101906),(402,1387141674136010772),(407,14130714927699797540944),(408,126035128889807458126962729),(409,119860593524862),(418,118211594543263),(419,1396149973036613654),(420,11437512783995016241190),(423,9187442420738211446838),(424,2576175538829575279709225532833823),(429,616566079173800146065191190732),(447,16174268513),(449,1035946123473518759),(454,8191322731717166416004),(457,16712081601),(458,138555311210687),(459,105015844151461),(460,124258908332187),(461,9224241334949502181530),(464,13960249479),(472,35061247124809994245414941),(479,262462633392378466706752110620),(480,307041168527758110209454997532),(481,5192893613642961807120188782674079),(482,869298643609600157),(483,5192923329041194462796328870584482),(484,851279847053607069),(485,1139514621721690274),(489,38388006967746293205008422),(492,6789217068525882196125),(495,1135012671898681519),(496,1135012671898681500),(497,4686035992508765700127),(498,314474553079800153585719427120),(501,2150098845719631791801134055735300),(506,1157564208629153856),(511,1134993975838253151),(516,7748667831708851914846762539794462),(518,869299742987010207),(521,4612208498110932295712),(524,549703412597448901392638066830),(525,118211594215559),(526,105015575683230),(528,11363649245956354228265),(531,96718677764131257546350633),(535,2576123542324171682469133957726216),(538,11437445230550093045801),(541,1711437685778751596),(542,141302748160215),(551,77380587377132908953485472),(552,633898145016045481903791554720),(553,5192774759006483017719016221106277),(555,77380587593330981445533858),(557,13208440776058102145091),(558,1040455773166420136),(559,224307217989731),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,124804368744580),(565,32039854985043497856811012),(572,125908712800453),(577,1468220762757849094),(588,1035945575865442438),(595,5111761500558419922445986312814757),(599,15237582613718174720022),(601,15053020595190753755202),(603,923326993851793540),(605,26296534932603932728795168),(606,932334193106534532),(608,14020097521899197530172),(609,986377388634980484),(610,108203399286036679835312166),(611,119860593524899),(613,1715907196182986784),(617,14362329185),(618,1076480171736342663),(620,7748791630851859145610763730280496),(621,314474553079768606944965091376),(624,38388006967746293205024816),(625,138554573168781),(628,114852565098911131977130029),(631,314474553079777614144354091056),(633,10920981455571303825425),(638,107599010140684363347304516),(644,932353987671367816),(653,13959757895),(662,1121500773102297223),(663,132506520838351),(671,1787978535861379090),(687,886400735498763035596999549011),(688,107599010140683813456879657),(696,262463237744594295481530769412),(726,117658348167263),(743,123160269340830),(745,13208364209366676987945),(748,11363757363134139375652),(750,16711688361),(752,1724914395572043808),(755,15369142419),(760,14093884496543895789647),(762,15436906723),(763,11806479192864883712017),(764,16980582641),(769,107599010140684363212816420),(773,1062975420302393508),(783,1121523314164293758),(789,9298240002969432539332),(800,100615985537171),(803,2150098843603716459575852614696964),(805,14093884494345342033979),(806,13577312605488242360365),(807,93998668456996079970009126),(808,89464680084053315413131272),(811,139103724535895),(817,13154820243),(822,1153054009516753069),(823,139103590695117),(824,6789194547778630516869),(825,71637304344289428509073540),(826,111225344864159682825822285),(827,1135039063399170220),(828,1135037413527748780),(831,93091900318791571029205033),(833,14499438108649581494276),(834,115457101795695841719476255),(837,14462751817976295047214),(842,131957436235982),(843,131957436235950),(844,131957436039342),(845,131407076245678),(848,127007553347720),(854,11806479210458210877493),(866,1153054011597119655),(874,13872496543863466238055),(885,7261835529744121302002566739337220),(888,138003139313814),(919,1711436585662644283),(921,14093884494344268242999),(922,589316889502392268510893105294),(926,138555311210682),(931,208915598770236),(932,16980582625),(933,14093884491595690663998),(934,13960265861),(940,933476007856036355417794060308),(944,1720444884026638398),(945,38387453479834795660148768),(950,4686036011203685048382),(952,11806425149670295044137),(961,19948751844240868136501252),(962,1396185707164516383),(963,1751958533056086060),(964,1787965337157812228),(965,9445872508950126370961),(966,14942159966418610831366),(967,1842008532686258180),(968,7748447747163028619411),(969,15385147571202888736788),(970,1121523314164293729),(971,3514653),(972,3547445),(973,5192866369290580309388714533339304),(974,114859316868455836869427220),(975,13909408048608418078797),(976,1135044011402985664),(977,3318029),(978,314474552489441279634869321759),(979,9445872513900143411373),(980,3318031),(981,127008023117960),(982,3481873),(985,3449113),(986,3514649),(987,3547417),(988,1085498366040055973),(989,3318043),(990,8191322758107861598354),(991,13171484234767120597040),(992,3547421),(993,38387564200851427920691238),(994,3514655),(995,3547423),(997,3252517),(998,1008926177124515936),(999,11806425149670160670752),(1000,419247152002633912475140212972383449022470),(1001,1121527164602867895),(1004,69823915659912826466779268),(1005,123709488029855),(1006,4612194980714644938793),(1007,3547433),(1008,1769972931565568044),(1009,277330608654923736974124138512),(1010,1783483730447679532),(1011,63477269461141053071449788697713147970),(1012,1819512527466643500),(1013,1842030525603495980),(1016,1711436586065731685),(1017,77682671352606235182931997),(1020,115154169283443240294711316),(1021,1080990919330218182),(1023,70620024491752322905369726298567811110),(1026,8412724196295184293984),(1027,208915598835819),(1028,981897982156210240),(1031,93091014645392451370721300),(1036,14093884489946423025695),(1037,3547457),(1038,3252549),(1039,13208440776058035019846),(1040,59487313999912299240833095701996822626),(1041,4686036011203080994878),(1042,1126026365982359730),(1044,3252569),(1045,3318087),(1046,2150158270771006118243477641109550),(1047,122408425186410819356295234),(1048,126035018231867610875183154),(1049,117660629868608),(1050,127243944051482240049889330),(1051,15532901661179784798246),(1052,127008492937426),(1054,3318105),(1055,11474446838078146199614),(1056,2810177),(1057,127008962543780),(1059,9482761497890326970464),(1060,756685010740740136),(1061,2150173131189928875084353894891550),(1063,7261894955399589720474234959290400),(1066,3514721),(1067,864771401797632064),(1069,1134987379439861884),(1071,3416421),(1072,3449189),(1073,3481957),(1074,2924825),(1076,14093884498193834369118),(1078,3449191),(1079,3481959),(1081,114362498031749),(1082,2941237),(1083,80273342496894),(1084,122609439654024),(1087,11363649248705133256724),(1088,3481969),(1089,1080944183911415920),(1091,124826092412252981700476978),(1092,963850593599782998),(1093,819735405523927094),(1094,8855419053362740609158),(1095,1008886589873487968),(1098,1715937986401435752),(1099,810728206269186100),(1102,657604719426961424),(1103,38388006967746293204910118),(1105,72845455256526777146785932),(1106,139104932913381),(1109,1927609364018274324),(1111,76473450290564718738555040),(1112,1004416529646256264),(1116,15237582629114894729278),(1118,702640711069343772),(1119,86871082803233),(1120,139104932602039),(1121,299617157098853693286259228704),(1122,756683909819277361),(1125,1711437685778686053),(1126,107598382910851808959569961),(1131,8228180210862131421317),(1132,2576175540341064600133237581004841),(1138,10551960984264655495182),(1145,2109620683221846651329439890481184),(1151,132506252263620),(1156,77380144655275140729553056),(1157,968363538605678655),(1163,711649014467035166),(1168,1040455772025577607),(1173,4464580473187998277652),(1175,122609573724212),(1177,37783433390982034291671069),(1179,4685968444011913281567),(1180,38387453479834794720493599),(1181,2150190453584401461496005454520324),(1182,3991994022093203360272890240274414771796033580),(1183,1134992872366907445),(1184,314473344264642967556929617951),(1186,940942028867007175288410374204),(1188,14093884498193632993367),(1189,1080987620258488526),(1190,38388006990259340922232861),(1191,1441221704109490207),(1192,1035953269896061033),(1193,309520675531379683284700364822),(1194,2576175541247943486333639845535838),(1195,1116968032187777040),(1197,1945624866401976380),(1199,9150242661430939549736),(1201,118210788761747),(1207,1121502422502916148),(1213,7121271975400583823510),(1221,15369633928),(1227,3984960646211910934569),(1233,122060489285782),(1234,132506520920200),(1240,139104864895072),(1246,1117012568181407864),(1252,14093884494344268242975),(1258,76473450290564168848580770),(1260,120410953367750),(1261,1040457422433861800),(1262,15975560476251551883314),(1263,139104396026004),(1264,7932901679850289528979),(1265,421971238626495623837783361260723659489286),(1266,1085493967792218277),(1267,38388006967745192753815583),(1269,2576158207669025284389225705693222),(1271,1116972980930379896),(1272,8449626707038980866180),(1273,828761848245551251),(1274,38388006751549868504162336),(1275,74960485212607560323203220),(1280,14610330271413866733609),(1288,1139543212245418148),(1294,2576175538828136249009048058765332),(1295,11363433064927097757716),(1300,111225787599531549271654441),(1301,108202919607636518030991401),(1307,1139548710609133764),(1309,9298240002969432588421),(1311,9298240002969432588484),(1313,869298644079460514),(1320,38388006751547119590703133),(1321,11806208974138932191261),(1322,8265145765950376886422),(1323,77380550699847784177729740),(1324,828761848849604741),(1325,855785096552554646),(1326,14093884498194169839678),(1327,14093884498192558907423),(1328,3023205),(1329,3383607),(1330,14093884498192760234015),(1331,3416445),(1332,1715924790650994720),(1333,16778936483),(1334,131401304367238),(1335,14093884498193834369086),(1336,945879886451055134943434170390),(1337,132506520928461),(1338,11437512784544503603222),(1339,3383679),(1340,3137917),(1341,38388006981248293578178591),(1342,6936791021115222950025),(1343,123709488226454),(1344,14094073989),(1345,14094344325),(1346,124826276857168573564903465),(1347,309521886338996907253506572368),(1348,11363716799950764785693),(1349,1387154319325175837),(1350,1157562001754161216),(1351,108203214782563847118823494),(1352,1724945185656176744),(1353,9150310206077084893214),(1354,3121473),(1355,120410952949907),(1356,140754200043689),(1357,15385147571202888736804),(1358,3121461),(1359,136904298733752),(1360,8707894651362471149736),(1361,1157494381789249600),(1362,2548021),(1363,9445602260530984566824),(1364,176480005750844),(1365,2629941),(1366,127008023134358),(1367,122060220391559),(1368,250083535267882063511752671273),(1369,14093884496543291547703),(1370,140754199945385),(1371,138553499181212),(1372,8486529217774857560160),(1373,9150454357554480742416),(1374,38388006751549868503990294),(1375,107598678076772488547999780),(1376,14056927926662725967904),(1377,11363739315200122454036),(1378,2393604140929220610521119093997616),(1379,7674638256169058181253),(1380,2576158207668988381890030942478389),(1381,38385793097219529056239648),(1382,262470492037476332793191841836),(1383,35365138975855109248172054),(1384,103366442524819),(1385,896315842521899142),(1386,77380144655278989490192553),(1387,968383332164452484),(1388,299617157098853693286393544736),(1389,13134545706772720951337),(1390,16643973207),(1391,1121501872546807976),(1392,13758939272),(1393,131957435981998),(1394,3416373),(1395,118211594076295),(1396,9334881264245931221125),(1397,626455997522892336470261244054),(1398,3137857),(1399,1724914395571945504),(1400,279804976653788186213557207060),(1401,58035265447549775494742068),(1402,3449209),(1403,8855473082259450224692),(1404,100059920719903),(1405,101167217844357),(1406,3383655),(1407,67103315899278075267719220),(1408,1945608371646890016),(1409,257522057164172478927826354196),(1410,8892402623948336406704),(1411,9445818464105330647209),(1412,124825944802264998271008838),(1413,314474553079777614144353992736),(1414,36572293687334791498874900),(1415,101166009729078),(1416,8892199939422498898056),(1417,126034796825896133352792132),(1418,563017027187785757),(1419,38388007003783337568174140),(1420,1391681012522451004),(1421,37783433390961692521037844),(1422,96721961162979187773333536),(1423,14430011540),(1424,1711437685778710588),(1425,124259512500402),(1426,14899929238),(1427,138555311251631),(1428,38388006967726499579748405),(1429,4686035980413466746918),(1430,7261870196599025378302320429162534),(1431,38385793119740276106379296),(1432,131957436063921),(1433,1139516821281816738),(1434,257511175503540295367743766536),(1435,8523413693781193121990),(1436,15369781412),(1437,1391682112235405372),(1438,1017933926403367090),(1439,15168397490),(1440,299617157098853683939135225864),(1441,6789226077373598974100),(1442,3137847),(1443,309520072839564499020589531172),(1444,314474553190503136026113646672),(1445,131406069620886),(1446,1878069772278464572),(1447,34156139369260885760835601),(1448,15385107008019447037972),(1449,1085473625552068770),(1450,75263565181682869510938676),(1451,11363716799950899028004),(1452,15385147574505182167100),(1453,1121496924677243028),(1454,11806488200064608370720),(1455,11437512784544503603238),(1456,11437553318590417379366),(1457,981902929958592674),(1458,114362363814021),(1459,14094442945647475408958),(1460,89464348029142593159110694),(1461,1026920227353051177),(1462,14020088513050674995245),(1463,1139534965237235890),(1464,67128407373934418065678652638176313366),(1465,11363937525265001259058),(1466,309521886338974364513270726688),(1467,1139528916916560034),(1468,287221736446443471758726266900),(1469,123709689569415),(1470,833265998501306502),(1471,140754200043701),(1472,37783433354935644281241632),(1473,9298240004069145542852),(1474,127008492970199),(1475,137454121574547),(1476,14020088513050675093573),(1477,846777897297813668),(1478,3547447),(1479,1153054009650970799),(1480,72846082535909922618753184),(1481,38385793119740276307787798),(1482,106389051217802972182487055),(1483,7708197100478817968404084491591748),(1484,623979815286658158755778363540),(1485,7932969247590541836447),(1486,117659824562228),(1487,35062058781549237465686036),(1488,122060220211335),(1489,1121499673590669445),(1490,828761849185280148),(1491,886458764565334368698143006761),(1492,1121499673590669476),(1493,1121500773102297238),(1494,1139536614974136489),(1495,314474553411877577905983103007),(1496,105563586043937),(1497,1720444882952634419),(1498,3481897),(1499,16711590057),(1500,125909249327237),(1501,38388006751549868504039456),(1502,314470925933374879933646839830),(1503,126035128903316604990169129),(1504,981897982156111924),(1505,7010591510957521100935),(1506,111225344855152482161532969),(1507,8191075032088595030158),(1508,76171182104325591294902436),(1509,14020088513050473570349),(1510,19647332212727234408218646),(1511,125356473065513),(1512,1441220604597764125),(1513,14093884498192089227295),(1514,139103120842914),(1515,810733703222796349),(1516,1153054011731583152),(1517,68009752068149049088393352),(1518,132506655146191),(1519,14093884496544566927454),(1520,2150128559605231334346751075393563),(1521,3137895),(1522,314473646274736963223181254703),(1523,127008962560166),(1524,117658348609669),(1525,3121509),(1526,1040455223410835663),(1527,123709756727494),(1528,127008694296791),(1529,118210789040275),(1530,14430027926),(1531,9150553435095270719608),(1532,14020097521898996146236),(1533,1396180759832092691),(1534,136905372737720),(1535,314470321470415540720478142508),(1536,1071983720276615343),(1537,2393604140929220610521119093817382),(1538,172884213875445638383925584918761343156265),(1539,107601666485343975495213154),(1540,14093884498192089145375),(1541,981897982156128310),(1542,287236245327382478658266857508),(1543,886403456061535570322036416582),(1544,14093884491596093415511),(1545,11437553318590417379350),(1546,1711436585125814325),(1547,1117018059497611305),(1548,38388006850631808615448607),(1549,38387195256937462955900969),(1550,8523251547150365376687),(1551,869298094457921700),(1552,6936804533563976507539),(1553,2576128491667288936085707345477676),(1554,9445872513900143747260),(1555,127008760733831),(1556,4612194984563271082013),(1557,314474553190503138225203839024),(1558,1031448570488758405),(1559,1135026966690889852),(1560,1153054011731746992),(1561,386578382675321619935310031556661039235089),(1562,445705566935737877955128860727),(1563,342311508388257798),(1564,1080989266169765993),(1565,8523224525002509566087),(1566,16913490106),(1567,421967749342159459622661963987299036446724),(1568,93091567993669817861308421),(1569,123709689569406),(1570,14093884496542821785631),(1571,8781650092015765151889),(1572,9298023808193663434908),(1573,8449437547608159715461),(1574,828762948898250902),(1575,108203214782563847118823462),(1576,127007552766087),(1577,111225861386506744800010288),(1578,1080943079768596521),(1579,2576128490155799620174094440783916),(1580,117659019255848),(1581,6198813155830516449320),(1582,132506252263560),(1583,6494006103054195196039),(1584,1085493419445690537),(1585,262463237744585288282276012038),(1586,981897982156013608),(1587,13288669317),(1588,130857387729094),(1589,8855301925678172479529),(1590,14093884498194169970750),(1591,1085494518889906311),(1592,9297978754048064987190),(1593,9298194926832661831741),(1594,15033417815),(1595,77380144848943670346965168),(1596,1130533264211607716),(1597,14093884498192089202719),(1598,8449559153044570308740),(1599,8523413684433464918167),(1600,14093884496544566927422),(1601,16711606441),(1602,132506252247176),(1603,14020097521899197177909),(1604,108205022599511867673821254),(1605,936862535100989575),(1606,118211594150023),(1607,14905446628856040955950),(1608,1139528915506970783),(1609,58337607596435821894566047),(1610,139104865599608),(1611,6198808639032118452264),(1612,9150589481488032718968),(1613,9335169512214403211384),(1614,8412679160296561352741),(1615,869299193969549462),(1616,101167217795220),(1617,963860487056687190),(1618,968383331761438748),(1619,13825712261),(1620,11437512784544503578655),(1621,1013428127551381666),(1622,1711436585662636061),(1623,9150553421901131186296),(1624,968389381894627487),(1625,15369273492),(1626,869298094457921684),(1627,16979574812),(1628,9150584977886995742750),(1629,115461233888888550155075646),(1630,1396185707164639263),(1631,107598678058758090038738980),(1632,9298127387684947132540),(1633,1396146124343336982),(1634,15503908959),(1635,1878069772278440037),(1636,1711436585662685243),(1637,108203214755541699262603271),(1638,117660965437526),(1639,1139516820879220884),(1640,178126320082948),(1641,107598678076773038438522948),(1642,1139516820879220900),(1643,117655865319510),(1644,130857387704535),(1645,107602773289988398068310052),(1646,11806488233050628382752),(1647,5050891975526876324775095146250271),(1648,108312969494662),(1649,6420241645857945133211),(1650,8783305932520993448434993025302550),(1651,7121262956101197283358),(1652,7932955736241568268447),(1653,118207567093831),(1654,963857187447693335),(1655,136902150701110),(1656,8043748805519661613206),(1657,4686022490505305563183),(1658,9298167939327006572692),(1659,860288145685758111),(1660,277332120402588641210264829996),(1661,981897982155915292),(1662,1085494518957400239),(1663,981902380337037398),(1664,77378373745326066475860127),(1665,123708884222085),(1666,614081130122138649675026276472),(1667,139104932602040),(1668,132506654990502),(1669,122060220588179),(1670,74961592138865116760277112),(1671,122060220809351),(1672,16711688373),(1673,118211594346631),(1674,11363649242107862130708),(1675,9150553435095270621214),(1676,14093884496544365264951),(1677,115462479855749),(1678,74961333834901890245099640),(1679,114362498031751),(1680,132504439890055),(1681,11843381719552337100862),(1682,8523413684433464918150),(1683,115154464449364470646194244),(1684,37783433336941040001228877),(1685,38388006981236198748717085),(1686,1117025213370474616),(1687,14093884498194169970782),(1688,828759099802173573),(1689,14094540948),(1690,1139537712673882164),(1691,15503966423),(1692,11474446839726003904543),(1693,4686035998005652668447),(1694,123160269275294),(1695,1080983771162443888),(1696,15237582630764162039870),(1697,8228216242957416915008),(1698,1932061833804546056),(1699,1400637077774827528),(1700,11363649248705133297709),(1701,4612194980714175078429),(1702,869299743725289634),(1703,15101182085),(1704,933445177517486532621052477519),(1705,108202698242201285109932073),(1706,4624854909797813294788254985568404),(1707,38388006981236198278955037),(1708,38388006913682203868397597),(1709,5192893615155299808382027172421801),(1710,16711606453),(1711,131957436063918),(1712,8523188488507969568903),(1713,7261909810680282510471119617310798),(1714,136352327540800),(1715,1040455773166313607),(1716,8855446084306689687696),(1717,93696104915636158038458375),(1718,292173496529775496914805170198),(1719,108203214755541699263078479),(1720,14020088513050138124341),(1721,8191075032088662097983),(1722,108313439436965),(1723,1153045213557817503),(1724,314474553190503138225204027472),(1725,139104932864184),(1726,1711471770639220852),(1727,9445818459157528420528),(1728,125909249106053),(1729,309519165813126866773551358005),(1730,8855464099249048592480),(1731,1724947384947867708),(1732,37782916652444047322095633),(1733,68010121102126211715580016),(1734,14093884491596093440062),(1735,115457101755155197662339103),(1736,8264965591174996852832),(1737,65894242622850078675615876),(1738,1121527164602957921),(1739,129757876101316),(1740,815243901531111464),(1741,564558995337248886891071504553),(1742,69520245219352135872135336),(1743,1121527164602982497),(1744,127008023118020),(1745,314473646385435442613838397520),(1746,569509848836932696514374058118),(1747,1153054011597529264),(1748,38388006981236198614499359),(1749,118210789040263),(1750,107598678099293235598630948),(1751,1441221704109391903),(1752,1126026915805282482),(1753,4612194980714980483113),(1754,314474552489265612859512143894),(1755,7268863942938726662278),(1756,519992833521680273716852104938723656581172),(1757,1008928925903593630),(1758,299617157098871729127997325380),(1759,111225344864159681416273961),(1760,9445818463005819134127),(1761,860288146021327007),(1762,309519165776233378626132254773),(1763,9150409306713055330424),(1764,15369650324),(1765,1873563973359403112),(1766,1080990919329956006),(1767,1076486769141743812),(1768,55314223014629288371585052),(1769,127008023019656),(1770,9482761484152136532145),(1771,15504023716),(1772,15839568036),(1773,2924853),(1774,118211594543254),(1775,2474746160557239841457292339200020),(1776,475426708082689692630238068884),(1777,68006726495841548491038761),(1778,292173496603584993957834391574),(1779,11806208975237504303121),(1780,127008023093384),(1781,14093884498192558989367),(1782,115759001155155279460712518),(1783,1396180210076278806),(1784,99516138307731),(1785,125909249466501),(1786,16711950529),(1787,41376907157610194669804209527648403508),(1788,16712081633),(1789,14899929286),(1790,999917328669073543),(1791,14899929223),(1792,2393557084698662332589892580884502),(1793,981889732597473426),(1794,1035945575193837702),(1795,139104327958556),(1796,9150598493085333971064),(1797,1139542654636695573),(1798,13245334237813953413158),(1799,15839568098),(1800,11363757332347545362452),(1801,15369691284),(1802,1441187619047702557),(1803,1441220604597878813),(1804,11363757365882650009629),(1805,77380144848943670346776751),(1806,1441187618913443871),(1807,1035937327917416615),(1808,15503909014),(1809,131955221045360),(1810,11437445230550092947487),(1811,1711436586065240109),(1812,127008962699430),(1813,1878069767647412269),(1814,1008926177124515961),(1815,15348222528170928521238),(1816,111225344864161882049978405),(1817,309519165997544756919495245870),(1818,89767096033440752204529702),(1819,14093884494345342009395),(1820,886403455877045606638934573094),(1821,93998336402091954316025894),(1822,819742003734659205),(1823,108203030288100962167349295),(1824,132506520756388),(1825,314474553079777614144219832368),(1826,7932987261437885997188),(1827,14094316844858177626215),(1828,126036604642849102045700197),(1829,1013423179547705396),(1830,126456051982423),(1831,13245334264205454065726),(1832,130857387729111),(1833,11806425167262682431505),(1834,7637744768021773295752),(1835,115457101755155197461012511),(1836,21103786607833687818708173732050165766),(1837,77380144848951916751347888),(1838,591805161882311353947127013526),(1839,1153054011261837488),(1840,257522661737762750684671057940),(1841,127008962322565),(1842,122609372594302),(1843,1040457420286337199),(1844,8892407130847169839230),(1845,2576153250165031468994611160285204),(1846,38386863053417298511839264),(1847,810742502202318983),(1848,15237582629114894729310),(1849,76473819441644813566705826),(1850,314470925933343350887830331423),(1851,279804976653788186213557182484),(1852,21104029996757999467943174895263260718),(1853,14093884498194371297374),(1854,111225861422538290866479152),(1855,1052282282689999326292407148585),(1856,93393320049403090404974596),(1857,1117019159478968419),(1858,8486511172590022500448),(1859,8855446054064213532768),(1860,8486529193585601749044),(1861,124809201172684),(1862,8855473082259047522356),(1863,51177428023221085793878941840464576518),(1864,136354542321692),(1865,1139547607002775604),(1866,139104864895063),(1867,139103254085660),(1868,9335061360394484817973),(1869,139102046715944),(1870,140754200043703),(1871,136897519943744),(1872,101167352012950),(1873,68009715161141307633746065),(1874,123157516836918),(1875,10330604571072852557832),(1876,136354475212887),(1877,38388006967745193223577631),(1878,16980230172),(1879,419248979691214774351046960173838067990534),(1880,11363716799951167463444),(1881,123708212650120),(1882,1387177408263913501),(1883,6641535013599545688116),(1884,11474446838078146068542),(1885,139102046814260),(1886,3210026235790281318431),(1887,1139533857470029857),(1888,1139547607002701876),(1889,1121501872412491831),(1890,93696437024583479422476329),(1891,1080956279209861169),(1892,65894242622850079749456006),(1893,7121289988699581685929),(1894,7084369465202650300469),(1895,114362498211975),(1896,132505044304008),(1897,139103254986848),(1898,1139516820744904867),(1899,810733704968315012),(1900,107603142224867123278454820),(1901,1008926177124458592),(1902,4543700508048247943509575008264255),(1903,8523251547150365376647),(1904,1008892084880941089),(1905,981899629007347752),(1906,119860794368126),(1907,127007485730952),(1908,125908041646216),(1909,1876131),(1910,11437553330685716389941),(1911,8523251546600273862791),(1912,132505782591621),(1913,13208949690512576405571),(1914,936856487049109669),(1915,1157564208629350464),(1916,277330607474187983474303238160),(1917,819747495520755752),(1918,13758783636),(1919,4685909879623765975069),(1920,4686035998006323879967),(1921,1085494519158923462),(1922,136904298733751),(1923,8892199938873414262946),(1924,16711688375),(1925,314474553079777614144354091049),(1926,136905372475575),(1927,1441187618913329169),(1928,8412679167448890220630),(1929,15503769763),(1930,15503482966),(1931,117659824758836),(1932,4686036011203483729982),(1933,114854594393887676283387969),(1934,136904298733737),(1935,1391682112234889245),(1936,314474553264290111771061764137),(1937,1139516820946182196),(1938,14093884494345341984823),(1939,14362329209),(1940,1116972980930379873),(1941,38387564200849226951163935),(1942,123709756727446),(1943,1085494518890553540),(1944,1013429776751689780),(1945,38388006967746293205090369),(1946,1157557611291771016),(1948,1121502422167945268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x337c4c98d8f1d25 0xfe4215881114ee 0xb6c579890f0326 0x267c4ce85f91332) (w 0x3aea579c98712ce 0x3ce45794cdf868a 0xfcc10889ea95e7 0x1c926c7c6350e1e)) (q (w 0x2f841e04af395e6 0x5d440f831109e2 0x10a433a8ca911ca 0x21ec5c687c710da) (w 0x22d416b82d11022 0x24dc2d884af1176 0x26544c4810f1032 0x19f40d583f30e26))) (q (q (w 0x150466f48e58c5a 0x34d46fb8d3699bf 0x17e44cc88e51326 0x261466f890f0b62) (w 0x1d244c7899f1906 0x3ce44c38af3133a 0x163c5b184a891cb 0x239403f899108e6)) (q (w 0x12bc4088e53118e 0x337c487810f0b62 0x26644c3898f07e6 0x17e42ce8f390e92) (w 0x26144cf899d1262 0x2672472caf31906 0x2396472898d1d82 0x2cb2579c0090209)))) (q (q (q (w 0xdf2596cb8d10da 0x9145e04cdf824e 0x37de2a085951a6b 0x7f43034e5397e2) (w 0x1bcc2498cf7071a 0x15a42b681511782 0x49c2cd8f2d03fb 0x2f444758daf121e)) (q (w 0x194c45d8d0b1036 0xf9443489851322 0x23944988d8f11b2 0xb6c4c986350e1e) (w 0x15ec0fe438d92ce 0x212c68581270b36 0x2614329865b1322 0x2e9c3578a29055e))) (q (q (w 0x22d445b886d1102 0x175c4ca89891262 0x1a7457b855511ca 0x259c16d89930c6a) (w 0x5420fec90f071a 0x2614093856d0b36 0x7f20a8c3e707e6 0x54453788bb171a)) (q (w 0x546487899311ca 0x49c41086d31641 0x26141f38afd14ce 0x390c27788111026) (w 0x5444758bd717a2 0x1a7457b88e5121e 0xb6c4c986350e1e 0xfe4585415192ce))))) (q (q (q (q (w 0x239416d81510326 0x36b20a8c9671326 0x1bf432c8e7d0502 0x1fc46dc899083fb) (w 0x214c4288a6714ee 0x214453b8bde855f 0xf9624b8daa871b 0xaba249c1271309)) (q (w 0x334a157c8e50e56 0x339445044ef8c5a 0x3c1c226459b915a 0xfec20083be9043) (w 0x47c0158896877f 0x15ac2b3812502f2 0x51423e8a2a82f3 0x236445a899110da))) (q (q (w 0x266457b863510d2 0x23664c9871311ca 0x111c7558179121d 0x122c46389910892) (w 0x236428b89db0e3e 0xdc44cf88e50a1a 0x15041bd896712de 0x15cc4c683931332)) (q (w 0x14ac5e048d99336 0x122c22385c902f2 0x15041a2871f1a6e 0x19741df874482f3) (w 0x368c56789eb0b36 0x264c57b82110c6a 0x6a448788c702f2 0x61c09c8195033e)))) (q (q (q (w 0x266415788d90bb6 0x1cac20f89950726 0x1c4c1bd896711ca 0x15cc4c6899f12de) (w 0x263466281799336 0x2cb445a42af8ae6 0xefe389875d1176 0x166e56781071649)) (q (w 0x315c44082d50d5d 0x35e43a085131152 0xfec2008e330b36 0x266457b8635077e) (w 0xabc4c982110726 0x5e42d385a90b5e 0x25bc4b38573131a 0x1cac4ca898906f6))) (q (q (w 0x5e64cd88e5133e 0x5e60bc87251335 0x3a4157c469163d 0x29dc3f38d628b37) (w 0x37d44c747e795fa 0x35fa0bcc99b02f2 0x2ccc16548c78a52 0x11b45e042cb85da)) (q (w 0x15045f68f2f17e2 0x27ae2ca8e4a91b3 0x236646c8e890a5e 0x15a42c3c5870df1) (w 0x1be2596c0d901ba 0x154c2c187d901c2 0x1f662f98541165a 0x128a596c6671b2d)))))) (q (q (q (q (q (w 0x331669b848b125e 0x2bfc5f685bf1e61 0x263c46c89991d1a 0x263a46cc5410aee) (w 0x225421d4aff8aee 0x162c28e8bc099cb 0x16c43d24d7989ae 0x35e66bc898e8f4b)) (q (w 0xfcc68c4d7f8aee 0x1f84719868a9a33 0xac4664874116da 0x1d84367870f09ea) (w 0x299c53b817714ba 0x216442988510f8e 0x1cac2d883f90bb6 0x13d62b98d788563))) (q (q (w 0x11cc345c6f3147d 0x13dc6fd48519b92 0x2af4249890e96db 0x2f5c08381a50562) (w 0x26242c88b2511d6 0xac62bd88e5132a 0x267a249c0e9163d 0x2db45e0850d0562)) (q (w 0x35e427a898d09ae 0x35fc4cd8179130e 0x29dc01342b1925e 0x2c5a013c67d15fa) (w 0x68a27ac6fb0e0e 0x2a446c641a38a2e 0x26266658d6a925f 0x2a462d883f90ec1)))) (q (q (q (w 0x2c5e2e485cb1781 0x24c45b18ed11781 0xb2e3b782ca9993 0x16742398b630945) (w 0x35ae5b1856c9997 0x159c6bcc47d0c29 0x189a372c53b0dca 0x1a6424585f3057a)) (q (w 0x2bfa34ac6951aff 0x1cfc472899b0b2e 0x3260648d189b1f 0x36ea6d1c4750949) (w 0x27245ff4db9896a 0xa8e0d782a29393 0xd8a5ffc4970ad5 0x3ba26ddc31d0242))) (q (q (w 0x2b9a721c0770912 0x23644114ae78a82 0x15e45ca80a091b3 0x1eec41e81490962) (w 0xecc15387e90f52 0x2fec0bb8175076a 0x1f1c214842b19ba 0x77445d8811171a)) (q (w 0x261c0c98deb095e 0x1c4c20188d902f2 0x363c4ce8555132a 0x41c68989850082) (w 0x169c5738125121e 0x2864cf85411a1e 0x21f20a4c4031045 0x394c3bf41759626))))) (q (q (q (q (w 0x1cfc38f871b02f2 0xbcc5aa42a791ca 0x21b41a586e70c2a 0x346445d88b5171a) (w 0x41c641898507e6 0x159c592815108fa 0x26644c3872b0a82 0x1c7c38d81790efe)) (q (w 0x1c3c57b88e50e7e 0x37da0a8c2a71326 0x5e43bf81510b7e 0x1c7c472873f0e36) (w 0xd9c593838282a3 0x3745c383e71906 0x30d40828933130a 0x15942cf802d11d6))) (q (q (w 0x11b429484a3095a 0x1cac39f85411a66 0x263c38d8179130e 0x1c042fa871f0ee6) (w 0x5442d388e51322 0xa9e07f8eb681bb 0x174432985050d8d 0x11a4158857f19a6)) (q (w 0x36bc16382a70aa6 0x22ec459881b10be 0xfe44998a5d11d6 0x28406e8b17121e) (w 0x261c39585410b4e 0x1dcc4c7871b02f2 0x264c387871f02a2 0x37647289910e02)))) (q (q (q (w 0x1504699893116c5 0x11d4070889685e7 0x154c17985830df2 0x37fc6fd85f50a82) (w 0x12b2179c0dd164a 0x3b5c01d802d0562 0x37fc59282f3054e 0xa7c33c403b81ba)) (q (w 0x14140e186c702e2 0xd142b3807f04ba 0x2d8c664839d1bba 0x164444b81e31782) (w 0x34cc2a984750562 0xfcc49988eb054e 0x259c0508c83130a 0x1c0401d86310e4a))) (q (q (w 0x1cfc2a089311322 0x263c0d588e50e56 0x261c38f81510ee6 0xee4c9871b02f2) (w 0x169476b857f1345 0x2d425684df005a 0x11cc05082a70562 0x1dcc472873f1c26)) (q (w 0x2c9406c84628143 0xea05acdfb1bfe 0xee38f81510142 0x28601d85511989) (w 0x8241ac8d3b1309 0x377427f868d0c52 0x2c5c2bf890f1782 0x1c940508d331a6e))))))) (q (q (q (q (q (q (w 0x5443b9898f0076 0xee2a088e50e3e 0x28601d8aff1335 0x1504050858b1a69) (w 0x2842ca8afe8143 0x2bca050c03b1336 0x1bec26040dd8022 0x5c6050899e82a3)) (q (w 0x19f41df86df1805 0x25120e1c71707e6 0x1a6212ec85f14ce 0x5d4357429f8582) (w 0x38820bac67d0c5a 0x2eb2153c4751c8a 0x2f8c40f42f38be6 0x127442144b19cae))) (q (q (w 0x17cc12a825b0c4e 0x160e07986828983 0xad61c5828f0569 0x23d21c5cadd19ad) (w 0x1ea64c6868381e2 0x1bdc23e80d319d1 0x34e09385690ada 0x426084810d07d5)) (q (w 0x2482086c5e90e3d 0x152c59143eb891e 0x152e2a58b3c90db 0xc5419c83590f21) (w 0x300416083668f23 0x29cc00c42c1845a 0x189c312850115c6 0xc542a286f90e76)))) (q (q (q (w 0x1e4244bc2770be6 0xe641c7889701f6 0xc542f985450df2 0x1e4607d833c8733) (w 0x9fc0fd8607053a 0x5c18a85f3045a 0x19a414f48978732 0xd8c13f83350c0e)) (q (w 0xc5406c82c106ce 0x189c2808399002e 0xa7e2f988970c4a 0x7ec303829d0679) (w 0x19bc39b8018916b 0xb0407186f9187a 0x140414f88b504fe 0xe6444b86270c4a))) (q (q (w 0x38e18a85f3002e 0xa7e3048bb908c1 0x188c117846303fe 0x3bac07185f30c4a) (w 0x220e02688828733 0x2b8a14fc29f03fe 0x8bc31380610582 0x38c18a85f3053e)) (q (w 0x128a030c3991dd6 0x11cc23186050d6e 0xe6403083eb1be6 0x18607185f31dd6) (w 0x2562071c4971241 0x151c5b7401b8036 0x25c43288a028583 0x290c0fd8c1e8733))))) (q (q (q (q (w 0x16e43b141fb9a9a 0x1ade0c988e28ca3 0x31aa44bc1291875 0x36fc50948b598aa) (w 0x11e430248d992e6 0x154c2c880dc9243 0x19cc42149318a86 0x19ce2f984791242)) (q (w 0x25162c5859518c9 0xb46ca86f30aa5 0x12a429a86b90102 0xb642fb49598946) (w 0x118c23084a88bef 0x265629484ac9327 0x16544de4ae788da 0x53c0c04af38b16))) (q (q (w 0xe2e38d838a829f 0x3b2a57bc5971da5 0x6dc7514aff879a 0x275676a89d49627) (w 0xada399c7130e65 0x1c4c79242b78a8e 0x7ee20781fa962f 0x115a012cb290049)) (q (w 0x1b6c2af44578ede 0x19fe381867e8abf 0x2db2591c491166d 0x191467c4b2989f2) (w 0x1bae18586ea966f 0x366a59ecca11685 0x1dbc1e34b4384da 0xf0e3bc83c2878f)))) (q (q (q (w 0x2a6a263c4c71b15 0x18c47304a9b8e06 0x9e387802696ab 0x36225b6c701177d) (w 0x1c5c4c44b6f876a 0x1b6e36d86e49313 0x2eba372c7151591 0x62c6194ac98e06)) (q (w 0x56625f81588317 0x2d5a596c46f1659 0x1bec1dc81510512 0x224c533889b0f32) (w 0x10ee719843a972b 0x1d125d6c26d1891 0x2bb44a74baf8e5a 0x357c2514aed97a6))) (q (q (w 0x2efe6ca84870d26 0xd7a300c6550c01 0x2a225e0c3691a9a 0xd2a544c7030776) (w 0x30921c3c387070a 0x30063b7866518f2 0x5451f84951e05 0x198c26f854308ca)) (q (w 0x2ef224ac5f30aa6 0x7c5814bbd87e6 0x2d5c1248e810046 0x17bc18582110552) (w 0x178468c401f83c2 0x379a011c19d07e6 0x3ccc4d541a18342 0x2d5e4db89b91342)))))) (q (q (q (q (q (w 0x1942601c12906cd 0x954255465187f2 0x30d62ca8c2e9867 0x1fda2dfc5bf0b86) (w 0x162c5b14c3b9a8a 0x31563718d189893 0x21bc5c688b70191 0x22ea064c3f310e2)) (q (w 0x14ec68c856b13ba 0x14ee1f986e90dc2 0x3792374c30b16f1 0x1664482893f033a) (w 0x16fc1858b25020e 0xfcc3898379133a 0x26dc1bd89cf149e 0x16fe4c0872506e6))) (q (q (w 0x27760d382df16b9 0x3794635c599127d 0x2674185837b139e 0x281c38c811706f2) (w 0x1c941b989b70b7e 0x166448245bf9302 0xfcc2df819d18f3 0xdec4e78373136e)) (q (w 0x16fe52789810e4a 0xb6c0e186530ffd 0x18d433e82110e26 0xd2c33d8c548387) (w 0x8245318a770c52 0x6742158bcd1022 0x16646178905090e 0xfcc389858b0b2a)))) (q (q (q (w 0xd2e08b85bf05b6 0xd1c51281c31001 0xd2c5188211177a 0xd2e1f985bf022e) (w 0x28c45f6858b1869 0x20445318afd174e 0x1664482819d0856 0xb6c1a58a070a82)) (q (w 0x1c7a1a5c3f30b7e 0x175c1a587ff908e 0x19f415d434b949e 0x2ef606f8180974f) (w 0x2b9468a80f30dd5 0x20044378bb50ffa 0x3a7a61ac34d0dd7 0x3a7262ac5d70696))) (q (q (w 0x1ffa650c9cf151a 0x31ac3e747ff8bae 0x175c62a89b71942 0x93409f85bf0ffe) (w 0x78431d88130fae 0x31544db8ca105b6 0x31ae2df87ff0bae 0x31ac572880f18f1)) (q (w 0x31544db8ca10b7e 0x18d46294c6b8bae 0x375c3068a310ca6 0x2b94440832503b2) (w 0x6743e78813102e 0x11cc16d8905127e 0x32843ff85bf0b32 0x293c62a89b70bae))))) (q (q (q (q (w 0x23922dfcc6b144a 0x31544db85bf1aba 0x26740788c788b7f 0x16fc62a89b71aba) (w 0x84438b82328b7f 0x19c603e86708fff 0x2cd2629c1f704d1 0x11cc2534b3585b2)) (q (w 0xd8a253c5f31bae 0x100c5384c55862a 0x8ae11582c494e3 0x1bf431785ef1b79) (w 0x31ae2018ca8858b 0xcec1ce81d9168d 0x10b25a3c6550672 0xb4c1d986611552))) (q (q (w 0x1984143815098f3 0x2af2143ca6710be 0x32860ce83b5022e 0x412475c59911d5) (w 0x140c01c8cc5978e 0x11cc306814510a2 0x30a432986551322 0x27ac2ca85df0bd2)) (q (w 0x243c475815b0562 0xec16d898d07c6 0x1c7c3b9899f1332 0x5e44c38d8f133a) (w 0x232a01dcc8312ce 0x71c0adc89314ce 0x29842fd42b18e0e 0x243e2478d1e8bf7)))) (q (q (q (w 0x259e340820d0c2d 0x26461d183111bc9 0x261c4cf8ca111d5 0x23944c2871b02f2) (w 0xea0bcc573131e 0x295a01dc1790e36 0x5c44c641798a02 0x1f4256403b8076)) (q (w 0x702475c47711cb 0xb458f41c180fa 0x1bcc6c08c7c930b 0x263c0b88b9c930f) (w 0x132c274403b8076 0x5c638083b305a6 0x28fa169c0931145 0x3c5a265c60509be))) (q (q (w 0xee01d899b0142 0x267a050c5991e35 0x1dbc228403b8076 0x228e03e8c5288a3) (w 0x17cc39d8c610041 0x2f44163802a931b 0xb2c05e8b52931f 0x33fa05ec2fd07a2)) (q (w 0xf1c3ab42cb89ee 0x266e521803a9333 0x18bc365868d13f9 0x267e2988d5a933b) (w 0x33fa4f5c3d10075 0x16542f5858b0a46 0xadc0e880148a47 0x2b9409e8e1083a3)))))))) (q (q (q (q (q (q (q (w 0xfcc6098de50ffa 0xade1d7830b0e1a 0x53a530c57313f5 0x4ce09982f5081a) (w 0x220a0a7c2a70951 0x303c5ef4b9d97fe 0x30a62b98a02981f 0x11561e880bd08a9)) (q (w 0xb8a629cd110075 0xd1471142e380de 0x17646314cc98a82 0x276c51081e11a2a) (w 0x844107820b145a 0x19fc38189e9146a 0x82e4be89b30616 0x34ec107ccc91245))) (q (q (w 0xc2c58a89010416 0x26cc2b98a030e56 0x298c65e820e8417 0x15cc501820b0fde) (w 0x26cc1858b151202 0x291c524872b06e2 0x3e4441420b8ed6 0x82c392420f81fe)) (q (w 0x314c6fa8a130e3e 0x73607f81cc8417 0x82a4f4c0ff1501 0x84461a420b8bba) (w 0x2ce401c89f0946b 0xb8a4f8c4731b92 0x190c1428ec50692 0xaa4375801f0492)))) (q (q (q (w 0x78431889971836 0x7e108830b0e1e 0x10d2142c7f90e81 0x82a154c30b0dd6) (w 0x2a74713420b8726 0x6440a042e38cfe 0x190e69c8cbc8693 0x269a375c573069d)) (q (w 0x3c7c75a49979c22 0xc2c38b8a349503 0x306e2cc8900946b 0x162c2ca82451a7d) (w 0x30d650982458a82 0x318e2ba85771406 0x220a664c11f1649 0x15045578cc913d2))) (q (q (w 0x82c6318a449993 0x32f45a28a5e98c7 0x33a62ba8a4499af 0x18aa67cc4890945) (w 0x3a4709462b8be6 0x34d618e88829a3f 0x5ee0bf850702f5 0x220a69cc3690075)) (q (w 0x280a69dc1290242 0x19c433c4245848a 0xbf46d388a30382 0x14c43bc859706de) (w 0x19c6410879a8383 0x19e23cdc89502a1 0xeec3cd482189be 0x121413a48958dfe))))) (q (q (q (q (w 0x27f2451cd4f04eb 0x19b2385c70b0e12 0x121c47f4d4585ee 0x10e42228da491ff) (w 0x17ac0dc8be90d96 0x14c43bc816d0a02 0x340c47f81c10012 0x706298874d08ea)) (q (w 0x70221cc57f0bd5 0x70663188a30b2a 0x2542222c9090075 0x228e0a28a570d1a) (w 0x110434880b10455 0x2e2c44484311486 0x7641b48b9100ba 0x250c56d8cbf0076))) (q (q (w 0x2c1c451405d92e2 0x1d144538af50e3a 0x141427f803b0776 0x14c43bc85231212) (w 0x1bec2cc88f51286 0x281c504872b0716 0x33346e740b18b2e 0xbf46188e5f133a)) (q (w 0x27f2115c5310ef2 0x25c44518637090e 0x8ae29887790456 0x140404089a514ad) (w 0x27f2218c5310912 0x1644fd8d0900ba 0x12ac23484730102 0x1de42cb84310946)))) (q (q (q (w 0x194c672405d8a62 0x217c02e82fd1b4e 0x1de4115871d1126 0xe2c2cb8a070df6) (w 0x33fc05881bd1412 0x70463185750b16 0x391423184a280bb 0x128a058c1290242)) (q (w 0x2d8c00a801908c2 0x14c465580b11e5a 0x704631805d03a6 0x2c61808bda80bb) (w 0x2b5202ec59500b9 0xa2419241c186de 0x2b320a8c3b902a2 0x223a0e9c3fd080a))) (q (q (w 0x15d44fc812102d6 0x251c18a8bc100be 0xc541b48c208457 0xc062ba89f88513) (w 0xa24051888f0252 0xc541b4822b079a 0x2bfc4bd422b8076 0x27e2144c31506d2)) (q (w 0x208c2d385b9164a 0x7ec48d8289100a 0x251c64f83e70822 0x1742bb8a170456) (w 0xdfc50c422b8076 0x8ae1158c6300ba 0x80c0df85350f15 0x28c22b8d0102d2)))))) (q (q (q (q (q (w 0x33546678455017a 0x3c8c3b789d507a2 0xec1b483150456 0x27e2115c05d18c6) (w 0x14d40df42898aee 0x2d4c20888af0d9a 0x353433585a10816 0x33c414443698ede)) (q (w 0x19b42ba836906ae 0x1cdc377840b16a6 0x1dbc6a6866b0eae 0x251a144cc6300ba) (w 0x2ccc14443698aee 0xa2602e840f06d2 0x1ce43a78b530d91 0xd542b386f90a0a))) (q (q (w 0x2bdc28f8ddd090a 0x19c42bb876f0a82 0xa240e084570bea 0xc020e0cc630ede) (w 0x1740e083558aee 0xe2e2688c368383 0x168464880df02ad 0xe6c1aa85851c42)) (q (w 0x37c3d3827e81bf 0x351471640df8ede 0x1bb439b8e7317ba 0x1dbc02e81c101be) (w 0x1cd46ee40df98c6 0x150457b80ad0d22 0xa2402e83550aee 0xbb42268c6305da)))) (q (q (q (w 0x55e631876f0512 0xd5464885a1037d 0x9dc228805d02ae 0x37e631828901be) (w 0xf1a0abc5771415 0x194c2c787cd0a3e 0x1fd42ce8863157e 0x23dc0f080f1064a)) (q (w 0x55c2bb8973141a 0x55e1eb839d0dfe 0x8b4314848b06a9 0x17459981570d1e) (w 0x55e1158c6301be 0x484233858f001d 0x1bd41b383551806 0x231c5c78aa10d8a))) (q (q (w 0xc8c02e81570cca 0xf54144876f0456 0x318c06f8b3305da 0x34c476b89de82af) (w 0x113c575821f1686 0x2ccc176815706de 0x8ac19180df07ae 0x1741b48c630ede)) (q (w 0x1f84405840681bf 0x7063ba869882af 0x7c62f981f11671 0x8b62f98bc91085) (w 0xdec38f858b0efd 0x165460542898e4a 0xdec38f877f0512 0x93c3128be70a02))))) (q (q (q (q (w 0x2482144c5f30e4a 0x1343ec8c0b09be 0xa2432b89a71ace 0x93c5f386250a02) (w 0x1c941bc89350be6 0x8b2144ce631366 0x17cc14486070ea2 0x269a116c1f10e3e)) (q (w 0x1fbc24b8a771292 0xc2418f83271116 0x26342a18be70df2 0x248473181d9049e) (w 0x19ec35a868d0c0e 0x26a438183af1b2a 0x1dcc01089b9136e 0x26840f8822d0ece))) (q (q (w 0x17cc1bc837b0076 0x7c6392871f126a 0x8b655084df0ced 0xdf2144cea5134d) (w 0x1c9438f82890eee 0x12546cb428983e2 0x375c2398df3066a 0x24d4176c7250be6)) (q (w 0x31fc5ff42898512 0x198c3394369892e 0x222c3ec8c0b08f2 0x15041b48b23126a) (w 0x2ee20f8c5f303e2 0xa242f981f1007a 0xa262c78c0a83e3 0x17cc239866f177e)))) (q (q (q (w 0x7c43b489a90ece 0x1b7445c41f18e3e 0xe6e2a5801886d3 0x365438f86b51c1d) (w 0x137c6cb43d18be6 0xf562f98a3b08f6 0x107c2eb83d10f41 0xf5e33b8aa087a3)) (q (w 0x36c21e8c8a507a1 0x38c670831d0a92 0xd642b544078be6 0x20242a189f08817) (w 0x3c343468c83165a 0x17cc6ca81f100c2 0x2c8c6bf443187a2 0x36542b989bf0a82))) (q (q (w 0x3c2421883d10be6 0xf410043d183e2 0x1846cb88430532 0xf423d8d3a807b) (w 0xb04796877e8863 0x1c7c392835308f2 0x1894218803d1e12 0xb062f986230922)) (q (w 0x101c1368ae30de1 0x1842f986071542 0x246c0c9893886a7 0x268c13e8a190b4e) (w 0x284c4e082db0f9a 0x9b4571440792e6 0x101c3b483d70ff6 0x1c7c5a5835309ba))))))) (q (q (q (q (q (q (w 0xf421882c10cf6 0xf4478480610be6 0x1b8c5a8403d83e2 0x35c2160cb811026) (w 0xf5410043538dc6 0x210c0308d970532 0x195c3b489f887ab 0xf5c23983d487af)) (q (w 0x285a1eac0610e3e 0xf41ea44078b7e 0x36c201ec1f107a2 0x1be21eac73b0b02) (w 0x76419383090a9a 0x19a461e86050c0e 0x2c84456879904e2 0x101c1d787031432))) (q (q (w 0xf5424387cc8863 0x199c35a831b0c46 0x27042188aa104fe 0x17e438f8df9128e) (w 0x17cc784803d19fa 0xf440f880610076 0x23b201ec1f11906 0x23220f8c0f10b42)) (q (w 0x143428b84ab00fe 0x169c3db8b0087a3 0xf4624583d11a6e 0x19425584f90511) (w 0x41c0f883d10282 0x3884245859d1a6e 0x6ac4d98657134e 0xec2ee89a11352)))) (q (q (q (w 0x1dfc641872506f2 0x302a0f8c5dd0e3e 0x12ac24385950b16 0x754464807f0a66) (w 0x26ac5fc88ad1036 0xec1d789b3007a 0x26dc2ee89a106f2 0x26e464181f10e92)) (q (w 0x2f420f8c7251906 0x31c4476809d152a 0xf460f0823c8513 0x121c4308cdb1a49) (w 0x16443f88c0b114e 0x19544b4863b0b3e 0xf5601e89ab0e02 0x1e6418780ed1a29))) (q (q (w 0x233450088670f12 0x143403684690d66 0x1d4487821d0952 0x21f41ea8041091e) (w 0xf4446488ed0fae 0x1f745a783bb074e 0x26bc08d860f03c2 0x26ac32a89690c76)) (q (w 0x25bc3bf4041807a 0x26cc39f81f10082 0x28a2020c5d70e3e 0x2f3c1be421d90fa) (w 0x10439589b887ab 0x1cac2cc82888083 0x1ddc4d089b905b6 0x1cfc38f80411352))))) (q (q (q (q (w 0x25a44d9803d1356 0x1dac1ea404183e2 0x25a43a4871f1352 0x1044db803d03e2) (w 0x15b43798c7e8083 0xa2624885c317da 0x1c921eac12517fd 0xd4c19440418082)) (q (w 0x10c66ae804086a7 0x12b4243846d18c9 0x4540a080650956 0x14cc74789710b16) (w 0xb443ed87b70f32 0x2e0448688ad118a 0x260c3958ac917f2 0x1c941b8896b033a))) (q (q (w 0x23a432a80f10776 0x113e4bc896d12ea 0x204c5728a670f39 0x3c144e182db17a2) (w 0x1c0c07883bb0fba 0x3c1447744518076 0xec22888f91b66 0x23e46d988ee88a3)) (q (w 0xf4228844e88af 0xec2cc81f10082 0x1d242df44318862 0x1c7a218c431089f) (w 0x1e6475a443d887a 0x16645908901115a 0x3c144e58a49075e 0x1c140f087490b7e)))) (q (q (q (w 0x35744be8a210076 0x1040f8803d0862 0x11462078c1c8863 0x34fa23ccd3b1739) (w 0x1f4c68d857f0a0a 0x11ee2a0848b1a6e 0x150423d8d3b1559 0x10c40208a131852)) (q (w 0x12562b98a0688f7 0x1ea224bc1f118b1 0x36cc2b98a070b42 0x1346530836d0076) (w 0x281c1d685a111e9 0x27ec6d98af109bb 0xf40d584d10ae6 0x1041b6803b08f6))) (q (q (w 0x18a224bc6eb092e 0x11e41ac800f0a0a 0x11e65f9856b0ace 0x1ec27c8db90a71) (w 0x2fcc2b38467024e 0x344c5568dd31b42 0x2472268c6f30916 0x2bc45138eff1922)) (q (w 0x145e0d5803b075a 0x1674756849108f1 0x6c01e85170b1e 0x125c2a0836d08f6) (w 0xa9c58f44798082 0x10400d847901d2 0x377474d4479892e 0x260c77f890d19be)))))) (q (q (q (q (q (w 0xec0f8847911d2 0x125c2d0854106da 0x2efa23cc04106e2 0x167440482a709a2) (w 0x10c400d84790b1e 0x11e60208371092e 0xdc423c84310f41 0xea23cc7250082)) (q (w 0x3c473b449796d6 0x166c47944d1875a 0xb6c01d863b15e2 0x148e3798aac8a2f) (w 0x152e1b88ebf1381 0x285c32b851713f1 0x152c74c803b1b66 0xec4e08db3142e))) (q (q (w 0x25cc392836d06e2 0x10c423d84791416 0x10601e81f10082 0xa9c3e986b91b41) (w 0x26a44a380410e3e 0x10c654d881283e3 0x211c0d383af085a 0xb6434e871f0bf2)) (q (w 0x203a23cc53511a2 0xebc38280f11676 0x223c23a8b6488f7 0x10c47874517921e) (w 0x23dc320851711a2 0xebc576891b08f6 0x1c7c2fc88471432 0x26a4020869d08f2)))) (q (q (q (w 0x27e401e8a0b03c2 0x3c344e041f183e2 0x7c64d4804103e2 0x7c44b98c831351) (w 0x10c66ae803a83e3 0x1046fc89a903e2 0x147c2948c0a83e3 0x25a45b5837c88f3)) (q (w 0x11b46058d0904aa 0xf423c8da10f56 0x1c9434e820b03e2 0x34dc2bf89a70082) (w 0x2b4c1be4479934e 0x15cc23c447b80b6 0x1e54205447983e2 0x3682205c47903e2))) (q (q (w 0x202435c885708e2 0x151c6ca80e317ba 0x1c7c3ba81f10de6 0x11e42458bf30082) (w 0x1c9420586288a8f 0x344c42b874d0d72 0x11e42458bf30a8e 0x102e020871f0eea)) (q (w 0x27a43798bdd194d 0x7c420588328a8f 0x102e020871f0eea 0x25622a5cd5d08f1) (w 0x122c1f28f15054e 0xdcc38f81f10aaa 0xf9623c80410e4a 0xb6440883691561))))) (q (q (q (q (w 0x18a4467867b1e1e 0x3bbc1f3848f1a42 0x222411783eb0dea 0x2a0447a86410a8e) (w 0x1cac78083af1232 0x281c4fd8971193a 0x1c7c3b381f1007a 0xdcc2a5803b0816)) (q (w 0xf9423c80410e4a 0xf42b981f0807b 0xf41bf81f0807b 0x1ae46af403d8082) (w 0xaf402c80418956 0xf41a08be71a4a 0x13e473241f18be6 0x122c69b8de90956))) (q (q (w 0x14146998e64845f 0x95443b862912c6 0x122c117807700fa 0x8be3928d370a82) (w 0x15fc2c581c50301 0x128a1b4c1550b22 0x241a1f2c46d09ae 0x195416f859916de)) (q (w 0xf947348a490efe 0x289c3148a6d06d2 0x21dc12a81cb1bae 0x24a41f3807d00ee) (w 0x23840d384bb07e2 0x195c52783af00fe 0x2edc01d822f1412 0x1c941bd89d10e3e)))) (q (q (q (w 0x1ed44554369807a 0x154c074814107cb 0x15140d38369093a 0x1f403f887711c2) (w 0xf408b806500ee 0x282432b8a4f075e 0x1c941bd89d1045e 0x2321b4cbb70076)) (q (w 0x197c3d180470096 0x30540f38b710436 0x38ac3d6834d1512 0x298c5728a671536) (w 0xfbc4088813102e 0x46c0d384bb085a 0x45c38c830b0682 0x162c1994047875e))) (q (q (w 0x238417f877f0b2a 0x121c13182c7008e 0x290401e860f0c3e 0x72c6eb8a270e3e) (w 0xdec4e8803b0472 0x282432b8a4f0e4a 0x3441b48bb7045e 0x12ac2f28c74808f)) (q (w 0x8bc504871f008e 0x1b046b0404786d2 0x179423a877f1326 0x3752025c4ab0952) (w 0x98c23a84ad0bca 0x12c247861f1326 0x1c7c0e58965008e 0x282432b872506f6))))))))) (q (q (q (q (q (q (q (q (w 0x11e1b48bb7045e 0x167c77286a10665 0xeec47089070b22 0x1f7450c81e1169e) (w 0x2a8c01d86550c76 0x107c1bb820b0eee 0x289c392871f0e36 0x11c4c181cb1bae)) (q (w 0x2361a0837c8097 0x286210dc29d0cf1 0xa762f2822f979e 0x2824199858b18e9) (w 0xa74255848b090e 0x12c04680fb1a66 0x375c02389830a8a 0xf438f87250396))) (q (q (w 0x1aec15c8304811b 0xa7621f8b7d0c52 0x1c7c5248de30efd 0x260c0e58dd7144e) (w 0xae652789d1008e 0x10fc15c8df9045d 0x1c9402389830ea6 0x8be0e58dd70e3e)) (q (w 0x167c5248d090665 0xf846d982310b22 0x293c117803b07be 0xd0421f875313a2) (w 0x289c02389830022 0x1c7c39281cb1bae 0xc643c8422f807a 0xbfc0238ec285ff)))) (q (q (q (w 0xc1601e81cb045e 0x11a414286df1605 0x3e4323855301e6 0xeec3eb89070492) (w 0x1f7411e83b9074e 0x82c55186550c76 0x1c140f08305083e 0x8bc17f803b0616)) (q (w 0x3442a2808d00ca 0xf41a0811b0e36 0x375c513871f1482 0x23602389830396) (w 0x8be03d807510ed 0x7845a788e10096 0xec32a863b1432 0xddc10587771546))) (q (q (w 0x1c9438f871b083e 0x260c0e58dd7144e 0x1dfa025c08d008e 0xc1677285330b1e) (w 0x1c7c247890f1a42 0x14d418243698096 0xda44c98475095a 0x12c046871f12ca)) (q (w 0x28641bf8538860b 0x121c26b85e506d3 0xda21efc4ad0952 0x17941b4c77f0a3e) (w 0x13e469b84d287c3 0x12ac23685f90a72 0xf7c23a8993091e 0x28644b2808d0e3e))))) (q (q (q (q (w 0x12ac2368369060a 0xf7c23a8993091e 0x23438f804b060a 0x17ec5e2436992ca) (w 0x1c0431d86550bda 0x14741a58a490ff6 0x14341b487491bf2 0x11d44c9848f0956)) (q (w 0xf418283df08d2 0x375c513871f12ca 0x23402389830396 0x21da182c04b13a2) (w 0x18a42a98059005a 0x14e45df84fb0de6 0x286426b83e10bf2 0x1c7c24f84a10bca))) (q (q (w 0x12c0468305045e 0xccc2ca8c74845f 0x121c23d85530a86 0xd046d084a31412) (w 0x11c3928965007a 0x8be11783050096 0x15cc1a5cdf91431 0x154419e87530572)) (q (w 0xd041be871f0396 0x309c37a8725008e 0x15c7108a090096 0x234117847510ee) (w 0x2e5a023c03d060a 0x1954380885f14ce 0x2361d78e108097 0x12aa117c3e91321)))) (q (q (q (w 0x12a431482b989aa 0x169c3688ab2860b 0xf7e5a6881286d3 0x28721f0c3f11bc9) (w 0x2d1460943ef87e6 0x15ac2d381070ec2 0x19ec205c3f30ace 0x11e601e848b0c52)) (q (w 0x7c223dcbeb1195 0xf41a0806315c6 0x37ea031c71f0be6 0x17f225dc4910b96) (w 0x19ec6ca85ed08f6 0x19541e888b31292 0xea1e8c7030c76 0x309c628447b9be2))) (q (q (w 0x18a4083831289a7 0x148c22e43138ad6 0x12b222ec03d0682 0x7c463444d58a56) (w 0x74400c812a83e3 0x2fc414485950b8a 0xd042a0845d1a6e 0x45c67641d1807a)) (q (w 0xfcc7638bcc8513 0x16542c580148a47 0x220c2c580188a8f 0x2a0c2ca8df90a8e) (w 0xed43b845478076 0x299c465897511f2 0x152e45d88b31036 0x18a428580ad0461)))))) (q (q (q (q (q (w 0x24041da8022815b 0x1cac1f98d190a96 0x18ec69388ca8a97 0x272c4e187010caa) (w 0x2b433d854b12d6 0x2042f685df0b32 0x2edc01e83411a4a 0x16fc39283770e3e)) (q (w 0x37e400d874905da 0x128c23484ab008e 0x270a056c4870a3a 0x244c4e589bf13ce) (w 0x17a42cc8e5d0a96 0x164314867b0682 0x121c25580ad00ae 0x1c7c54185470a3a))) (q (q (w 0xbb42df872506ee 0x11c6fc801b0e92 0xec5db81d1007a 0x14745bd8ec8815b) (w 0x121c00741d18a4e 0x134c2328d250b2a 0x1bcc2a1854503a2 0xd046fc801b015a)) (q (w 0x2b601d8bb7007a 0x284a0e8c495080d 0x16743bf45279852 0x11946928487001e) (w 0x1c7c5db803d0682 0x150c379872506ee 0x12a22a3c01b0a8a 0xd6a2a5c48f184e)))) (q (q (q (w 0x364a1adc5290d72 0x2af44194581801e 0x10641ce828903a2 0xbc0e28a6d067a) (w 0xf4023834100f6 0x15cc44444199762 0x365434784190b37 0x106601e8341025e)) (q (w 0x27e44e08ca111ed 0x16042cf8419080e 0x11c2e6835b095a 0x34942a384870bf2) (w 0x15142a7854d0a96 0x1bdc37985430a82 0x1c7c5db803d0682 0x223a1adc72506ee))) (q (q (w 0x151e33184198b36 0x152e5db85731e21 0xed42cdc1e3008d 0x170e47b8701033a) (w 0x152c20389c11416 0x106400c858f0b22 0x123c2a3846d08e6 0xddc01e84870916)) (q (w 0x151e1ad8a830e4a 0x163c2c885c3080d 0x37bc2ff454b807a 0x20444098a6310be) (w 0xb6c31d81d916ba 0x286450982ff07e6 0x23dc2fc8753033a 0x17b4234871f156e))))) (q (q (q (q (w 0xf41a080111a4a 0x282c2a580190a8e 0x27045db897308e6 0x198c236872506ee) (w 0xbfc3dc8d748b87 0xe7428f868d0b9b 0xf40238abd0efe 0x1c941bb89c10e3e)) (q (w 0x17ee3318407176e 0x1dfc14e816f0175 0x246c468814d1aaa 0x17ec0c38193034e) (w 0xf41a085c30b42 0xc6400885470e3e 0x282c2a5801901f6 0xddc4e08bb708e6))) (q (q (w 0x536331846d0e4a 0x41c08b845d13f1 0x5365db803d029a 0x1ccc14186a7166d) (w 0x2f3473682a11522 0x82411888bb0bb6 0x11c3148b8d03ba 0xfc427285050626)) (q (w 0x169c2bf890d0032 0x117469b8107023e 0x2dac4b589710356 0x2edc01e83410c1e) (w 0x11b4008872506ee 0x26020b7c66308e6 0x15cc0b74283992e 0x5362a3835b029a)))) (q (q (q (w 0x15fc31482b91ba5 0x117469b841b00ae 0x7c45b589711092 0x15cc541871f176e) (w 0x2b40a6854706b6 0x14843e6416f8076 0x23442c8859f0a2e 0x7c60ce81a711ee)) (q (w 0x82408b8523008d 0x13ec69b862913f2 0x5427c85210a3e 0x397214ec03d09ae) (w 0x19442d0891b038a 0x27e433d80470efe 0xb6422e86291a12 0x234402b8059002a))) (q (q (w 0x128c48784ab08da 0x270401e8341053a 0xbb450541c592e6 0x7c40e2858f0a96) (w 0x5340b789c1111e 0xd6c54185471e26 0x1c941bb871f176e 0xc12056c0ad0076)) (q (w 0x2f4202fc05700be 0xa0c4b5414d85b6 0x26fc1da88f482df 0x31c1488098838b) (w 0x544464099819a 0x101c0ce8d5883e3 0xf450588f71382 0x7c600c81f08507))))))) (q (q (q (q (q (q (w 0x1602080c1010075 0xfcc4994291802a 0x23d44df872b0e02 0xec214ec9fb140e) (w 0x39bc11842a1875a 0x14043498be7049e 0x2b4191803d0682 0x164c2d181f0849f)) (q (w 0xbb606a8bb08573 0xc162c7859d03e1 0x26fc47a83f30541 0x1a8c3528c068627) (w 0x217456584a90bda 0x12bc104825519b2 0x11e41be85a70cf6 0x1c9469b840b020e))) (q (q (w 0xa844808ca51c42 0xc2c1a0860f07e6 0x11c189854105da 0x17e438285a101aa) (w 0xf405683230cae 0x10c0d1878286b7 0x50c07a814102ee 0x380457287b50f8a)) (q (w 0x77448987fd1006 0x169c6a1823914ea 0x388469b837d020e 0xd0408d87250b3a) (w 0x11c389830b0646 0x3c42fc89cb007a 0x12ec182441b815a 0x23bc20d84031226)))) (q (q (q (w 0x354023831306b6 0xc8c32b803d05da 0x168405687050bf2 0xc4e5c68cbc85db) (w 0xa8474b435b9176 0x1da4546804707e6 0xf438282ed0e3e 0xc12176c73f015a)) (q (w 0x282c2a085f31646 0xc8c38f876907ae 0x23e21ebc5f9015a 0x41c6f285a1075a) (w 0x270c0d583f31c42 0xc8c32b830b13f6 0x11c38983d7015a 0x33fa20dc03d01aa))) (q (q (w 0x1304127858f1ba6 0x195c6eb84730cde 0x1c942f980ad0646 0x1c946cf837d05e6) (w 0xd041eb80d50836 0xbb40568323007a 0x1304111804081ab 0x122c4ed8e511c52)) (q (w 0x1c7c392803d0682 0x18c136822c8083 0x2b4191877f0bba 0x18e38f85f301aa) (w 0x130438f8f351b2d 0xf41a0839306fa 0x88e39280ad0646 0x8b624d86b918d1))))) (q (q (q (q (w 0x5c010831f0735 0x88c11684d30832 0x2f741be8e6318c2 0x1040318393165a) (w 0xd042f987250e3e 0x8601e80ad0646 0xa0c020c5730539 0x18e06a803d0b22)) (q (w 0x8424580470726 0x95435c84aa8447 0xdf411186230c4e 0xc8c01e83410726) (w 0x88e392871f015a 0x270448d8bd71d79 0xc8c01e840713f2 0x1fea116c0d5015a))) (q (q (w 0x2a743a3424f8446 0x1954176ca89053b 0x27ec47a82f397ae 0xc8c5038a03137e) (w 0x282c17988f6863f 0x15cc2038a131382 0xc2c1918591063e 0xbce06a803d015a)) (q (w 0x1f741dd859111ed 0x2b420389731416 0x335c48c439b81aa 0x6042d68573140e) (w 0x2b8c16185850afe 0x318c023839b1b2a 0xbcc2ee84370892 0x2b4111824f0916)))) (q (q (q (w 0x1c9401080d5007a 0x27a2111c0190e3e 0x1f741dd88f70a86 0x2b420389731416) (w 0x2cfa127c02101aa 0x36540e082770642 0x1fec2478463049e 0x1774631801b03e2)) (q (w 0xc8c01e83410726 0x706111871f015a 0x15cc061817f0459 0x188429c831f04c6) (w 0xf4056830b0d72 0xa0c02340c381aa 0x15fc01c80c31b2a 0x394190839113d2))) (q (q (w 0x2cfc25685430aa6 0x106403e800f08ea 0x354245848f025e 0xdf4111871f0042) (w 0xc8c01e83410382 0x264a061c725015a 0x189c114825518ce 0x7041be80c31e26)) (q (w 0xc8c01e83410446 0x3492061c725015a 0x188c2ee84fb09a6 0x30c5ee84870efe) (w 0x35401e83410e3e 0x159c2e4812a8187 0x335c48d40e5955a 0x78431d8248825f)))))) (q (q (q (q (q (w 0xdf44c08bb50416 0x82403282551002 0x249c31484ab197a 0xd1428284f9008e) (w 0xd0451289d9185e 0x35401e80ad0646 0x5fe24585670e4a 0xdf43fe8cc70415)) (q (w 0x82412a891d069a 0x12ac389872b19ae 0x141427c80470c52 0xc2c1918341068a) (w 0x41c392803d015a 0x122c2b385a7155a 0x7042bf8e8a8383 0x1bcc245856702fe))) (q (q (w 0x27ec3008a0282ff 0x88e0f083d08383 0x8b648c891d121a 0x23e2031c063008d) (w 0x2c5447488f50446 0x1cac01e80ad0616 0x93e6a588f68447 0x2b41118a0b12e6)) (q (w 0x18c10585dd008e 0x84061817f1d16 0x18e0618e8b0b22 0x232c31d8beb1199) (w 0xa0e50589730caa 0x15cc4308c9d0381 0x29820e0c703114e 0x11c14181c11196)))) (q (q (q (w 0x5fc2f680ad0bba 0x154c234869d0042 0x75c4f484bd01f2 0x1dfc06186f300c6) (w 0x70634e871f01aa 0x27e448d85b919ad 0x16b466b822c83af 0x5fc056803d03ae)) (q (w 0x75e02380210186 0x141427c8ecf0c51 0x11240eb80af0306 0x17c3bf85dd086e) (w 0x1c7c06a869d0382 0x18c24384bf0e4a 0x342428f8c328383 0x82c1be8527090e))) (q (q (w 0x2b4191803d0682 0x84061817f0e4a 0x70455b41d780c6 0x74406a806303ae) (w 0x8406a80c302fe 0x11b426b8da080c7 0x35420384950187 0x104023417f80c6)) (q (w 0x35401e80c30b3e 0x1062ee80630042 0x166a0e0c07f09a9 0x11b40e088d1034e) (w 0x1042ee89c1075e 0x5fc3818063007a 0x3b0c01e4041815a 0x70602080ad0646))))) (q (q (q (q (w 0x18c056859f049d 0x25cc0108a0b02fe 0x7060e0820b0082 0x842cf8223008d) (w 0x704105804100c6 0x2b7c03180c302fe 0x2b419183410082 0x194c0fa4021807a)) (q (w 0x22b404e87431386 0x23bc54483bb0f32 0x1c0c18589cb0b32 0x1cac056803d1bf2) (w 0x35401085bf008e 0x23e45338bf88083 0x3bb42ca88510ffa 0x166450e88f501d2))) (q (q (w 0xfcc15083af1bf2 0x842df8703008e 0x306c01e80ad01aa 0x11c02083f30542) (w 0x16fc381803d1bf2 0xf605680d50042 0x37d401e843d0041 0xebc1f740218042)) (q (w 0x1d0c54e8e10807b 0x10607883bb0e06 0x2f7a023c3790075 0x26e4381872b1b0e) (w 0xec4d689b31d9a 0x3c740108bb71906 0x27664189b880c7 0x18e2d380630b7d)))) (q (q (q (w 0x21a4056ca7917f1 0x2f5c1d888fa81ab 0x1c0c010802507e6 0xeec6c3417f8076) (w 0x5fc4e288ef10d2 0x3c74010803b0e06 0x2edc0bfc5bf0e56 0x2ad20e0c0630b4e)) (q (w 0x2aac0ea41d18bbe 0xed403f88e11512 0x1704529892883af 0x13fc12e81f11026) (w 0x12b4255846908da 0x178c38f41f5876a 0xec18581d703ea 0x28cc316865503a2))) (q (q (w 0x74678e89d10042 0x262c0fac58b1885 0x2edc01d830b03ae 0x274448381d1144e) (w 0x18c2df8f1d0382 0x22ec40d8e148383 0x24041f98deb076a 0x18c0e089cb1492)) (q (w 0x18e2df85a71e3a 0x18a0e0cbb70075 0x2e02031c7490b32 0x37e403141d18e56) (w 0x20ac140830280c7 0x358c5378dad0d5e 0x35bc53b88611102 0x2a1c45088a71152)))))))) (q (q (q (q (q (q (w 0x94c2f7870f1196 0x1cac31686550cfa 0x88e2cb840683af 0x12b2116c5ef1b89) (w 0x5e419941f583ea 0x14c462e858b0b2e 0x360c01d41798ee6 0x1864104826506f2)) (q (w 0x1954277885d15fa 0x18b42f787170e02 0x175c255847d0446 0x3c744e880211466) (w 0x13ba127ca490396 0x16fc38086550f7e 0x310c47082df0b1a 0x2924316850d0a66))) (q (q (w 0x5e412780211466 0x11a42368473144e 0x5e678e89d103ea 0x7d61bc80fb13e5) (w 0x41c08b8b251411 0x2b947088222849f 0x3c412781410f62 0xec2cc8907075a)) (q (w 0x21dc0d381cb03ea 0x1f403f807711c2 0x18c2eb817900ca 0x27604e8f1d13a2) (w 0x5e602086551385 0x100c5c688bb14dd 0xfcc4a9424f997a 0x165400d8c4884bb)))) (q (q (q (w 0x3312140cdfb1bf2 0x2d5c488885111d6 0x320c01089b3135a 0x3bb415088f48507) (w 0x2e344a7828307e6 0xebc05088ad1036 0x166478e873f0502 0x7c4281847d0a3a)) (q (w 0xec38185950b16 0x197432d8c568143 0x3c402085b3173e 0x272c477817f0776) (w 0x2844e389bf1342 0x320c08d803b0e06 0x1cac39f80630502 0x13942cc8f1d013a))) (q (q (w 0x2862ca858b03e2 0x26411b830704cd 0x7d424e8bad052a 0x2b4c25e85531b6e) (w 0x84050837915f6 0x6c39f8c831e3a 0x140c244851d0b32 0x2862ca858b03e2)) (q (w 0x26844e5817911dd 0x28608680a082f3 0x4364d981d51191 0x4341858eed063d) (w 0x2c84456881b171a 0x1cfc3818179075e 0x67445e41798e56 0x7d63808b4682ff))))) (q (q (q (q (w 0xa0e4d989ad1356 0x270a14ac17f1579 0xa544e289cb03ea 0x59c6f881070506) (w 0xc645688ba5073a 0x12f40bc803b06f2 0x1d3403f80770aa2 0x8425584a3028a)) (q (w 0x59e00d873f1906 0x15142a688e51105 0x14740b384890142 0x16642ca858b03e2) (w 0x18c140809d1e3a 0xc2c1f98b7880c7 0x2862408e58813b 0x175c1118df900c5))) (q (q (w 0x47c092885680c7 0x11bc77a8e4082cf 0x144c3f341798a52 0x18b43f88a871142) (w 0x17bc387867d0caa 0x7d639585f10e56 0xb5c32c81e51819 0x1c3c71d8b608447)) (q (w 0x22ec3a58d628503 0xa0e33e870f10e2 0x2a9c4bb824f0075 0x841b883770416) (w 0xf3c01d42958e36 0xbce1bb803a8587 0x1cf2183c525078d 0x35dc4a2431f871e)))) (q (q (q (w 0x1c82190c7770372 0xc844868777052a 0xa562cb89811306 0x25a2190c62d09f9) (w 0x34441b8803b0c86 0xcce14a89730e4a 0xa7654483bb0539 0x1c040fa8a791195)) (q (w 0x27a407c804c83eb 0x25a41858b1511d2 0x1c9468883710076 0x1cac1c9897d1c26) (w 0x260c199890d191a 0x25cc2b989710a82 0x7d44ba4333852a 0x25b42b989830666))) (q (q (w 0x25cc010897712f2 0xcce1c9897d052a 0x24321adc35b1031 0x260c33e835b068a) (w 0x15042ce858f18ca 0xe4c4be802112ee 0x23044b4829512e6 0x26043b58b7f0076)) (q (w 0x7740d143338666 0x315a1bbc4030347 0x15cc4b943798cea 0xa561998971052a) (w 0xcce14a857712fd 0x2512051c0a30075 0xe3e2ba897104ea 0xccc4b9829512fe)))))) (w 0xe462bb89728667 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,13245334269153927553118),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(15,2576153255606599785452628997480489),(16,2040039),(17,38387896273750158593155101),(18,38388006967746290789048373),(19,124826276857169123924820030),(21,7674638256168252850309),(25,7674566192526900969608),(26,98967322140813),(27,94001324810660692282327078),(29,1474612),(30,38388006967725399397015572),(32,4612235516959246426141),(34,1693419988264484965),(35,136901614182452),(37,15385147569556574478404),(38,80273342496881),(46,1013416031312355440),(47,1040451373978804359),(48,127008962437301),(49,16711950505),(52,10920940922624901677063),(56,2150079032935904588249800676261892),(65,32702415028987521927355516847590045967915260461060),(70,11363757335096324431892),(74,72845344589573134576918664),(76,515044717463179285298995593348),(77,389300641935207681905832873525591345864708),(78,314471831225602389870454767636),(79,389300641935232441916208542080267184160785),(80,1416251145350903081435342660979653779625672743),(81,846777896961876020),(83,4422080338314117699579800034803847),(86,14130777986341253455932),(88,72846082603469412171366536),(90,999917325649092740),(93,72845418376549429549342860),(94,76473450290564718604460194),(95,38388006967746293205008432),(97,15503909069),(98,52896666541324006669254792),(100,108505778314892924187762710),(105,59487456038678643604649163526769541223),(106,38388006967746293205286972),(110,98966516703367),(111,1139516820878729328),(113,1040455773166428295),(114,571994494771515404431431712902),(115,968374535534575763),(117,38388006981236198748946464),(119,262463238002875734110222065670),(122,11363649242107862032389),(128,10537312308),(132,262463238002884740210099412996),(134,96722920826060015942467638),(140,1396163717401862163),(141,1491011),(150,963857191810539654),(151,554644894855761138465722785845),(153,4503172830366779974592985813885070),(162,15369633990),(164,38388007003775639509983263),(166,11806479219254303727645),(167,8523364144837630902408),(168,940927521831035346569444827156),(169,623979815212817127169307402387),(171,262462633466165444101101944862),(172,3456929961077072290302897287937388094448656406),(173,1697926886896574565),(174,255035295425001063863829135382),(176,1787965339640979460),(179,7932964730244871258176),(181,14429888645),(182,1035950524204638342),(183,9298023796647515365416),(184,37783433323410446352719904),(186,314471832996706020120186093616),(188,1085493418036502697),(189,7637807818416556556438),(191,85771571175457),(197,47189743978921096183509524786616369169),(203,3568263527607189246879915393821370851401130001),(208,11806208975237504278545),(209,2576145823432560032577458410799121),(214,11806353092076122742801),(217,14093884496544902029359),(218,11400619292548458135574),(224,16711491636),(225,1052318249081728129293837852713),(226,7896071240446439505981),(227,13872514559911377379369),(228,1153054011194450085),(229,1351806),(230,14429692037),(231,9298240002969432629444),(232,38388006945207401125904416),(233,2576128490155799620174094440693791),(234,1441214007528095761),(235,2576175539736601699333122248327233),(238,13023973324872827199510),(241,38388006981236198614687776),(244,10773132750418941878276),(245,10773348923201055662084),(248,131956026753228),(250,2576175538829649066693219771400258),(253,8449478085502700003490),(254,911231467998003576728762228781),(256,810742502202318980),(257,1026915284316102788),(258,1031423281989845124),(259,1026919682631049348),(261,16711688304),(263,131951932645510),(267,7727890247903576009709022910128169),(268,262460819745340580137078677510),(269,1135037413527748797),(270,125732897434907099368128553),(273,287236245327359959558202499117),(277,869295341517537332),(278,37783101291044111588532277),(279,37783285587324972227100694),(280,819750800968704134),(281,292187098531873319065309487142),(282,1035923583082487942),(283,1035927981531652230),(286,15385147566807795408932),(287,1711436585663037531),(288,7181353014),(290,131956495745110),(295,38388006967746290117943327),(297,108505778346419773397311553),(299,14429438073),(302,314474553264073912597447180310),(309,1806001728584532012),(311,7932969247040450379935),(313,262460819671553603842240454660),(314,15101255887),(316,37783101291044110716018729),(318,120410952949910),(319,102266259734690),(320,2576138397908276721660621614391334),(321,71784924152387173551641183133406773310),(322,2535603292888878169754539267489812),(323,8458079279276121550873565743300653),(324,117658347823127),(325,21103786617748996635683662992473661471),(328,981900731069595794),(329,108203546837467422882455593),(330,136902151045160),(331,37783101291044111051563044),(334,563009330606391325),(335,72543998803576541917888646),(336,4279937393164946939933),(337,549710363957796167558068674705),(339,1040449724644516002),(340,3800484176835083935785),(341,108203214755541699262930991),(343,14429618245),(344,4686036011203685031977),(346,105016045478050),(347,38388007003754196415979542),(348,139104328728733),(349,38387453520386983515840553),(351,38387674912839417496821815),(352,53337808919304938368753045164637028372),(353,106115556941876),(354,4464643549974282149956),(356,93696104915636158239940630),(357,8043744301370278731862),(359,1711437685778194461),(361,72845455256526777952116878),(369,4612235486722341052457),(373,4685909879624235917343),(374,4612172440176049930269),(375,72845455265533977341075592),(377,136902151184436),(383,103366241058963),(384,123159664599136),(385,14905541226988472623148),(386,16980508878),(387,626470506366829754536063942801),(393,1950128461331210271),(399,138555311210685),(400,13134644792563942072388),(402,1387141674136010772),(407,14130714927699797540944),(408,126035128889807458126962729),(409,12953387048),(418,118211594543263),(419,1396149973036613654),(420,10330316304961767612424),(421,136905371926624),(423,9187442420738211446838),(424,2576175538829575279709225532833823),(425,7708078258235046549356053585633300),(426,15034138745),(429,4685968444011242233887),(436,14094316844857841688631),(443,2576145823432560001039066879672337),(444,275381894428727563850984708452245631397117784807104556),(447,16174268513),(449,1035946123473518759),(451,11437512783995016241174),(453,490930296091484166),(454,13023973340269412933726),(455,123706333405224),(456,123156577591336),(457,16712081601),(458,138555311210687),(459,105015844151461),(460,6004187518583481351833409825325064),(464,13960249479),(479,314473646274736963220564008998),(480,307041168527758110209454997532),(481,596755108134178589692453453983),(482,869298643609600157),(484,851279847053607069),(485,1139514621721690274),(489,38388006967746293205008422),(490,1040449725516734599),(492,6789217068525882196125),(495,1445724208050896956),(496,292173496529775496914872295446),(497,4686035992508765700127),(498,1265580218794811412),(501,127008761110663),(506,1157564208629153856),(511,1134993975838253151),(515,138555176222816),(516,7748667831708851914846762539794462),(517,532377692803725957057456037941),(518,869299742987010207),(521,4612208498110932295712),(526,105015575683230),(528,11363649245956354228265),(531,96718677764131257546350633),(535,2576123542324171682469133957726216),(536,16711606324),(538,11437445230550093045801),(540,1153045214363517088),(541,63140905975324751721832615431750762542),(546,77380144655275139454468148),(551,16711950460),(552,8523265057949247488175),(553,5192774759006483017719016221106277),(554,633901773564405265466955940000),(555,564558692109422070631152033820),(557,13208440776058102145091),(559,224307217989731),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,124804368744580),(565,32039854985043497856811012),(573,84672462872628),(577,1468220762757849094),(585,14430011413),(587,1026874047126208553),(588,1035945575865442438),(595,76171182113334439884259496),(599,15237582613718174720022),(600,314470925933374897526839713823),(601,15053020595190753755202),(603,923326993851793540),(606,932334193106534532),(609,986377388634980484),(610,108203399286036679835312166),(611,8302016736099391078512),(613,1135039062862479556),(616,4169419059958408093725),(617,127008761315463),(620,7748791630851859145610763730280496),(621,314474553079768606944965091376),(622,7895764957184844603445),(624,38388006967746293205024816),(625,138554573168781),(628,114852565098911131977130029),(633,10920981455571303825425),(634,572025880273813564),(644,932353987671367816),(653,13959757895),(662,1121500773102297223),(663,132506520838351),(669,532374063406788922307737296951),(671,1787978535861379090),(687,108202919607636519708975187),(688,107599010140683813456879657),(696,262463237744594295481530769412),(705,1769950940997263366),(707,1017936126030790834),(735,138555177050236),(742,596759037696553210093279445139),(743,123160269340830),(745,13208364209366676987945),(748,11363757363134139375652),(752,1724914395572043808),(755,15369142419),(760,14093884496543895789647),(762,15436906723),(763,11806479192864413949969),(764,16980582641),(769,107599010140684363212816420),(773,1062975420302393508),(789,9298240004069145493700),(800,100615985537171),(801,4686035998005652791327),(805,14093884494345342033979),(806,13577312605488242360365),(807,93998668456996079970009126),(811,139103724535895),(817,13154820243),(826,111225344864159682825822285),(828,1135037413527748780),(831,11363757328498919055401),(833,963856087936049173),(834,115457101795695841719476255),(837,9298240002968425955524),(842,1080995317578129614),(843,131957436235950),(845,131407076245678),(854,11806479210458210877493),(859,711654507393851420),(874,13872496543863466238055),(877,108207052178212438181470291),(882,314470925933374893678213390389),(884,287221736446443472858439221268),(888,138003139313814),(901,126458199482487),(919,1711436585662644283),(926,138555311210682),(931,208915598770236),(934,13960265861),(940,933476007856036355417794060308),(945,38387453479834795660148768),(950,4686036011203685048382),(961,19948751844240868136501252),(962,1396185707164516383),(963,1751958533056086060),(966,14942159966418610831366),(967,1842008532686258180),(969,15385147571202888736788),(971,3514653),(972,3547445),(973,314474553374993101358751350844),(975,13909408048608418078797),(976,1135044011402985664),(977,3318029),(978,38388006895676051696123935),(981,127008023117960),(985,3449113),(986,3514649),(987,3547417),(988,1085498366040055973),(989,3318043),(990,8191322758107861598354),(992,3547421),(993,38387564200851427920691238),(994,3514655),(995,3547423),(997,3252517),(998,1008926177124515936),(999,11806425149670160670752),(1000,419247152002633912475140212972383449022470),(1005,123709488029855),(1006,4612194980714644938793),(1007,3547433),(1008,1769972931565568044),(1009,277330608654923736974124138512),(1010,1783483730447679532),(1012,1819512527466643500),(1013,1842030525603495980),(1016,1711436586065731685),(1017,77682671352606235182931997),(1020,115154169283443240294711316),(1023,33249260523575288963399721),(1026,8412724196295184293984),(1027,208915598835819),(1031,93091014645392451370721300),(1037,3547457),(1038,3252549),(1039,13208440776058035019846),(1040,138554371768492),(1041,4686036011203080994878),(1042,1126026365982359730),(1044,3252569),(1045,3318087),(1046,2150158270771006118243477641109550),(1047,122408425186410819356295234),(1048,126035018231867610875183154),(1050,127243944051482240049889330),(1051,15532901661179784798246),(1052,127008492937426),(1054,3318105),(1055,11474446838078146199614),(1056,2810177),(1060,756685010740740136),(1061,2150173131189928875084353894891550),(1063,7261894955399589720474234959290400),(1064,1135039062862299284),(1066,3514721),(1067,864771401797632064),(1069,1134987379439861884),(1071,3416421),(1072,3449189),(1073,3481957),(1074,2924825),(1076,14093884498193834369118),(1078,124259512238227),(1079,3481959),(1081,114362498031749),(1082,2941237),(1083,80273342496894),(1084,122609439654024),(1087,11363649248705133256724),(1088,3481969),(1089,131951194325124),(1091,124826092412252981700476978),(1092,963850593599782998),(1093,819735405523927094),(1095,1008886589873487968),(1098,314474553374993096960435986461),(1099,8523364137141049639047),(1102,657604719426961424),(1103,38388006967746293204910118),(1109,1927609364018274324),(1111,76473450290564718738555040),(1112,1004416529646256264),(1114,1080969473349263401),(1119,86871082803233),(1120,139104932602039),(1121,299617157098853693286259228704),(1122,756683909819277361),(1125,1711437685778686053),(1131,8228180210862131421317),(1132,7464521013068716198425680304275521),(1138,114362364010629),(1151,1085494518890488004),(1157,968363538605678655),(1163,711649014467035166),(1168,1062975421309206734),(1173,4464580473187998277652),(1175,2576165636820861038088427181686846),(1176,120409678053511),(1177,37783433390982034291671069),(1179,4685968444011913281567),(1181,2150190453584401461496005454520324),(1182,3991994022093203360272890240274414771796033580),(1183,1134992872366907445),(1184,314473344264642967556929617951),(1189,1080987620258488526),(1190,38388006990259340922232861),(1191,1441221704109490207),(1193,309520675531379683284700364822),(1194,2576175541247943486333639845535838),(1195,1116968032187777040),(1197,1945624866401976380),(1199,9150242661430939549736),(1201,118210788761747),(1203,886400735609443500039457857577),(1218,118210654445701),(1219,8449559153044570308745),(1220,886458763716739102561779728391),(1223,6490886104587260233808294204416029),(1226,132504910069896),(1227,762635748446321472065432363028),(1228,5192923331761462150471321870934178),(1229,869298643609600052),(1231,633898146381262183639578845353),(1234,132506520920200),(1240,139104864895072),(1246,1117012568181407864),(1252,519972560543226244764445460867938014035999),(1260,120410953367750),(1262,11806488226453558583313),(1263,139104396026004),(1264,7932901679850289528979),(1265,421971238626495623837783361260723659489286),(1266,1085493967792218277),(1267,38388006967745192753815583),(1268,14094147717),(1269,139101174472756),(1271,1116972980930379896),(1274,38388006751549868504162336),(1275,74960485212607560323203220),(1280,14610330271413866733609),(1288,1139543212245418148),(1295,11363433064927097757716),(1300,111225787599531549271654441),(1301,108202919607636518030991401),(1306,3800484172986658922518),(1307,1139548710609133764),(1311,9298240002969432588484),(1320,38388006751547119590703133),(1322,8265145765950376886422),(1323,77380550699847784177729740),(1324,828761848849604741),(1325,855785096552554646),(1326,14093884498194169839678),(1327,14093884498192558907423),(1329,3383607),(1330,14093884498192760234015),(1331,3416445),(1332,1715924790650994720),(1333,16778936483),(1335,14093884498193834369086),(1336,945879886451055134942964211734),(1337,132506520928461),(1338,11437512784544503603222),(1339,3383679),(1340,3137917),(1341,38388006981248293578178591),(1342,6936791021115222950025),(1343,123709488226454),(1344,572025875709853725),(1345,14094344325),(1346,124826276857168573564903465),(1348,1387177408264028189),(1349,1387154319325175837),(1350,1157562001754161216),(1351,108203214782563847118823494),(1353,9150310206077084893214),(1354,3121473),(1355,120410952949907),(1356,140754200043689),(1358,3121461),(1359,136904298733752),(1362,2548021),(1364,176480005750844),(1366,127008023134358),(1367,122060220391559),(1371,138553499181212),(1372,8486529217774857560160),(1373,9150454357554480742416),(1376,14056927926662725967904),(1377,11363739315200122454036),(1378,2393604140929220610521119093997616),(1379,7674638256169058181253),(1380,38388007008281436214435871),(1381,38385793097219529056239648),(1382,262470492037476332793191841836),(1383,35365138975855109248172054),(1384,103366442524819),(1385,896315842521899142),(1387,968383332164452484),(1388,299617157098853693286393544736),(1389,13134545706772720951337),(1390,16643973207),(1392,13758939272),(1394,3416373),(1395,16174915720),(1396,9334881264245931221125),(1398,4686035992508765798431),(1399,1724914395571945504),(1400,279804976653788186213557207060),(1401,136354543026296),(1403,16980230240),(1404,100059920719903),(1406,3383655),(1409,257522057164172478927826354196),(1410,8892402623948336406704),(1412,124825944802264998271008838),(1413,314474553079777614144353992736),(1414,36572293687334791498874900),(1415,101166009729078),(1416,8892199939422498898056),(1417,8301967182756440096913),(1418,563017027187785757),(1419,1720444884026351671),(1420,1391681012522451004),(1421,37783433390961692521037844),(1422,96721961162979187773333536),(1423,14430011540),(1424,1711437685778710588),(1426,14899929238),(1427,138555311251631),(1428,14430118095),(1429,4686035980413466746918),(1431,38385793119740276106379296),(1432,131957436063921),(1433,1139516821281816738),(1434,257511175503508768520681955336),(1435,33854018585804027250196524),(1436,15369781412),(1437,1391682112235405372),(1438,828762948898046100),(1440,299617157098853683939135225864),(1444,314474553190503136026113646672),(1445,131406069620886),(1446,1878069772278464572),(1450,31133566403653505653219348),(1451,623990695655919133978085867574),(1452,15385147574505182167100),(1453,1121496924677243028),(1454,11806488200064608370720),(1455,11437512784544503603238),(1457,981902929958592674),(1458,114362363814021),(1459,14094442945647475408958),(1460,89464348029142593159110694),(1462,15385147562956551528489),(1465,11363937525265001259058),(1466,309521886338974364513270726688),(1467,1139528916916560034),(1468,287221736446443471758726266900),(1469,123709689569415),(1472,37783433354935644281241632),(1473,9298240004069145542852),(1474,127008492970199),(1475,137454121574547),(1476,14020088513050675093573),(1477,846777897297813668),(1478,3547447),(1479,1153054009650970799),(1481,38385793119740276307787798),(1482,113945944534689999508381741),(1484,623979815286658158755778363540),(1485,7932969247590541836447),(1488,122060220211335),(1489,1121499673590669445),(1490,828761849185280148),(1491,38387564200851425773150249),(1492,1121499673590669476),(1493,1121500773102297238),(1494,1135012671898640540),(1495,1711436585662898236),(1497,1720444882952634419),(1498,3481897),(1500,125909249327237),(1501,38388006751549868504039456),(1502,67102393472023290514137230),(1504,58337423119986236008480930),(1505,7010591510957521100935),(1507,8191075032088595030158),(1509,14020088513050473570349),(1512,1441220604597764125),(1513,14093884498192089227295),(1514,139103120842914),(1516,1153054011731583152),(1517,68009752068149049088393352),(1519,14093884496544566927454),(1520,2150128559605231334346751075393563),(1521,3137895),(1522,314473646274736963223181254703),(1523,127008962560166),(1527,123709756727494),(1529,118210789040275),(1530,14430027926),(1531,9150553435095270719608),(1532,14020097521898996146236),(1533,1396180759832092691),(1534,136905372737720),(1535,1040449725516660871),(1536,76473450452700903064961188),(1538,172884213875445638383925584918761343156265),(1540,14093884498192089145375),(1542,287236245327382478658266857508),(1543,7748766872050815147554488925798470),(1544,14093884491596093415511),(1545,11437553318590417379350),(1546,1711436585125814325),(1547,1117018059497611305),(1548,38388006850631808615448607),(1550,8523251547150365376687),(1551,869298094457921700),(1553,2576128491667288936085707345477676),(1554,9445872513900143747260),(1557,314474553190503138225203839024),(1558,1031448570488758405),(1562,131955824656480),(1564,1080989266169765993),(1565,1391629878520086536),(1566,16913490106),(1567,421967749342159459622661963987299036446724),(1568,93091567993669817861308421),(1570,14093884496542821785631),(1571,8781650092015765151889),(1573,8449437547608159715461),(1574,828762948898250902),(1575,108203214782563847118823462),(1577,16711688244),(1578,828762948898177174),(1579,2576128490155799620174094440783916),(1580,117659019255848),(1581,6198813155830516449320),(1583,6494006103054195196039),(1585,16107708528),(1586,981897982156013608),(1589,11437553347727475490847),(1590,14093884498194169970750),(1591,1085494518889906311),(1592,9297978754048064987190),(1593,9298194926832661831741),(1595,77380144848943670346965168),(1596,4612140917726900461600),(1597,14093884498192089202719),(1598,8449559153044570308740),(1600,14093884496544566927422),(1601,16711606441),(1602,132506252247176),(1603,14020097521899197177909),(1604,108205022599511867673821254),(1605,936862535100989575),(1606,118211594150023),(1607,14905446628856040955950),(1608,1139528915506970783),(1609,58337607596435821894566047),(1610,139104865599608),(1612,9150589481488032718968),(1613,9335169512214403211384),(1614,8412679160296561352741),(1615,869299193969549462),(1617,963860487056687190),(1619,13825712261),(1620,11437512784544503578655),(1622,1711436585662636061),(1623,9150553421901131186296),(1624,968389381894627487),(1625,15369273492),(1626,869298094457921684),(1627,16979574812),(1628,9150584977886995742750),(1629,115461233888888550155075646),(1630,1396185707164639263),(1631,107598678058758090038738980),(1632,9298127387684947132540),(1633,1396146124343336982),(1636,1080985970789310621),(1637,9335083945472898498722),(1638,117660965437526),(1640,178126320082948),(1641,107598678076773038438522948),(1643,4686035996356385349663),(1646,11806488233050628382752),(1648,108312969494662),(1649,6420241645857945133211),(1650,38388007003783337568206952),(1651,7121262956101197283358),(1652,136355548889175),(1653,118207567093831),(1655,136902150701110),(1657,4686022490505305563183),(1658,9298167939327006572692),(1659,860288145685758111),(1660,114363102429319),(1661,981897982155915292),(1663,981902380337037398),(1666,614081130122138649675026276472),(1667,139104932602040),(1668,132506654990502),(1669,122060220588179),(1670,74961592138865116760277112),(1671,122060220809351),(1673,118211594346631),(1674,11363649242107862130708),(1675,9150553435095270621214),(1676,14093884496544365289527),(1677,115462479855749),(1678,74961333834901890245099640),(1679,15369691157),(1681,11843381719552337100862),(1684,37783433336941040001228877),(1685,38388006981236198748717085),(1686,1117025213370474616),(1687,14093884498194169970782),(1689,14094540948),(1690,1080964527896445060),(1691,15503966423),(1692,106115288719412),(1693,1080982120351064196),(1694,123160269275294),(1696,15237582630764162039870),(1697,8228216242957416915008),(1699,1400637077774827528),(1700,11363649248705133297709),(1701,4612194980714175078429),(1702,869299743725289634),(1704,933445177517486532621052477519),(1705,108202698242201285109932073),(1707,38388006981236198278955037),(1713,7261909810680282510471119617310798),(1714,136352327540800),(1716,8855446084306689687696),(1717,8191336271656999207062),(1718,292173496529775496914805170198),(1721,8191075032088662097983),(1724,108206203191135883687157858),(1725,139104932864184),(1726,1711471770639220852),(1730,8855464099249048592480),(1734,14093884491596093440062),(1736,8264965591174996852832),(1740,815243901531111464),(1742,69520245219352135872135336),(1745,114362497958021),(1747,1153054011597529264),(1748,38388006981236198614499359),(1749,118210789040263),(1750,107598678099293235598630948),(1751,1441221704109391903),(1753,4612194980714980483113),(1754,314474552489265612859512143894),(1755,7268863942938726662278),(1756,123160269267102),(1757,968375087236694163),(1759,111225344864159681416273961),(1760,9445818463005819134127),(1761,860288146021327007),(1763,9150409306713055330424),(1764,15369650324),(1765,1873563973359403112),(1766,1080990919329956006),(1767,1076486769141743812),(1768,55314223014629288371585052),(1771,15504023716),(1772,15839568036),(1773,2924853),(1774,118211594543254),(1775,2474746160557239841457292339200020),(1776,475426708082689692630238068884),(1777,68006726495841548491038761),(1778,292173496603584993957834391574),(1781,14093884498192558989367),(1782,115759001155155279460712518),(1783,1396180210076278806),(1785,125909249466501),(1786,16711950529),(1788,16712081633),(1789,14899929286),(1790,999917328669073543),(1791,14899929223),(1792,2393557084698662332589892580884502),(1793,981889732597473426),(1794,1035945575193837702),(1795,139104327958556),(1796,9150598493085333971064),(1797,1139542654636695573),(1798,13245334237813953413158),(1800,11363757332347545362452),(1801,15369691284),(1802,1441187619047702557),(1803,1441220604597878813),(1804,11363757365882650009629),(1805,77380144848943670346776751),(1806,1441187618913443871),(1807,1035937327917416615),(1808,15503909014),(1810,11437445230550092947487),(1815,15348222528170928521238),(1816,111225344864161882049978405),(1817,309519165997544756919495245870),(1818,89767096033440752204529702),(1819,14093884494345342009395),(1820,886403455877045606638934573094),(1822,819742003734659205),(1823,108203030288100962167349295),(1824,132506520756388),(1825,1031438677770051719),(1826,7932987261437885997188),(1827,14094316844858177626215),(1828,126036604642849102045700197),(1830,126456051982423),(1831,13245334264205454065726),(1832,130857387729111),(1834,7637744768021773295752),(1837,77380144848951916751347888),(1839,1153054011261837488),(1843,1040457420286337199),(1845,2576153250165031468994611160285204),(1848,15237582629114894729310),(1850,314470925933343350887830331423),(1852,21104029996757999467943174895263260718),(1853,14093884498194371297374),(1854,111225861422538290866479152),(1855,1052282282689999326292407148585),(1857,1117019159478968419),(1858,8486511172590022500448),(1859,8855446054064213532768),(1861,124809201172684),(1863,51177428023221085793878941840464576518),(1864,136354542321692),(1866,139104864895063),(1867,139103254085660),(1869,139102046715944),(1870,140754200043703),(1871,136897519943744),(1872,101167352012950),(1875,10330604571072852557832),(1876,136354475212887),(1879,419248979691214774351046960173838067990534),(1880,11363716799951167463444),(1881,123708212650120),(1882,1387177408263913501),(1884,11474446838078146068542),(1890,93696437024583479422476329),(1896,132505044304008),(1899,810733704968315012),(1900,107603142224867123278454820),(1901,1008926177124458592),(1902,4543700508048247943509575008264255),(1903,8523251547150365376647),(1904,1008892084880941089),(1905,981899629007347752),(1907,127007485730952),(1909,1876131),(1910,11437553330685716389941),(1912,132505782591621),(1913,13208949690512576405571),(1915,1157564208629350464),(1916,277330607474187983474303238160),(1917,819747495520755752),(1918,13758783636),(1919,4685909879623765975069),(1920,4686035998006323879967),(1922,136904298733751),(1924,16711688375),(1925,314474553079777614144354091049),(1927,1441187618913329169),(1932,4686036011203483729982),(1936,314474553264290111771061764137),(1937,1139516820946182196),(1939,14362329209),(1940,1116972980930379873),(1941,38387564200849226951163935),(1942,123709756727446),(1945,38388006967746293205090369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f21cdc11f0ad9 0x316a1d8c6591c62 0x258c42443c781fe 0xf3e2a08d331a36) (w 0xf46439857f1dc5 0x11444884af1305 0x1c3470989751872 0xf5e199896b0d3a)) (q (w 0x12942bb8b7b12e5 0x22c463243ef80ae 0xfbc42483cf005a 0x15042b38b1f12c6) (w 0xf5c4b443cf97ea 0xf3c23a8e450aa2 0x159c2d3892d0afe 0xf3e5fa81070a82))) (q (q (w 0x3a6c41384e50905 0x232c1d889810fc2 0x15c6cc43b192f2 0x25d42398e130952) (w 0x85430882bf0762 0xd1c6f780530c26 0x21ec01d88bb171a 0x14ec6c688a110ba)) (q (w 0x25ac1f984af0816 0x37ec2d385410aaa 0x1c3c1998bf5020e 0x844bb89830cfa) (w 0xafe23e83cf12fe 0x64c1fc88c50ec5 0x49c69d890d07a2 0x37ec2d38bf512d6)))) (q (q (q (w 0x260c33e869d0666 0xf3c4bf802112ee 0xccc15f89688667 0xebc08042bf88fa) (w 0xcce4b5873f02de 0x1ebc3648a771975 0x1c0c1d7895a8763 0x20921e7c29512d6)) (q (w 0xe0c13b8e410e7a 0xca40ec830906ce 0xf9c1e78799064a 0x49c59285a71cd6) (w 0x12e4010809d12d2 0x3c044868703075e 0xa544b589811306 0x6ac2a08d3301d2))) (q (q (w 0x212213bc29512d6 0x11b40b58c8d0cc6 0x5ba1c1c03b0a82 0x22ec40d894f0b3e) (w 0x24341fc85b114ba 0x844bb89830e1e 0xe0c14a896b1302 0x29dc204427784ee)) (q (w 0x203439688a1162a 0x9ac5f08acd0e8e 0xe2416886ab0d4e 0x6ac20986ad085a) (w 0x1e4a135c50f0e06 0x9ac2ed43838e06 0x22c00e80b50b4e 0xe2416887e90f46))))) (q (q (q (q (w 0x204c35681d5085a 0x21540b1815f0706 0x22ac20988e90f2e 0x25e44b687030b3e) (w 0xccc07484c9125a 0x25ac0d585411a66 0x14b477d408b852a 0xa544b5842907ce)) (q (w 0x29dc434898284d7 0x2d42d3826b1022 0x22c01d81031b32 0x150469983330356) (w 0x2604496827712fa 0xa544b5802112ee 0x3504408408b98b2 0x24344a783f904d7))) (q (q (w 0x37742d38c650b92 0x150414a896b164a 0x9de01089770e1e 0x253c1fc85b104d5) (w 0x25a412e803a84d7 0x243409281271b32 0x1c3c13b810704d6 0x25ac0d5802112ee)) (q (w 0x26044c182950666 0x2eac01d426b8116 0x9ae1358c5884ef 0xcce14a81ab12d5) (w 0xe262bf85cb18c9 0x21245b180e110d9 0x24b45928dff1bf6 0x21241ce85cc879f)))) (q (q (q (w 0x3c0402b80eb0076 0x2ca428284ab07f2 0x31945b1890d1bba 0x25f41e7857f0712) (w 0x25d42fa870103ae 0x2c7c4c18e1308ea 0x25e42aa83330a82 0x844bb8981125a)) (q (w 0x9ac045829512d6 0x75e18c803a8117 0x2de2135cba30075 0xeb449981a50dc6) (w 0x7e401d41a58e06 0x7b60f6803a83f3 0xea18cc3370075 0x296401d43338676))) (q (q (w 0xcee52d803a866f 0xea19cc3390075 0xf3401d436d86da 0xcf619e803a8713) (w 0x41219fc33f0075 0x3f401d41058646 0x3de07b803a81fb 0xea07dc0fb0075)) (q (w 0xcd401d41038206 0xdd61ba803a866b 0xea0f9c1f30075 0xdac01d43cd94fa) (w 0xc5618a803a86d7 0xea18bc3170075 0xc8c1be41ff83fe 0x806191820086fb)))))) (q (q (q (q (q (w 0xea103c323040d 0xf6c01d43cf87ba 0xf5e5c5803a87a3 0xea1edcba90075) (w 0xf2401d43dd95d2 0xfbe5ad803a8793 0xea204cba50075 0xf2c01d44199732)) (q (w 0x106e626803a8797 0xea21ecc4b0075 0x307c01d4449993e 0x11e64fb803a88bb) (w 0xea241ccb50075 0x324c01d44959506 0x12ee6cc803a8937 0xea1ecc3d90075))) (q (q (w 0x36dc01d44c18a5a 0x13561918c7c8993 0xea0b5c16b0075 0x2cf401d44ef95a6) (w 0x143e6f0803a89fb 0x195a289cdf30075 0x56401d45178646 0xf0e1e1803a82b3)) (q (w 0xea291c3231dad 0x2b4401d45278cc6 0xd619180348a5b 0xea030c0610075) (w 0xa7c01d41fb83f6 0x14e61918930853f 0xea06ec32301b9 0x315401d453b9782)))) (q (q (q (w 0x129e19184a68a8f 0xea2a5c323130d 0xbfc01d445588aa 0xee05e803a85ff) (w 0x358a05ec3230409 0x74a102c5ef0cfa 0x13620e9c5bb0b6a 0x2264440889114ee)) (q (w 0x48c08e88888647 0x153654488f489b3 0x16062c8859f03e1 0x16742cf854d140d) (w 0x345430689fa8a9b 0xc940ec87550616 0x34544fd8473073a 0x107c1a7830b0d06))) (q (q (w 0x16361bd897105e6 0xc2c1a68ec50ae1 0x1a0c68a8ccc8ae3 0xbcc20f834f0616) (w 0x18222cdc37b12e2 0x18d433e86170bda 0x1c5c0ec8c011406 0x25c420f834f0422)) (q (w 0x21bc01089fd06f6 0x18d471c45ad9002 0x16b4195820b0da6 0x844fe82110e2e) (w 0xd3c1858d1513f6 0xdec4b882f3083e 0x9222d6c80110de 0x170631a867d1c6a))))) (q (q (q (q (w 0x280c60081c90401 0x1b419586d30b82 0x84438b801d03be 0x28243b5802113fa) (w 0xd3c1858d1513f6 0xdec4b882f3083e 0x170e51b8c248393 0x27fc1d285ad0ae1)) (q (w 0x27f4108871713a6 0xd3c5048a1f0042 0xdec4b882f3083e 0x2c5c2b845ad8392) (w 0x21c44378b8d116e 0x16b419486d30c2e 0x170c50186350cfa 0x16342cd8a090392))) (q (q (w 0x1a0c50f8d1513f6 0xc2c4e989ff11ea 0xd3c108871705e6 0x27f41bd8971083e) (w 0x15c20e4c76b0042 0x91c12482d500da 0x166e1fd89e28b1b 0x2b940e4c5a10391)) (q (w 0x18d42c645ad8ffa 0x7243fa8bb50416 0xfec085811313c6 0x28242d68b5f069a) (w 0xbcc18589d313fe 0x107c1a782110e2e 0x844fe837b12e2 0x30fc1fd8a088393)))) (q (q (q (w 0x92416a82cd00da 0x27fc1058635048e 0x2d7c3fa8bb513a6 0x1fbc531834d0216) (w 0x84438b82f30616 0x844fe837b12e2 0x2822123c41f069e 0x27fc4e98b5f0b36)) (q (w 0xd340858113048e 0x1c5c18587ef14c6 0x27f41bd89710422 0xbcc20f834f0042) (w 0x28fc2f686168227 0x11cc504854d0cfa 0xc2c1a6880110de 0xd3c108871705e6))) (q (q (w 0x1a7408981c9083e 0x844fe820b0c6a 0x2142123c37b12e2 0x16042a6817b02ca) (w 0x82c34e871f086e 0x91c14481b1020e 0x281c0898a8911ea 0xd3c179830b0392)) (q (w 0x2dcc6e4417b883e 0x3cc62042899672 0x1ffc0bd89fa85ab 0x58450087e50d02) (w 0x82c33f89d313fe 0x25c416a802113fa 0x281c38185d906f6 0xbcc18581130392))))))) (q (q (q (q (q (q (w 0x27ea089c41f069e 0x27f40898a35048e 0x107c1a782f30042 0x3272089c37b12e2) (w 0xbcc1bd811302f6 0x2d7c1fd85708227 0x2c520bdc1df03b6 0x44c39141c98e56)) (q (w 0x8541688aca848f 0xe140d9882c869f 0x1e6c6a886af047e 0x2264440889314ce) (w 0x1e7c4488a771e32 0x1cac37d87070e3a 0xff4202843a847f 0xe162da85bb1096))) (q (q (w 0x113c1fec5971495 0x1d443989ee8877 0x15c63458dc88a9b 0x16363e783831025) (w 0xe0a2cdcddb1d69 0x252a2d6c73f02de 0xb040ea451d8a3a 0xb061d781a705be)) (q (w 0x13bc14f86f31b91 0x149c25184ad00b6 0x138e271860a853f 0x7fc081803f0aa6) (w 0x131201fc52713de 0x79414b44c58db2 0x15cc50245c38772 0x176658c8e108b9b)))) (q (q (q (w 0xf2c3a982e9171d 0x12ac4af81d7079a 0x255a174c97f12ba 0xba452284ab0346) (w 0x68e0878403092e 0xedc021809b0f05 0x3d4194814102ee 0x1ed43e28d150087)) (q (w 0x1ff4401814315ca 0x1c140788cbd1c02 0x154c23a81a30616 0x43c2d28b6309f2) (w 0x24946dc8d3d0806 0x15044ae89ed1472 0x175c389857f0b4e 0x384c5118903033e))) (q (q (w 0x34cc64c409b940a 0x26e50285410136 0x1e6445682cf1499 0x68e18580f59512) (w 0x1294174c05717e9 0x3ec0b589ef091a 0x167426b8a4b0346 0x38920d1c551140a)) (q (w 0x50451787af14c6 0x12f44af80571c42 0xf36032810f12ba 0xf3407d8d471979) (w 0x100c0878065005a 0x293449284f9094a 0x68c64c89bd16c6 0x28144ae80e90aa2))))) (q (q (q (q (w 0x29320d1c19f0afe 0x26e48181a30136 0xf362bf84d71379 0x2eea2a8ca69059d) (w 0x299c1a945dd8422 0xbb21a9c70315ca 0x2392176c3ad0dc6 0x1a740f845e388ea)) (q (w 0xe0c44944c7898e 0x17ee07883bb0e3a 0xc2c65e8aa51511 0x181e63189ca8c03) (w 0x162c2ca8275098d 0x32b4014827284eb 0x1954533823d0096 0x14fc42685bc84e7))) (q (q (w 0x29dc443875f0afa 0x15f613a89a6898f 0x27022dec9471921 0x1c1c342460b84ea) (w 0x304c1c383c08c23 0x1c4c40d8b8d0852 0xeb46f243c187e6 0xebc26e46138616)) (q (w 0x99c1bd89bf09bb 0x2a644df461f858e 0x82a310c3ad0fe6 0x79c58189bf0c5a) (w 0x27ec23483af0bde 0x16846e48553140e 0x151431088f501f2 0x187c03b888901e6)))) (q (q (q (w 0xc2c01089fd003a 0x27ea00ecc83134e 0x76461f8cb31a92 0x27419380e901e6) (w 0x19f4640864b0da2 0x2cbc10a89d313fe 0x1c5c1858de50216 0x29dc531802113fa)) (q (w 0x10a44098ae51022 0x373c3dc410b87e6 0x3c3c50188cf0a6a 0xc9457288130f9e) (w 0x8564b881d90402 0x11f411d82430c31 0x28240a283250e1e 0x22b435e842d0f32))) (q (q (w 0x3054501881310d6 0x1d44503858d0706 0x2ce430685ed0ca6 0x1374239802113fa) (w 0x8ec01c82148477 0x1c7c4b8802101d2 0x381210ac47309ba 0x2f46598009005e)) (q (w 0x8562398021042a 0x147c193c4890289 0x1d4426f801510a2 0x7fc38f86051112) (w 0x372465986f30a86 0x2c720ffc4730a4e 0x1d4450381c51552 0x269c306871f0ca6)))))) (q (q (q (q (q (w 0x674392836d066a 0x107c0ff810111ea 0x16644fc41ff88e6 0x187e0ce81ab11ea) (w 0x265a11dc71f0476 0x22b44b887991906 0x26fc26e8c150476 0x194c3a88a070226)) (q (w 0x11cc306871f0e4a 0x14e426b82ca8477 0x96c70284ad0952 0x23d2165c7250042) (w 0x187c10a46218b32 0x44c4df82cb8596 0x3a411d84730e4a 0x8ec1658cb28477))) (q (q (w 0x11cc3928113137e 0x1c9408989bf03fe 0x8ee1f98ba683ff 0x13742d0868315e1) (w 0x13761088b2a8597 0x12b20c7c18f0f49 0x2b4537461f9de2 0x1b8c70684c4815b)) (q (w 0x1312311c3f3077e 0x189640083bf10de 0xefe10883f3077d 0x10d610886250869) (w 0x17f4561838b197d 0xe2e2f7862f0dfa 0x18962bb853113f1 0x16921e1c1b90785)))) (q (q (q (w 0xeec1c1462789ae 0x19462908c8a8c8f 0x169474586651241 0x19660ff8a048caf) (w 0x270450c81e31351 0x320c38183bb0336 0x285c47b88d10726 0x14c432c8573142a)) (q (w 0x148c2b683550a6a 0x163c6e4802d0102 0x147c32b85430afe 0x128c26b85310a6a) (w 0x195a1c9c4730952 0x14be297859d0b1e 0x2462331c5970601 0x10a41f38109030a))) (q (q (w 0x267a084c9d313fe 0x4244df81858ef2 0x5040b18087010a 0x179c06d80d90336) (w 0x178c03f8463119e 0x224c38e863712e2 0x27f43da87971026 0x140c45583830e16)) (q (w 0x33fc1dd88ff09fe 0x3bac34188f5140e 0x162c29886ff08e6 0x202042c9a500ca) (w 0x152c0de8dc9005a 0x11cc0b681850bd6 0x21e3bc89a50a62 0x3062f580c10d95))))) (q (q (q (q (w 0x15dc33185750109 0x2161c983550b2a 0x1f4016854b1b91 0x34bc50c410988e6) (w 0x6162d386c70cf6 0xa341aac2590401 0x3ad43f78a77030a 0x169472084df03b2)) (q (w 0x4242918b250afe 0x14bc50b8e13093e 0x122c506870911ee 0x15dc04282750726) (w 0x384c06c8b24830b 0x9a41ac826289bf 0x22540208e851352 0x194c35f8a190e56))) (q (q (w 0x130c01c860d164a 0x12b4313857f09be 0x23dc5068709030a 0x9d4245852f142e) (w 0x3bac2bb80851c26 0x26d2042c39308e6 0x154402085b11a2e 0x240c526819f0e56)) (q (w 0x1af438f8a4b142a 0x18342868b250ca6 0x11cc0168039095a 0x15a20c2c2751c26) (w 0x150470981850a46 0x39040ec8a80830b 0x15fc2d28e410396 0x8021acc2750a5e)))) (q (q (q (w 0x390439289e502f2 0x292c1ac890282f3 0x3904256802f02f2 0x6142bf85a50c4e) (w 0x11cc13a848b0a5e 0x30520bcc0850726 0x1e6436388ad0ca6 0x27341008eb504b2)) (q (w 0x2adc28080870f72 0x381424c849f0212 0x240c0bc839308e6 0x6160428a4b03b2) (w 0x6142438af31d51 0x5e40428a050726 0x1ee41aa86c6830b 0x34b401c85011c0a))) (q (q (w 0x277c3328c950a2e 0xe4c23981850b1e 0xe60bc8085140a 0x194c16381d11499) (w 0x22cc6228924830b 0xe0c1768a4d02fa 0x7461dd80f10bd2 0x6740e881850d95)) (q (w 0x21c29180db139a 0x2adc2808dc908c6 0x194c24f81090a06 0x5b424c8a4b0de6) (w 0x284459c860d1c0a 0x240c50280391bae 0x2141c984731dd6 0x1d9c361403982f2)))))))) (q (q (q (q (q (q (q (w 0x14046fc8ab70cca 0x847028499093e 0x11cc1c981790072 0x29cc4d285a48073) (w 0x277c05e86f300ee 0x2406e85391b92 0x390a01cc4730072 0xa4426a84650a3e)) (q (w 0x2162398eeb0a8a 0x21e00a851f19f1 0x20412d87271e51 0x2ce430285350d7a) (w 0x119c44784a90946 0x2146e480f908c6 0x164404385991dd6 0x21623980390b3e))) (q (q (w 0x164404281090c3d 0x12f201cc4730072 0x1bcc14880870a26 0x4042cf8dc90b22) (w 0x11cc01c85271dd6 0x128c2988656810b 0x3bac23184b7097a 0x21423980390a4e)) (q (w 0x21c29483a0810b 0x144c3798494810f 0x11cc0438084817b 0x1962042c039017a) (w 0x15d431240879d52 0x343c1d0858b010e 0x149c77580bd0986 0x150c23980390afe)))) (q (q (q (w 0xcd43064087810a 0x21c38f87250d7a 0x3bac05e84c30742 0x2142a18dc90a4e) (w 0xf2a01cc4730072 0x2852042c7531b82 0x27340d5819d1d22 0x2f62cc8a14810f)) (q (w 0xbec6e4803509c5 0xac01f8033018e 0x61c239800900f6 0x162c28e80871362) (w 0x285457980ab0072 0x624492819b11ba 0x179a019c0bd1206 0x26403a8883178e))) (q (q (w 0x2bcc70480ab0066 0x66c49288dd0b2a 0x147405e89030312 0x61c01c8a150b16) (w 0xd607c85e68067 0x129205ec0750ca1 0x341409984ff0a9a 0xd42c085210156)) (q (w 0x61c01c84731dd6 0x24940d488dd010e 0xcc0cf8903032a 0x285470985cc8067) (w 0x2932063c599010f 0x281468989b5049e 0x12242538573145e 0x3fc4af89ef0472))))) (q (q (q (q (w 0xd4063854f0202 0x16642d08a151496 0x36e4928039148a 0x37627c816502f9) (w 0x3e407f832713dd 0x27bc057805701ba 0x36e06d80f901fe 0x31a06ec5991d51)) (q (w 0x36e01c858101b6 0x168452583af0b19 0x37244f480e912be 0xe452286f3006a) (w 0x28fa084c9cd0066 0xe4239859f0b42 0x37450241098212 0x42408080c681bb))) (q (q (w 0x36c0dd8086818f 0x21e06d8169018e 0x28142a081a30ad1 0x22cc4348a4c818f) (w 0x169c64a8a4b0c8e 0x28bc4da8d0d1bba 0x149c06c8aad018e 0x240c01c8a4508e6)) (q (w 0xb40748541010e 0x31e2b98a051c26 0x344c5d0809b1369 0x150401680c71106) (w 0xe42b98a051c26 0x11cc14f40c7810e 0x36e775858b0a3a 0x4140638a150072)))) (q (q (q (w 0x15c2084c087005a 0x11cc08485950b2e 0x4260638a150072 0x22cc0a0855b10d1) (w 0x3c445583830f6a 0xcc5228a4d0776 0x9d4502803900ca 0x21c48185971496)) (q (w 0x285423981090a4e 0x2e0c5174033818e 0x28542ca85970066 0xce01c8473018e) (w 0x159a043cd3b0891 0x3ec441409b8136 0x31e01c8e1302d6 0x42651785f30995))) (q (q (w 0x165c5798489007d 0xe42c5851d094a 0x3aa401fc03308e6 0x40404d89b48267) (w 0x1504063848d1a26 0x28540998a051c26 0x8343e8403f807e 0x22b430d87990426)) (q (w 0x1cac1c1874510d6 0x26e1dd87030cfa 0x28542c5851d0959 0x4ce019803908e6) (w 0x28140b2c4850951 0x4cc01984730ae6 0x32e20b4c0390b02 0x21a450285a70b62)))))) (q (q (q (q (q (w 0x38444da81090ae6 0x22b4450879914ee 0x240c07883bb059e 0x29142398a4d02d2) (w 0x292c099803f0072 0x11cc0b28c948213 0x1734019c1090066 0xe3c1c841338266)) (q (w 0xd142c781f082cb 0x15042fc81698b3a 0x23a20bcc16512fe 0x25ac1e384bb1dfe) (w 0x6160b2897f052a 0x6142588dc912e9 0x25cc15f89830b62 0x25dc2fc827512fa))) (q (q (w 0x150414a896b0042 0x5e4486816512fe 0x11cc05e8e9a830b 0x12c449b8975118a) (w 0x25cc4c182bf0cfa 0x25dc2fc827512fa 0x243414a896b0042 0x61468785a702f2)) (q (w 0x2f62a0816512fe 0x2f4045827512e5 0x52a045c16512fe 0x57c3dd832901ae) (w 0xc0c59d83ed1822 0x104c07588b30f2e 0x25ac4bc85ad1156 0x25dc0458971052a)))) (q (q (q (w 0x23a40b2897f0042 0x25a421880f10e06 0x25ac474819d0046 0x25dc33e872b052a) (w 0x8e0b2897f0042 0x8a05ec7031675 0x25fa011c1730b32 0x8c4be81651bf2)) (q (w 0x8c2cc816e8047 0x1cfc0b2897f052a 0x5944bf844f1306 0x2f4c1fc85e08047) (w 0x22c4b8898301af 0x25fc14a896b031a 0x23a40b7898102ca 0x8c48685970b32))) (q (q (w 0x8e0b2897f052a 0x8c4b9808b18b1 0x14e02982188047 0x19f43708e470db5) (w 0x2e0058e3c8117 0x2f4a002c005103d 0x13d20a5cbf914f2 0x13146404165876a)) (q (w 0x5be33e8afd14ee 0x13e423a89850949 0x616168805282f3 0x1f520d1c6170c2a) (w 0x2cc28541a982de 0xe6409b80c88167 0x20443ea84c516ba 0xb6c33e816f077e))))) (q (q (q (q (w 0x27f438b8a030c6a 0x4de11c83f30042 0x27ea0b7c76b048d 0x280c01182150596) (w 0x5bc4df81ab0bf2 0x27e20ddc72506da 0x28220ddc1bb0b2e 0x27f41088137826e)) (q (w 0x6ec4d380230042 0x6ee0b789bf0bf2 0x2b320e8c32f0eb9 0x7040dd420d8cea) (w 0x2d7400e81608383 0xa0c104881b0782 0x18b414087e51056 0xe7c1d58c8f0bde))) (q (q (w 0x7fc08589fb075a 0x1cfc18583f3069e 0x27f433e89d313fe 0x18c4fc81ab0042) (w 0x28240e0816f137e 0x762fc8a030376 0x6ec00e8c83134d 0x42e77884a4803b)) (q (w 0xcfa0b7c2690045 0x7ec04341bb8586 0x7063b78454810f 0x15946dc8d690949) (w 0x1b5c3718b5883f7 0x7fe2148de51026 0x85631a821106a1 0x195410cc1331445)))) (q (q (q (w 0x21a45f18a2a848f 0x2d3212cc67d0c6a 0xeec3a342698e06 0x99613280228503) (w 0x3452141cb110045 0x11a407885ff0dce 0x15042d0855311ee 0x1f32148c70503c2)) (q (w 0x2abc14ac5cb0b92 0x1bf4505859d018e 0x2dda14fc3010dfe 0x3ae453a42bf8b3a) (w 0x844fe42cb8e26 0x28c5d68d9c85a3 0x167c3e642ed862a 0xc9e0ce86b685f7))) (q (q (w 0xcbe0d581931235 0x6ac7704335824e 0xd562ba88f486a3 0x23421acc599065d) (w 0x106c1ec438f8356 0xcbc18a81271d42 0x6ac18043918b32 0x317a1c8c5990722)) (q (w 0x24c44783db072e 0x105407e80f70792 0x13f41b1841b19ee 0xc544a38a1504ee) (w 0xcbc1c881870356 0xd7a07bc1a7071e 0x33dc1e4802f018a 0x102419c8333011e))))))) (q (q (q (q (q (q (w 0x6ac4a38d9101fa 0xcbc0d3838f01ee 0xaa047c187062a 0x220a015c0a90a66) (w 0xacc0158dc717fa 0x105c1af811d0246 0xc541ec402b862a 0x6c5fe895c8153)) (q (w 0x2492015c02b0152 0x23c01587250326 0x236a015c391030e 0xd7c10483d317fa) (w 0x234c2df8cf7073a 0x10f41ee83370146 0x227446a800d01fa 0x2384091811d0042))) (q (q (w 0xac0d388bf11ba 0xae0478391062a 0xae015810109f9 0xf5a047c19d1205) (w 0x33ec04b80cb072e 0x44701817d0b8e 0x10540098cf70246 0x1641b14097814a)) (q (w 0xc5404b84b90132 0x16605281230012 0x164147829b0195 0x6740bf80a50a66) (w 0x4c67b8351030e 0x48c19d802b064e 0xd5202cc02b064e 0xd44193819d0fb6)))) (q (q (q (w 0x14dc48040978056 0x3c2c048802d019e 0xf9c67b850f056a 0x28c176839d175a) (w 0x23ec473841f062a 0x106c11a40918046 0x16fa054c31506c6 0x2a46e880210122)) (q (w 0x241c6bd80630042 0x25c047819d02fe 0xac193835100b2 0x1f6c1a8402b830e) (w 0x197c5c482c480b3 0x1641aa40638df6 0xac1b6808f033a 0x5f2048c59900b3))) (q (q (w 0x285a04bc18106ae 0x282c32a80a98b42 0x284c33e8a0d00c2 0x1c7414f8a16818b) (w 0x2ac6b940cb838e 0x168c15c875d052a 0xc043ab81270e52 0x33e50a8707079e)) (q (w 0x108c5d78c231095 0x3c6473d832307ee 0x33c50b86fb0cba 0x31432588d9099a) (w 0x1640b981870ca6 0x283c4eb81a7071e 0x299c16d841f0f02 0x22044488a771126))))) (q (q (q (q (w 0x284c74380cb1132 0xdb450a8a190e0e 0xdac01181ab0122 0x56c05440c58056) (w 0x39f450680611416 0x32c44c8881018a 0x8c5098e8705b6 0x2864383805906d6)) (q (w 0xac1b68091142a 0x108c27a40c58356 0xdb450a8a191046 0x32e0d580910056) (w 0x32c50b8c910601 0x251c015836d142a 0x1f32065c1ab0122 0x168c5b18295188e))) (q (q (w 0xc02067c593128e 0x168c3e640f78b7a 0xa8c04982f90176 0xdb450a83010b26) (w 0xbbc6714093928e 0x2ac03282d3012e 0x7643e68b410a4a 0x109423c859f0b22)) (q (w 0x1bec27a8101073a 0x32c2d38093142e 0xdac0118187083e 0x251c0d3838f00b2) (w 0x24450a8a190e0e 0x3140d5802b06da 0x20140308e8480b3 0x6ac0488a1500b2)))) (q (q (q (w 0xae015836d06d6 0xae0158359064d 0x286202ccc830045 0x9d4447406184ea) (w 0x15d444440918aee 0x15d46fc895c8127 0x220c23082751112 0x25c2bb888e812f)) (q (w 0x29ac13d8c3c8177 0x222439f84610a82 0x3142fc8960818b 0x118405d895d1106) (w 0x25e04b888f0ae6 0x3ca205dc573111d 0x165c447804d0416 0x168408240c590b6))) (q (q (w 0x17e479440cb8aa6 0x216c2cb888f1106 0x56e298851c81fb 0x13620bfc5cb1bf9) (w 0x13e41e64181824e 0x9ee2e28294838f 0x29d20d3c1a7071d 0x14dc058428f8e1a)) (q (w 0xee791803a8163 0x214214ac70f1e41 0x1c04274429b8072 0xa8e18a853a853f) (w 0x3da15ac63512cd 0x1a245f240f78aee 0xb167758cca8573 0xa1a064c7130191)))))) (q (q (q (q (q (w 0x116423542878dfa 0xbb63838ce485a7 0x1e6a177c7071129 0x1c1411142f98e0e) (w 0xc8e1d783528447 0x266219bc72b1591 0x1c3c607433b8ede 0x30629b80c086a7)) (q (w 0x17021aac71314e1 0x1d5404243578e1e 0xd66383892e810b 0x8121c7c7030eb1) (w 0x19f414542058c5a 0xa1638082848517 0x8a178c2f10045 0x7b401141ef83de))) (q (q (w 0xb96172802283db 0x8a17ec2fd0045 0xdec011437386e6 0xdbe1b7802286f7) (w 0x8a1bac3750045 0x94401142e785ce 0x1fe03f802284a3 0x8a03cc0790045)) (q (w 0x1dc011407380e6 0x7ce0f9802280ef 0x8a1b5c36b0045 0x884011421f843e) (w 0x8a611480228443 0x8a113c2270045 0x1f401141f783ee 0x95612a802280fb)))) (q (q (q (w 0x8a12dc25b0045 0x11c0114225844a 0x9861308022808f 0x8a12fc25f0045) (w 0x98c011426784ce 0x8c611c82308047 0x80a11ac2390469 0x8e410042038472)) (q (w 0x98e11c83808403 0xdf2040c2390101 0x7ec2e742398472 0x9ce380827283f7) (w 0x220a04dc6350135 0xa64100437d8072 0x32c2100c6050c12 0x242c48b888b08c6))) (q (q (w 0x3f40758da903c6 0x6ac1d788770703 0x15dc4f7820b10ae 0x1c0c0268275111e) (w 0xf12026c54101fa 0x2c3c1b2844b043e 0xd041b781270822 0x15d46fc89ee81fb)) (q (w 0xe4602688891106 0x55a1c9cdf91105 0xe4405d415182a2 0x302026c04d1112) (w 0x373c251808102da 0x2ff42988047095a 0x1dcc010804d012e 0x15542b9888f1106))))) (q (q (q (q (w 0x11c392408193de 0x2ee4f7804d012f 0x2ec24b8393111d 0x1344f7808106fa) (w 0x2060d98ef8809b 0x24c048c0910099 0x36ec0484093809a 0x2c92048c02f04b6)) (q (w 0xdbc14140bb8b4e 0xd7c0f78d4c8183 0x273a0abc36f04ca 0x5b6303820b0bf2) (w 0x1bc45178ed90675 0xcc511895d1c42 0xb402b80c48067 0x11a458f84a501b2))) (q (q (w 0x784525803315b6 0x3161ba844c8067 0x292a0d9c687151d 0xdf6780833b8b42) (w 0x24a0ddc1010375 0x97a07fc0ff01f2 0x41c05d41ef83de 0x100c12083848177)) (q (w 0x299c3b688690f3e 0x1c744488a771126 0x15b212fc72b0e0e 0x41c2d386df1af2) (w 0x100c14783590eba 0x29dc57e889b171a 0x1c1c37f871d1122 0x169c2b4428f8cfa)))) (q (q (q (w 0x15047108a0d17be 0x2f7c2d38bd486b3 0xe16180869d0036 0x34ec2a988d715ed) (w 0x1d7c20189a9054e 0x28342458d370b4e 0x6c2a08359070a 0x6e18087070d3a)) (q (w 0x3614505865505d9 0x169c697867b1ca2 0xd66383869d1a6e 0xd64506863304bd) (w 0x1bfc2aa801b142e 0x24a00dc30113ae 0x13ec26983598e9a 0x122c72885f30d2a))) (q (q (w 0x2fcc0948358870b 0x1bf431e871c8723 0x285a1c9ca631122 0x3c447b85a114be) (w 0x6442b381410b4e 0x1fc09588d10a92 0xe4c255806500ee 0x200c5c687b51176)) (q (w 0x41c383891b197a 0x4941ac412b9352 0x282c1c8812b023e 0x7c1f982a88257) (w 0xaa60958bf48323 0x147c13d8b850f99 0x32f448d82a90a52 0x64450687070726))))))))) (q (q (q (q (q (q (q (q (w 0x122c50586fd0d3a 0x1bf434e8191141a 0xa4450b41919416 0x217c56180e90662) (w 0x1c7444d88930f32 0x18f437e81911426 0x6463838a0b03c2 0x246c68a86e30035)) (q (w 0x285c1488c9101d2 0x1e644d489470662 0x29dc449885f1136 0x1bf4509871d1122) (w 0xa46180863d0e0e 0x159c50c84f90255 0x163c57b8b631bba 0xc044a3859d0a82))) (q (q (w 0x3b4187832a8553 0xc0605488f681db 0x246a1acc3ad075e 0x29dc41c801b04f6) (w 0x1c7433e8891141a 0x2864383872b047e 0x283c4eb86ff096a 0x1a7432a85810a82)) (q (w 0x6e2bb857513f2 0x26a448d828f1419 0x36ac0bf8a19070a 0x282c01a85810126) (w 0x27e40e6869d0036 0x18aa00dc5770aea 0x18cc6c28a0d08e6 0x1cfc2bb869d0036)))) (q (q (q (w 0x147c2bf87cc8037 0x286201ac4a30a52 0x9ec4d4891b19ae 0xd423a846d1c8a) (w 0x388441c848b0b4e 0x27e42a089471572 0x7362bb80390aea 0x26a448d81491431)) (q (w 0x11d42368e4504f6 0x20e42d38e21128e 0x20e424580350a82 0x346c3e640358a82) (w 0x27e42a089d90a82 0x24a147c5770aea 0x12945fa896300ae 0x154c2bf87cd09ae))) (q (q (w 0x223a1c9c9f90a82 0x17ea1cbc16b0a4e 0x282c37e8397039a 0x15044d48d130072) (w 0x1c1c2ba857713f2 0xc742c38b628733 0x15a44478bf50bea 0x11d42368e45054e)) (q (w 0xa9e2a08d13128e 0x1f341e0c51f0945 0x251c2ce858f16c6 0x285c1cc8a18878b) (w 0xe44d482a7078a 0xe662bb857513f2 0x275c26383fb187d 0x14f462b43c5941e))))) (q (q (q (q (w 0x18c0d983c517f6 0x33cc5ca8831197a 0x283c4eb85750e56 0xe2c0f38a670aee) (w 0xc2c4488afd1312 0x226c3cc85ef171a 0x1bf438e889310be 0x164417d41b38e1a)) (q (w 0xebc5b68dca85f7 0x1ba21c5c63d0dfa 0x8e439243c587e2 0x8a431443c78682) (w 0x7dc5dc43c9891e 0x148c55643cb8be6 0x36145068e130796 0xf2e34e85410c66))) (q (q (w 0xba20a7c48b029d 0x1bfc2fd42e9891a 0xf3e0168522879b 0x1c3c1edc2171195) (w 0x11f412c43dd8cfa 0x37fc09285a70ad6 0x314c4e041258a82 0x12fc28f80a684b3)) (q (w 0x323469e81bf083a 0x11340498bd505d2 0x70401d859d0a5a 0x15044a385a113d6) (w 0x52448d403b82d6 0x343c64685a7014f 0xc7c37c41c19432 0x223c0eb852d10da)))) (q (q (q (w 0x285c0b585410382 0xc7e6be83388383 0x15d44fc803b0381 0x26a43078ab90bea) (w 0xfc650980390456 0x29e2d3827b014d 0x27e41f883f50381 0x183c55c85f50aea)) (q (w 0xe44e0822b1352 0x70612c8a151426 0x2abc2b6811f111d 0x172c236839287e3) (w 0x246c23e83f104f6 0x2e3457e87851aa6 0x1c3c022889b1122 0x2ae42ba89f91432))) (q (q (w 0xe450585ef0c1e 0x26a40e083750422 0x5ac4e08a130456 0x96450a857513f2) (w 0x29dc71b8ca88383 0x100c44d8891171a 0x1b4441f8dee8727 0x100c08783930e3a)) (q (w 0x27842c28eda8727 0xe5c24284ef03ae 0x251c55783f1111e 0x1bec4aa441382d6) (w 0x169c13d859d142e 0x1c3c1c9891b0826 0x286433e857513f2 0xa9c1cb44158c66)))))) (q (q (q (q (q (w 0x26a468980870837 0x5ac0e0869d082a 0x28542ba89f90a82 0x21e4e0894704b2) (w 0x706115869d1a75 0x15c69e850903f5 0x38842a0839707aa 0xd52115cd370916)) (q (w 0x226c4488b8d14ee 0x282c6c2891b008a 0x8ac236847304f6 0x8450a87070d3a) (w 0x169c71081071432 0xacc118422b9a6e 0x12fc6848e5f00be 0xfd401d8d3d06ea))) (q (q (w 0x8ac5098d370916 0x5ac71081c11352 0x28542ba89f91382 0xee0438a0d0042) (w 0x1f3403b80fb01c9 0xc246848267063e 0xbf43c28ca90412 0x18f45c68a6706ea)) (q (w 0x297c0a488bb1166 0x100c01d8a170e56 0x2864383827b1236 0x34dc2d3848b0a82) (w 0x284c01c8a0b0dfa 0x38840e089a90456 0x15d44fc89c102d6 0x21c5068021142a)))) (q (q (q (w 0x11b402f83968077 0x3884245803b0972 0x8450a857513f2 0x34f201dc087141a) (w 0x4ac294851f04f6 0x2864710848b1a6e 0x1a741058a150072 0x23da02fc03b1382)) (q (w 0x34ba043cca70732 0x9f42d3891b1392 0x21c44781211a16 0xd044eb84bf0af6) (w 0x17bc14385411a26 0x299c031889114ee 0x283455c80451126 0x1c1c01c8a0b0e56))) (q (q (w 0xe446ee40639432 0x251c3e68b630a3e 0x11f4644826e81cb 0x342c5f9831d1b72) (w 0x39425a8087111e 0x1144488afd00c6 0xd0468980df142e 0x2ae450c87070a82)) (q (w 0x17bc34e820b142a 0x21e01c8a0b141a 0x285c251847d0365 0x282c2ce846d0a52) (w 0x246a06fc0391432 0x1141f8889b0626 0x4ae50c8707014e 0x41c66988650281))))) (q (q (q (q (w 0x2d2c32980f10336 0x168436586cd11ee 0x23440958a1707ea 0x1d34234806500fe) (w 0x2d8c28f84a30956 0x282c38289470f9a 0x37c50c819105fa 0xe455c80871352)) (q (w 0x82c50a805f141a 0x64601d89c10d3a 0x6cc23e828f0255 0x64425f858f142e) (w 0x2ae404389a901be 0x282c50a805f141a 0x286434e80390416 0x23da02fc03b1382))) (q (q (w 0x226c66487991c32 0x97c38e80a71236 0x1bfc2aa89d70c66 0x4ba043ca130e0e) (w 0x283469b85a704f6 0x19541774087810e 0xe1447b8a0b1b0a 0x388424581210036)) (q (w 0x9f2053ca131432 0x18cc12f891b024e 0x21c4d480a7141a 0x284c2aa8a1913ae) (w 0x285a043c6ff0972 0x21e04380a78b1e 0x280206fc37b0e49 0x7843ee8c0d074e)))) (q (q (q (w 0x26a095c7030caa 0x37ec47b809b88fa 0x282c68f857f0b02 0x19f405380df0256) (w 0x844148a0d0e1e 0x12fc0438a150af2 0x270450c8a0f13ae 0x17c50985550076)) (q (w 0xb8c1fd87e0814f 0x26a41858cf3086a 0x211431a872506e2 0x28342bc80df0cfa) (w 0x155450780210e36 0x1602095ca190e56 0xf2a00dc01b090a 0x6c47b85fb0c7e))) (q (q (w 0x28643838a130e06 0x6c0958a148037 0x1f4252412b9426 0x26a414882a71a76) (w 0x22445c68a7706aa 0x282c6c2871d1136 0x41c50c87070dfe 0x16841e784a4825f)) (q (w 0x13e40978e1308e6 0x37742b3891b0b4e 0x2854097c541068a 0x16743e68b631d3e) (w 0x17c053812b142e 0x17e01d89c1128e 0xd344008e7f0c9d 0x26a418581170422))))))) (q (q (q (q (q (q (w 0x19f4388872506e2 0x283410586351432 0x37c2ba8a150042 0x17c4fc8575142a) (w 0x221a01dc03b1382 0x1c3c57e8a770116 0x9fc18d815680bf 0x99417882e5040e)) (q (w 0x2652045c22704ce 0x2d8c76840a788de 0x9a095c9470f9a 0x55e53b8d8d19d6) (w 0x23dc1a883b50bb9 0x207a0c8c03b1432 0x2c9423e85a71c9e 0xb6c0ae41b397ea))) (q (q (w 0x284c1f980970383 0xec50c8021141a 0x81e21889a9022e 0x11c2d0877f0e4d) (w 0x84426283be8463 0x81c1a882310c6a 0x2864509867d0192 0xec0108a0d083e)) (q (w 0x81e21889a9022e 0xbec46881a111ed 0x11f4255851f0a6a 0x298c43788111aa6) (w 0x84431883471002 0x45c01d8a1907e6 0x282c2f784311352 0x28344fc82070072)))) (q (q (q (w 0x354a0d0c0970042 0x234443785350a36 0x5741a382d91002 0x1c9402382110c62) (w 0x286421889a907e6 0x8450685ef0076 0x704023872282bb 0x107c0ae8a130efe)) (q (w 0x26a41f98021141a 0x57601d8a190862 0x14d41a380370955 0x11c3bf82110c62) (w 0x5740d387250e3e 0x2834387841f0bde 0x10c44d483f30042 0x1dfa01bc03b1432))) (q (q (w 0x576505871f0072 0xde01d841f006e 0x8440e18801068d 0x70e1f98725008e) (w 0x70c505823b012d 0x283401b85f91426 0x286421889a90042 0x6bc04a40378076)) (q (w 0xb1c16c88d10256 0x8ec318842f1426 0x84506803b1432 0x29e053812a812b) (w 0x284c16d8635085d 0x9f404a8a0b014e 0x4ec09c810f1236 0xec50c8037020e))))) (q (q (q (q (w 0x10c44d48021141a 0x283201bc1a1012e 0x10ba04ac0210322 0x70416d86350276) (w 0x25450b85f91426 0xfcc04b803706a2 0x8450684311352 0x4aa01bc03b1432)) (q (w 0x105404aca130b1e 0x28542ba89f90b3a 0x31c20d40a7806e 0x25209dc5411a26) (w 0x16740538a0d0456 0x15d44fc813b1352 0x34aa04ac037142a 0xd4404a8a170df6))) (q (q (w 0x4ec4d483f311ee 0xdc50a857513f2 0x1eaa04ac03b1432 0x27e42a0883909f2) (w 0x285404a82fb0aea 0x4ac50940a7806e 0x167c0538a0d082a 0x4ec4d480950b22)) (q (w 0xdc50a857513f2 0x2c941b48b78806f 0x2044083813514ee 0xfcc38984291bca) (w 0xdc185803b1432 0x323c41e8578812b 0x285c2fc8a13069e 0x15545078095075e)))) (q (q (q (w 0xdc185803b1432 0x25650a8021141a 0xd0411b82bd019d 0xb9c34b80ce814f) (w 0x2abc0ec80a70046 0x363436885a70656 0x285c2fc8a131902 0x2e3457288bb011a)) (q (w 0xd441e38a750ffa 0x4e409e832f034e 0x28540108a0d012a 0x28641f98713083e) (w 0x25601b830b0076 0x4e41a882b70151 0x25401b803b1432 0x33e3098e96814f))) (q (q (w 0x251c15f856d020e 0xec50c83f30e26 0x33a0c8c0a7006e 0x64413d891b021e) (w 0x28641f987130b3a 0x33e05380370076 0x6c1d781cd15b1 0x1bfc05380cf142e)) (q (w 0x286438983f3012a 0x39204ac03b006e 0x73401a806315ce 0x26a401b85410036) (w 0xc0c0754035812a 0x282c392837318f2 0xec50c8a0f0072 0x15e441e87a100c7)))))) (q (q (q (q (q (w 0x2544d48555083e 0xdc381803b075e 0x29e50b8035142a 0x15042ce858f01c9) (w 0x159a067c0951352 0x163c5b187cd1162 0x251c2a0859d054e 0x39605380951352)) (q (w 0x35aa0c8caef0eb9 0x11dc69d827b04fa 0x169c06941a188de 0x36bc1a983e71236) (w 0x206c57e8a77004e 0x14346df888510f6 0x26a425484ad08fa 0x18d401d82db012a))) (q (q (w 0x9e50c867d0e1e 0xfe46d781571021 0x11dc0d08d3b1236 0x283416d8635004e) (w 0x28644a3802100b2 0x284c04a89a90076 0x39605380e5019e 0x16745b1812f0f99)) (q (w 0x33c0728a15010e 0x21e01b8947014e 0x26a401a80f7142d 0xec043832f012a) (w 0x2b947578156806b 0x84c12687d70faa 0x19f4387823303c2 0x9a053c63505b6)))) (q (q (q (w 0x1640538a0b0342 0x283c4a389d71426 0x4f409f80371432 0xec0438335065e) (w 0x8450680951352 0x4aa013c035142a 0xcd413e802715ce 0x2544d48087065e)) (q (w 0x3cc49d40278076 0x22a41928421053e 0x186443388630f32 0x12ac234847d15b6) (w 0x3c3c4688535095a 0x18c45b6881310d6 0x1cac1d785ef03c2 0x17e401c8a171416))) (q (q (w 0xec01b8a0f13ae 0x845068a190e22 0x27e42ba8a1500b2 0x13441804035804e) (w 0x284c01d80371b66 0x15d450a8059006a 0x802043c02713f2 0x4400480cb0de6)) (q (w 0x1c7c239877f1c0a 0x16401a80871416 0x8401b803b083e 0x9c4fc8575142a) (w 0x234429587cc8013 0x12b429c89dd0912 0x11cc5098e050952 0x15d450a80210072))))) (q (q (q (q (w 0x26a47768a631022 0x27e401d8a190012 0x285a01ac037004e 0x45c388825d0bf2) (w 0xd450586e51426 0x286401d80091352 0x15d450a8021141a 0xd601b802713f2)) (q (w 0x4f41a8808d0151 0x3bb43fe8ae5006a 0x9c4fc80091352 0x2601d80371432) (w 0x1a7401d841f0f41 0x9e2a0869d02d2 0x18a018c0311309 0x1c0c4d48579107a))) (q (q (w 0x223c293835114a2 0xc438d85551432 0xec47b83b50012 0x17e424e859f142e) (w 0x47c5fa827d16c6 0x223c4a380271426 0x9e004803105d2 0x2c7c05a80d914a9)) (q (w 0x12745fa40358a82 0x184c4a98300806f 0xfe40108a0d0e1e 0xcbc0838a191236) (w 0xdc09089a90076 0x223c4a38027006a 0x18e004803105d2 0x1be42d388bb16cd)))) (q (q (q (w 0x38942fa8dfb171a 0x18c04b80c7093a 0xdc09080e11352 0x9c48d83f9006a) (w 0x1c3c01882e9111e 0x28644a38021141a 0x9e2a080090076 0x132419e826304b5)) (q (w 0x36140428af6806f 0xcbc0758941142e 0x28641f989471236 0xe7450586fd0076) (w 0x18c13d841280c7 0x11b407d81d7006e 0x31c1cb888f0942 0x2401d841f02d6))) (q (q (w 0x379201bc341142a 0xc2c1f9809d026a 0x2161ac803a80c7 0x2e4c495824300fd) (w 0x4e409e81a7161a 0xdc37f808500c6 0x9c50a87070012 0xde01d8a1907e6)) (q (w 0x282c1c582a9142d 0x4ec50c87070076 0x377418240639352 0x6c0188a171a76) (w 0x4ec2a080090072 0xd8412a83668037 0x388455c8ad907ce 0x223c0d38121063a)))))))) (q (q (q (q (q (w 0x18c042807d00fe 0x26a409d86ff0036 0x1c1c004803b006e 0x6e50c8027142a) (w 0x18dc46881a71669 0xfcc03b80750422 0x16c5068dab1352 0x285400d805717fe)) (q (w 0xec50c8541004e 0x92a00dc00900ca 0x9e16d86350352 0x17b430a855d0281) (w 0x11cc1008afd0f66 0x10b45058811102a 0xd441d680f109a2 0x1c44004806511ee))) (q (q (w 0x286433e803b05b6 0x28540108a0d0c6a 0x168400d89f90aea 0x285450b85f91426) (w 0xde00d89f90aea 0x32cc47b84d11415 0xdc017802d0b42 0x2401d85f91426)) (q (w 0x6c4fc8575142a 0x12040774037942e 0x354c3448e150282 0x18c415d88f706a2) (w 0xe450585a10bde 0x284c43787b51022 0x9c400880314c6 0xfcc08b8211068e)))) (q (q (q (w 0x285c01b84311352 0x19450c8a0f13ae 0x84506803b0012 0x6c4fc8575142a) (w 0x17bc3188618806f 0xe46f58a0b0ab2 0x2e34509886f1176 0x8441a380271002)) (q (w 0x2403283f3022e 0x283401d8a190e22 0x27e42ba8a150042 0x10a2013c0370036) (w 0xc743208edd06a2 0x82403a807b111e 0x1f5c787824911a2 0x18c40f08b6d1026))) (q (q (w 0x84506800900ca 0x10c41d78aed1236 0x15d450a80271352 0xec01b801b13f2) (w 0xdc39f815d1432 0xec20f8575142a 0x22013c01b13f2 0x25a01bc02700fe)) (q (w 0x15d408b8a1504ba 0x6c4fc8711034e 0xec50c8037004e 0x14b43a9872680b7) (w 0x168447b8613008e 0x45c03b807d111e 0x285c2ba8a15034e 0x2401d83f300b6))))) (q (q (q (q (w 0x286400d89f90e22 0x2852004c037004e 0x6c4fc857500b2 0x2600489a9004e) (w 0x2da2013c22704cd 0xde1668a29055a 0x132023c3a71d61 0x16e05280ab194e)) (q (w 0x15ba031c4f718ed 0x18e03185251cb6 0xe244cd821f0545 0x11c403e84ac810b) (w 0x1dc11280c0810f 0x540078092811b 0x41477e400f8032 0x171c0074015863a))) (q (q (w 0x162c0ad40198b16 0x2e3471240958bd6 0x2a62ca800e814f 0x295c00c85050ba9) (w 0x2d62ca85eb0872 0x151a060c1ed07ad 0x33e1b582250252 0x3061b583d10181)) (q (w 0x24a06cc3a70e5d 0x163c00740e180ea 0x34009809281cb 0x7dc0b7400d802e) (w 0x15dc00d401380fa 0x3a00dc275002f 0x7ac07640ef89ca 0x191468c824081ef)))) (q (q (q (w 0x87c599411f8c92 0x43c3678d6c8253 0x3c41d6830b078a 0x28bc31682188257) (w 0x26cc382809c825f 0x43c1f041359442 0x94434d8bd88273 0x4ee1b38361043e)) (q (w 0x4e618587170271 0x33dc13f831b06c1 0x1724007413d801a 0x55e13a8a0a827f) (w 0x5761fc8d230851 0x399c0fb8c2d0045 0x17cc0718dcd009a 0xdec39340e3844e))) (w 0x1c3c33e81d08343 0x38c1138dba834f 0x36ec03e895e81c7 0x6a600682270116))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,38387896287281850947977286),(3,1769950938648330244),(4,1835104),(5,100066162565253),(6,163),(7,14631420108),(9,1031425481549848616),(10,7563989327369485713461),(11,15034146937),(12,123710025072799),(13,1761401),(14,139104932773974),(15,2576153255606599785452628997480489),(16,2040039),(17,792724804889280552),(18,38388006967746290789048373),(19,8523224525002375233576),(21,100609676443681),(24,14429528197),(25,2182459247841193488586122314184797301791220248075236188201),(26,67707778881165526901612676),(27,7464659632430172956683038963916841),(28,1974501),(29,15033172032),(30,38388006967725399397015572),(31,136354810757172),(32,4612235516959246426141),(33,1038075614322567142851664483102538892321925097816324424594128961175570),(34,1693419988264484965),(35,11363757363134139375636),(37,15385147569556574478404),(38,80273342496888),(41,262464748901864310168371920935),(44,16711606312),(45,5866771760855215366264),(46,1013416031312355440),(47,68625756314934713543938613200231874610),(48,14429438048),(49,5192893616968319584907547135623313),(52,10920940922624901677063),(56,2150079032935904588249800676261892),(57,79723788034088),(59,9195020328),(60,79723788017704),(62,9195003944),(63,9731907624),(64,519972560624373217060127809748227319988240),(65,32702415028987521927355516847590045967915260461060),(66,7121294493397645951016),(67,114362967695400),(69,4685801177438910023809953220173864),(70,1085473625350397992),(71,1116978477548445729),(72,64986515060305552884154408),(73,9798992004),(74,140752589668512),(75,16710533160),(76,515044717463179285298995593348),(77,2219097031467773877601273986703374100344315924),(78,314471831225602389870454767636),(79,389300641935232441916208542080267184160785),(80,1416251145350903081435342660979653779625672743),(81,846777896961876020),(83,15975344272682642645023),(84,15101280462),(86,38388006967746293205024828),(88,8892344059556766269576),(89,71939277558301698171461791),(90,633901471333108010338823569568),(93,14429184023),(94,1391682112234946613),(95,38388006967746293205008432),(96,1139511322648936488),(97,15503909069),(98,77378373754336014173110312),(99,125908510883892),(100,13245334262553636167702),(101,9334998364980719419445),(103,968374534258720808),(105,59487456038678643604649163526769541223),(106,38388006967746293205286972),(107,38388006850631809420754975),(108,1711436585662636085),(109,131956765106228),(110,136353804427384),(111,16711688232),(112,80274080735364),(113,594281042772642437632629866536),(114,16980230348),(115,968374535534575763),(117,38388006981236198748946464),(118,1387172460461588499),(119,14631403599),(122,9150148076487613759517),(123,6247705149970195509010254652399620),(125,10000425012),(126,532372554315810976548017905704),(127,10537312390),(128,10537312308),(129,10000310324),(130,702643465285042229),(132,138555109974136),(133,8892312537111576248453),(134,96722920826060015942467638),(137,1121513967912951894),(140,1396163717401862163),(141,1491011),(143,1720444883825246273),(146,4361111770523534340076616561385513),(148,76471679385118693282562088),(149,2398324456700952961053),(150,963857191810539654),(151,1117019159479066729),(153,16644874360),(154,39881464713585670594985495796906197012),(155,616566683008890063503707414566),(156,31132238202052501259419679),(157,42540184495346473300499931840002572328),(158,6789226073525979439254),(159,1004420928229703839),(162,15369633990),(164,38388007003775639509983263),(165,314474553079768619039928582175),(166,11806479219254303727645),(167,1040449723704819848),(168,284377893881886573043762910845767015357435314295783444),(169,623979815212817127169307402387),(171,125358754791520),(172,3456929961077072285345394696245677665022279702),(173,15101280465),(174,314473646569839811512787795999),(176,1787965339640979460),(178,4686036011203080757277),(179,7932964730244871258176),(180,1139542661550194847),(181,14429495348),(182,136897520074816),(183,828759099466383400),(184,37783433323410446352719904),(186,314471832996706020120186093616),(188,1004420928296763525),(189,51510160994871042077953842285075808293),(191,118211392823431),(192,824246153117728854),(194,18777495551687056544989483766034792487),(197,47189743978921096183509524786616369169),(199,38388006895676051696115741),(200,314473646569911869106960072736),(203,3568263527607189246879915393821370851401130001),(208,140754200043560),(209,267898183950922342276890357488081325596423334580813864),(210,37782510824075525559132180),(211,314473646385435442613838282814),(212,41210753670516480394095617752569389096),(214,11806353092076122742801),(217,64985297399527713002004542),(218,11400619292548458135574),(221,869295894159401012),(226,7896071240446439505981),(227,136354408833144),(228,572025875709968413),(229,1351806),(231,9298240002969432629444),(233,314468810017930061362114166815),(234,1441214007528095761),(238,13023973324872827199510),(241,38388006981236198614687776),(244,10773132750418941878276),(246,95118829191208),(247,55617081735400891926749224),(248,131956026753228),(249,90718635196456),(250,2576175538829649066693219771400258),(252,95118829854772),(253,594278926931011600458341023880),(254,911231467998003576728762228781),(255,2535593386949125638319018499899414),(256,8449626707035758698537),(257,1026915284114505769),(258,7261909813400660793041611460886606),(261,16711688304),(262,33615797800456339924670013967238978609165938049068),(263,131951932645510),(266,314474553079777626238512078879),(267,7727890247903576009709022910128169),(269,1135037413527748797),(270,125732897434907099368128553),(271,100617059360808),(272,96218475716648),(273,34156213151735781605679149),(274,100616522227752),(275,127005875298344),(276,127004801294376),(278,37783101291044111588532277),(279,37783285587324972227100694),(282,1035923583015108649),(284,864792845494951977),(286,15385147566807795408932),(287,2576175541247758991868556340953154),(288,7181353014),(290,131956495745110),(291,1116961435118608493),(295,38388006967746290117943327),(297,108505778346419773397311553),(299,14429438073),(301,101715899654184),(304,828759099600830504),(306,828753601908244520),(307,828759099600601128),(308,1878069772278005813),(309,1121499673590276148),(313,567611759503734256304188012201544482357277),(314,1843415),(315,1121500773102043188),(316,37783101291044110716018729),(318,120410952949910),(319,102266259734690),(320,1711436585125715997),(321,8892199939422297325608),(322,309521886043808464726013542420),(323,1032480380771010924905849700397),(324,93095737737041177718726706),(325,2576145825548512433942821435940895),(329,108203546837467422882455593),(330,38388006967746293205286953),(331,37783101291044111051563044),(333,138553834700948),(334,563009330606391325),(336,4279937393164946939933),(339,8412724222138808459360),(341,108203214755541699262930991),(343,14429618245),(344,4686036011203685031977),(346,108203214796074095909134377),(348,38387896246749454301323311),(351,139102650949794),(352,309520072839564478126647050257),(353,106115556941876),(354,1139536614437609680),(356,93696104915636158239940630),(357,38387896201690914952224790),(359,1711437685778194461),(360,136903559790678),(361,3911115110478942609412),(362,11363716796102272688133),(369,4612235486722341052457),(370,106114751782952),(372,14429528199),(373,4685909879624235917343),(374,4686036011203886415976),(375,38388007003777839204311069),(376,106114751766568),(377,136902151184436),(380,38388007003782237519675452),(382,132504104607784),(383,103365100068916),(385,14905541226988472623148),(386,16980508878),(387,626470506366829754536063942801),(394,12282388532),(395,12550823988),(396,846777896962129972),(400,13134644792563942072388),(401,15385147566805177770004),(403,86871888109601),(407,123155906043937),(408,126035128889807458126962729),(409,828760198978109492),(411,4686036004053637832735),(412,846777896961998900),(413,136349978951800),(414,846774597487591476),(415,846777896022474804),(418,118211594543263),(419,1396149973036613654),(420,10330316304961767612424),(421,136905371926624),(425,945894393560867997995703713862),(427,314470925933361357588751745032),(429,4685968444011242233887),(437,101717106917416),(438,136901614297140),(439,106115288719400),(441,136901614297128),(442,106115287646248),(443,2576145823432560001039066879672337),(444,275381894428727563850984708452245631397117784807104556),(445,136902151184424),(446,614065714509981970553259859999),(447,16174268513),(448,35727262054255376291879430403735912480),(449,1878069768117198868),(451,11437512783995016241174),(452,106115557072948),(453,37783396506503285150490665),(454,13023973340269412933726),(455,113949707990238809494560788),(457,38387859416315550157430815),(458,138555311210687),(461,999917328065093779),(464,13960249479),(472,382519920603645035289997698139170039119934),(480,132505044304068),(481,72846082535910471099473972),(483,1121501864022941737),(484,130857386958888),(486,4612231018860465528861),(489,38388006967746293205008422),(491,846777897297674292),(492,6789203555527171481652),(493,21104030026474908230729115608531378217),(494,314474553190503138225136902185),(495,1445724208050896956),(497,4686035992508765700127),(498,1265580218794811412),(501,127008761110663),(503,1121496923536261172),(510,136354542354552),(511,1134993975838253151),(515,138555176222816),(516,828760199582089268),(517,532377692803725957057456037941),(518,869299742987010207),(524,623979815286658157105034461236),(526,105015575683230),(531,96718677764131257546350633),(538,314470019275912664308439752745),(541,15100510328),(546,77380144655275139454468148),(551,16711950460),(552,8523265057949247488175),(553,5192774759006483017719016221106277),(555,564558692109422070631152033820),(557,13208440776058102145091),(558,869298094457782324),(559,224307217989731),(573,84672462872628),(577,869298094457651252),(585,14430011413),(587,1026874047126208553),(589,58337607596433072041746484),(599,15237582613718174720022),(600,314470925933374897526839713823),(601,15053020595190753755202),(608,1121500773101920308),(616,4169419059958408093725),(621,314474553079768606944965091376),(622,38388006922689403123310633),(624,38388006967746293205024816),(631,896305396288897076),(633,10920981455571303825425),(634,572025880273813564),(638,828762946817654836),(662,103366442246196),(671,1787978535861379090),(680,314474552489441279634735104029),(687,108202919607636519708975187),(688,107599010140683813456879657),(702,123707272642614),(704,16107815069),(705,1769950940997263366),(710,309519164374096156698660306964),(717,1607853790005067805),(735,138555177050236),(737,4612194981816908029997),(742,136353804124257),(745,13208364209366676987945),(748,37783433390961692655394836),(760,14093884496543895789647),(762,15436906723),(763,11806479192864413949969),(764,16980582641),(765,37783396506511534104944669),(768,4686035974915774210077),(769,107599010140684363212816420),(771,16107044928),(773,118210385674304),(776,115457101795697490986917919),(784,123709420126236),(785,38387453524891682856165414),(800,100615985537171),(801,4686035998005652791327),(803,1878069767647240212),(805,14093884494345342033979),(806,13577312605488242360365),(807,93998668456996079970009126),(828,1135037413527748780),(833,963856087936049173),(845,131407076245678),(854,11806479210458210877493),(874,13872496543863466238055),(926,138555311210682),(934,13960265861),(950,4686036011203685048382),(962,1396185707164516383),(963,1751958533056086060),(966,14942159966418610831366),(967,1842008532686258180),(971,3514653),(972,3547445),(975,13909408048608418078797),(978,38388006895676051696123935),(981,127008023117960),(986,3514649),(987,3547417),(990,8191322758107861598354),(992,3547421),(993,38387564200851427920691238),(994,3514655),(995,3547423),(997,3252517),(999,11806425149670160670752),(1005,123709488029855),(1006,4612194980714644938793),(1007,3547433),(1009,277330608654923736974124138512),(1010,1783483730447679532),(1012,1819512527466643500),(1013,1842030525603495980),(1016,1711436586065731685),(1020,115154169283443240294711316),(1027,208915598835819),(1031,93091014645392451370721300),(1037,3547457),(1038,3252549),(1039,13208440776058035019846),(1040,138554371768492),(1045,3318087),(1047,122408425186410819356295234),(1048,126035018231867610875183154),(1050,127243944051482240049889330),(1051,15532901661179784798246),(1056,2810177),(1063,7261894955399589720474234959290400),(1071,3416421),(1072,3449189),(1076,14093884498193834369118),(1078,124259512238227),(1079,3481959),(1081,114362498031749),(1082,2941237),(1084,122609439654024),(1087,11363649248705133256724),(1088,3481969),(1089,131951194325124),(1099,8523364137141049639047),(1103,38388006967746293204910118),(1109,1927609364018274324),(1111,76473450290564718738555040),(1114,1080969473349263401),(1120,139104932602039),(1121,299617157098853693286259228704),(1125,1711437685778686053),(1177,37783433390982034291671069),(1182,3991994022093203360272890240274414771796033580),(1183,1134992872366907445),(1184,314473344264642967556929617951),(1190,38388006990259340922232861),(1195,1116968032187777040),(1199,9150242661430939549736),(1220,886458763716739102561779728391),(1223,6490886104587260233808294204416029),(1229,869298643609600052),(1240,139104864895072),(1246,1117012568181407864),(1262,11806488226453558583313),(1267,38388006967745192753815583),(1268,14094147717),(1269,139101174472756),(1271,1116972980930379896),(1274,38388006751549868504162336),(1295,11363433064927097757716),(1306,3800484172986658922518),(1320,38388006751547119590703133),(1322,8265145765950376886422),(1323,77380550699847784177729740),(1329,3383607),(1330,14093884498192760234015),(1331,3416445),(1335,14093884498193834369086),(1338,11437512784544503603222),(1339,3383679),(1341,38388006981248293578178591),(1343,123709488226454),(1344,572025875709853725),(1346,124826276857168573564903465),(1348,1387177408264028189),(1349,1387154319325175837),(1350,1157562001754161216),(1353,9150310206077084893214),(1354,3121473),(1355,120410952949907),(1358,3121461),(1359,136904298733752),(1367,122060220391559),(1373,9150454357554480742416),(1376,14056927926662725967904),(1377,11363739315200122454036),(1378,2393604140929220610521119093997616),(1379,7674638256169058181253),(1382,262470492037476332793191841836),(1383,35365138975855109248172054),(1387,968383332164452484),(1388,299617157098853693286393544736),(1389,13134545706772720951337),(1390,16643973207),(1392,13758939272),(1394,3416373),(1395,16174915720),(1398,4686035992508765798431),(1401,136354543026296),(1404,100059920719903),(1406,3383655),(1410,8892402623948336406704),(1412,124825944802264998271008838),(1413,314474553079777614144353992736),(1417,8301967182756440096913),(1419,1720444884026351671),(1421,37783433390961692521037844),(1423,14430011540),(1424,1711437685778710588),(1426,14899929238),(1427,138555311251631),(1428,14430118095),(1432,131957436063921),(1435,33854018585804027250196524),(1437,1391682112235405372),(1444,314474553190503136026113646672),(1450,31133566403653505653219348),(1451,623990695655919133978085867574),(1454,11806488200064608370720),(1457,981902929958592674),(1458,114362363814021),(1462,15385147562956551528489),(1466,309521886338974364513270726688),(1472,37783433354935644281241632),(1475,137454121574547),(1476,14020088513050675093573),(1478,3547447),(1485,7932969247590541836447),(1494,1135012671898640540),(1497,1720444882952634419),(1502,67102393472023290514137230),(1505,7010591510957521100935),(1507,8191075032088595030158),(1509,14020088513050473570349),(1512,1441220604597764125),(1517,68009752068149049088393352),(1519,14093884496544566927454),(1523,127008962560166),(1527,123709756727494),(1529,118210789040275),(1530,14430027926),(1531,9150553435095270719608),(1532,14020097521898996146236),(1538,172884213875445638383925584918761343156265),(1540,14093884498192089145375),(1542,287236245327382478658266857508),(1544,14093884491596093415511),(1546,1711436585125814325),(1547,1117018059497611305),(1548,38388006850631808615448607),(1550,8523251547150365376687),(1553,2576128491667288936085707345477676),(1557,314474553190503138225203839024),(1562,131955824656480),(1565,1391629878520086536),(1575,108203214782563847118823462),(1577,16711688244),(1589,11437553347727475490847),(1590,14093884498194169970750),(1591,1085494518889906311),(1592,9297978754048064987190),(1593,9298194926832661831741),(1597,14093884498192089202719),(1602,132506252247176),(1603,14020097521899197177909),(1606,118211594150023),(1608,1139528915506970783),(1610,139104865599608),(1612,9150589481488032718968),(1613,9335169512214403211384),(1617,963860487056687190),(1619,13825712261),(1623,9150553421901131186296),(1627,16979574812),(1630,1396185707164639263),(1632,9298127387684947132540),(1633,1396146124343336982),(1640,178126320082948),(1641,107598678076773038438522948),(1643,4686035996356385349663),(1646,11806488233050628382752),(1648,108312969494662),(1651,7121262956101197283358),(1652,136355548889175),(1655,136902150701110),(1657,4686022490505305563183),(1658,9298167939327006572692),(1659,860288145685758111),(1667,139104932602040),(1668,132506654990502),(1669,122060220588179),(1670,74961592138865116760277112),(1673,118211594346631),(1674,11363649242107862130708),(1676,14093884496544365289527),(1678,74961333834901890245099640),(1679,15369691157),(1684,37783433336941040001228877),(1686,1117025213370474616),(1689,14094540948),(1690,1080964527896445060),(1691,15503966423),(1692,106115288719412),(1693,1080982120351064196),(1694,123160269275294),(1697,8228216242957416915008),(1701,4612194980714175078429),(1702,869299743725289634),(1707,38388006981236198278955037),(1713,7261909810680282510471119617310798),(1714,136352327540800),(1725,139104932864184),(1734,14093884491596093440062),(1745,114362497958021),(1747,1153054011597529264),(1748,38388006981236198614499359),(1750,107598678099293235598630948),(1753,4612194980714980483113),(1754,314474552489265612859512143894),(1756,123160269267102),(1757,968375087236694163),(1761,860288146021327007),(1763,9150409306713055330424),(1766,1080990919329956006),(1767,1076486769141743812),(1772,15839568036),(1774,118211594543254),(1775,2474746160557239841457292339200020),(1777,68006726495841548491038761),(1782,115759001155155279460712518),(1786,16711950529),(1788,16712081633),(1789,14899929286),(1792,2393557084698662332589892580884502),(1793,981889732597473426),(1795,139104327958556),(1796,9150598493085333971064),(1797,1139542654636695573),(1800,11363757332347545362452),(1801,15369691284),(1803,1441220604597878813),(1805,77380144848943670346776751),(1806,1441187618913443871),(1807,1035937327917416615),(1808,15503909014),(1815,15348222528170928521238),(1817,309519165997544756919495245870),(1823,108203030288100962167349295),(1826,7932987261437885997188),(1827,14094316844858177626215),(1828,126036604642849102045700197),(1830,126456051982423),(1834,7637744768021773295752),(1839,1153054011261837488),(1845,2576153250165031468994611160285204),(1848,15237582629114894729310),(1850,314470925933343350887830331423),(1852,21104029996757999467943174895263260718),(1857,1117019159478968419),(1863,51177428023221085793878941840464576518),(1864,136354542321692),(1866,139104864895063),(1870,140754200043703),(1875,10330604571072852557832),(1881,123708212650120),(1882,1387177408263913501),(1896,132505044304008),(1903,8523251547150365376647),(1907,127007485730952),(1913,13208949690512576405571),(1915,1157564208629350464),(1919,4685909879623765975069),(1920,4686035998006323879967),(1922,136904298733751),(1924,16711688375),(1925,314474553079777614144354091049),(1939,14362329209),(1941,38387564200849226951163935),(1942,123709756727446),(1945,38388006967746293205090369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b1207ec1b101f9 0x183430486530bda 0x1d34256847d005e 0x11f4584402f88ee) (w 0x1ac45f785ed10f6 0xbc286815b039e 0x16c473a402f88ee 0x15a42c489bc8363)) (q (w 0x38c0d441c19bba 0x8320d4c36f01c7 0x220471f8b170c9a 0x1fbc3fa8afd14ee) (w 0x24f20e1c5ef0cfa 0x29d20e6c7171c7e 0x2bf45c6887b06f2 0xedc1d281cd10e2))) (q (q (w 0xc2c07881c30652 0x17bc382867d0e2e 0x1cc41c685da8387 0x129428681c30b52) (w 0x15b403e8475020e 0x4cc5b18d1d1446 0x19f41ad89250b96 0x27b451c8555149a)) (q (w 0x29140978a2f033e 0x368a0e1c00d09ca 0x159c5fb81c700fa 0x70c4da8b631bba) (w 0x15042c783050b3a 0x70e50a800d1206 0x12ac492837712ad 0xd142d381c7020e)))) (q (q (q (w 0x12442a08d371c42 0x6a60d489b4838f 0x29141828a4d038e 0x70e4818a150386) (w 0x4cc51181f51499 0x28e42aa8a2f038f 0x91c14041cf93da 0x3c47088799115a)) (q (w 0x292c0e781a90776 0x291450a89030386 0xbc4172813c8353 0x3f61b780fd024e) (w 0x288a09ec5a10351 0x28e42aa813303ea 0x6a65178a4513da 0x70e69b80c31931))) (q (q (w 0x292c0d48643124a 0x6a65268a15027a 0x71a061c0c3001d 0x29144f68a390aaa) (w 0x26d41b780e3145e 0x285409e8a4b0352 0x34b43a68d1c81c7 0x16742c782bf027b)) (q (w 0x50c02141a9801a 0x380457287b50f8a 0x16c420187fd1006 0xc2c078819f197a) (w 0x2494526810f0e0a 0x288c4f68a390352 0x3d452540438072 0x240c18587170086))))) (q (q (q (q (w 0xd94094844c81eb 0xdbc09384110253 0xdbc0944143801a 0x18c64a4129801a) (w 0xbf40948d4d0cd6 0x342a0841f1dee 0x32543aa830680c7 0xd740f74129801a)) (q (w 0x1e4094844d1a9a 0xdbc17e806317ee 0x6fc006841f1dee 0xbf420f8ef70286) (w 0x18e006836f115e 0x26f4696808715ad 0xd1413e8bf5063a 0x15041b781271736))) (q (q (w 0x62c3f14079801a 0x58c2f88147099e 0x1f0453b840502be 0x22b44508551129a) (w 0xb3c395870f0b62 0x1e44928a4d0776 0x3d44da80631496 0x1a744f68a39145e)) (q (w 0x3c450a819f01c6 0x1e60e180639206 0x9840df80730121 0xdbc1138027115e) (w 0x10a039c00d05fa 0x1e403989b50e26 0x18c5268903142a 0xc2444b404381c6)))) (q (q (q (w 0x9840ec8091065a 0x26d41b78227004e 0xb3c45687991c22 0x10c52587030776) (w 0x240c0788063149a 0x1684013c0e305fa 0x18e38185d88087 0x1ce2cf8591001d)) (q (w 0x167c2c88b630279 0xee43f24079801a 0x1e40714087874e 0x190c5264079804e) (w 0x292c50a8079124a 0x329c68640438086 0x1e62a084b51b72 0x11d425f84850215))) (q (q (w 0x39a048cca700fa 0x2fdc02681c101f2 0x2342a080790122 0x9c02189b501fa) (w 0x78c526402781c6 0x1c142d08a4b075e 0x27340d581331446 0x292a021ca15004e)) (q (w 0x1360e18c9b039e 0x26d203cc3af13e9 0x3bfc04e8925009a 0x4cc51187050356) (w 0x291452680f1075a 0x28bc157822c809b 0x206c0ea8957029e 0x344c60a820f115a)))))) (q (q (q (q (q (w 0x292c4da83af0caa 0x13448185a10086 0x150401389cd148a 0x3450a81331446) (w 0xf9c184813a8087 0x1df464c81a50392 0x6a45928ddd1496 0x24944da81270386)) (q (w 0x6ac5268eff013a 0x4cc51187050a82 0x27341d68a150086 0xe02026c0f1004e) (w 0x26d44928d130c82 0x292c1d781e31b52 0x240c0488a4d0b42 0x27340d58043009a))) (q (q (w 0x288c3828541004e 0x34da013ca150266 0xa4c4928a2f1932 0x1fbc5318afd197a) (w 0x4cc511830b1a2a 0x159c0bc8bf68087 0x163c1828b631bba 0x16745268043136a)) (q (w 0x4cc5118d4b1496 0x2914013890301e2 0x176a021c00d0a82 0x32646688925032a) (w 0x34dc301859f0b4e 0x1fe4517886101e6 0x155446581f5114e 0x288c32a89ed1472)))) (q (q (q (w 0x21c40e8a4d0266 0x1f5c429887d006e 0x168452583310fba 0x4cc5118c1703c2) (w 0x9c50a8a390086 0x7c5174037948a 0x326c64c89b51a6e 0x16740998a230e0a)) (q (w 0x2cdc24280328087 0x1d6c2028c950067 0xc345d9850d0a22 0x34542ed86dd0dc6) (w 0x217c53b8859143e 0x1ec43d787b715ca 0x4cc51187050d3a 0x13652685b10e7e))) (q (q (w 0x15040838ddd1929 0x32542758032810f 0xc345d9875b080a 0x176c29a86dd0dc6) (w 0x216446e8a1f1a2a 0x134572885f14ee 0x1a743d887af0f6e 0x1cfc0998a230e0a)) (q (w 0x2fda019ca4d0b62 0x32545b18ddd10e6 0x28bc51a89b50b1e 0x1bc46e85350f56) (w 0x21c019814100ca 0x9c4e68043124a 0x28540cf85410d3a 0x16740998a2301e2))))) (q (q (q (q (w 0x3401b8a4d1206 0x249464d89b48067 0xcc1d68eff013a 0x3c450a819f149a) (w 0x240c0998a230e0a 0x292c5408a4c8067 0x4cc51181e10066 0x24a019c0271206)) (q (w 0x19046898345194e 0x329c65740438a82 0x7c5178e21068a 0x1c142a08043136a) (w 0x2c9200fc1331446 0xcea026c54114aa 0x21e02189b500f2 0x2934043837d1249))) (q (q (w 0x12141e040878356 0x1345fb8ca708ea 0x7c4928643136a 0x28542d08a4d1496) (w 0x285401980870d3a 0x384200fc037004e 0x9e1dd80f11876 0xce53f8f2d001d)) (q (w 0x103201bc00d04fd 0x344cd404d801a 0x2460068444810f 0x2d8a071c00d07b1) (w 0x3427740e7801a 0x3d60068cf681e7 0x324207cc00d1c89 0x341e140fd801a)))) (q (q (q (w 0x4a60068ad68217 0x22a099c00d057d 0x3401a408b801a 0x360068084806b) (w 0x9a037c06f0691 0x33846424085821e 0x4ee049807d02de 0x345200fc275003d)) (q (w 0x2b8468e413d90ea 0x14540cb41438252 0x77425785db1022 0x53e2d883f30332) (w 0xfe45908a95084d 0xdec683415f875e 0xebc5608b2082df 0x207a0bcc7030356))) (q (q (w 0x6cc23e81070192 0x19f42a083f30816 0x9a40988e2e8317 0x1c4c03c83f300c6) (w 0x4c61d7830b0e56 0x6564808eff1245 0x244c0b4c54102d1 0x27144e0867d06b6)) (q (w 0x65e010816f13a2 0x37e38f80df0efd 0x22820ccc62d1691 0x18b42f788cb00be) (w 0x190c48e405f8e56 0x17e381830b00be 0x26820cbc19701bd 0x26aa0b7c16f00b2))))))) (q (q (q (q (q (q (w 0x696120811b03ea 0x9d40cb816f01bd 0x39c27c8dfa82df 0x16742c78305058a) (w 0x6a62d088fa832f 0x65c50d87050542 0x5bc0108a3307e6 0x4cc20541b3803e)) (q (w 0x32da099c67d0a82 0x6ac0b489290256 0x6cc099801f02de 0x55a095c01f02de) (w 0x283450c818b032e 0x7c0b780210256 0x612095c01f01be 0x3cac25887c3073e))) (q (q (w 0x88c2d883f905d6 0x65c0b489ab1222 0x26b433e85550482 0x26e44d4802100b2) (w 0x4ac06f801f00b2 0x3aca06fc01f02de 0x9d406f412b80fe 0x4d41d68e0681bf)) (q (w 0x291c1a081971c16 0x292430381ab00f2 0x26ca099c0df1426 0x37c099813580b2) (w 0x174a06fc275003e 0x1dac11c4133827a 0xd0409ec7250e3e 0x4ce185813282df)))) (q (q (q (w 0x21bc2d785ed1ac5 0x2b3c400864f0512 0x19f4389830b0592 0xd5a0c2c6350422) (w 0x77c03682d50da6 0x1f94415818502c2 0x46c1858a1f0fd2 0x10041fd82110682)) (q (w 0x1b631a867d086a 0x298c54280bb0591 0x83c48240bb8e26 0x4cc5128e1300da) (w 0x323433e8a3d0aaa 0x1fbc0d889270a82 0x1b60108a310176 0x1b407885811209))) (q (q (w 0x6c44938541068a 0x5bc52780211462 0x1b606f801f0c0e 0x7c036813d080d) (w 0x1602036c0df0682 0x23ec48f8133868a 0xc2c51981c90c86 0x20bc327413d8a82)) (q (w 0xcac3f4865b02f6 0x1fbc1fd88070e82 0x10d41718cf31142 0xc2c33e872b0176) (w 0x84438183410236 0xe820b0c7170c6a 0x5be2c0820f1652 0x1834329829d120e))))) (q (q (q (q (w 0x289c0e58e1308e6 0x8409e827902c2 0x17a0b0c6070616 0x9e451388f90266) (w 0x842a08e13027a 0x7c0b080e901e2 0x17e03680df0c0e 0x494544820f11ed)) (q (w 0x282c48d87ef1c26 0x286413c824f0176 0xc2c0108275141a 0x1c7c3bb82388177) (w 0x2ec30341258e4a 0x37c00f806d00be 0x271478489ac80bf 0xdc44db406d8042))) (q (q (w 0x2ee3928197139e 0x28944d588c11385 0x150401a80ca8267 0x1b8c738885c806b) (w 0xd42348b5515b6 0x163c0078ddd0016 0x1c3c2eb89110b62 0x21cc0fd400b8a82)) (q (w 0x34ec27c803108ea 0xc140738ddd1bf6 0x16740b4800b0b1e 0x1504303867d0bae) (w 0x273c78489b68017 0x2e05d81330016 0x37ec102857f01dd 0x3bcc2c1847d104e)))) (q (q (q (w 0x1f7c57e8069103e 0x11a456d886710ba 0x2c0748b1f1a66 0x150405d813303c2) (w 0x1c3c30386350aaa 0x23044dc400b80da 0x2e0058a4f13a2 0xc6239816f1c25)) (q (w 0x76c0ef886b0105 0x191c373830d061e 0xc447681c91502 0x1dfc07483710236) (w 0x904392871f1c26 0x1c3c39f85d70aaa 0x78432a82848063 0xd478489c2806b))) (q (q (w 0x39a01ac72b0c6a 0x2fd4041c31d10da 0x34cc23a80f91106 0x344c01a80e9163e) (w 0x19f401885f5034a 0x1b431a85550042 0x2742018c5410c0e 0x2e005803119de)) (q (w 0x182a018c2751351 0x2c54680311d3a 0x8413a8a0c8063 0x2ee09289a880db) (w 0xbc45a853316c9 0x21a2017c63508ee 0x15a423e85a71bda 0x1bcc33e870f0ad6)))))) (q (q (q (q (q (w 0xcc23782010bda 0xdc44e0802f1a76 0x1c3c31a873f0e4a 0x124a017c6070cfa) (w 0xbc13a8035054e 0x184303806d0176 0x7c02f800b0062 0x36cc2df400b81be)) (q (w 0x107c1e3402f9af6 0x3cac0b489108063 0x26b40bc82db136e 0x34a019c0211366) (w 0x1c3c57e8a771c8e 0x65c3bf40358cfa 0x17e20f85d70e3e 0x5e426881a91461))) (q (q (w 0x2892036c0211436 0x238a05dc91d02d2 0x2412065c1690b42 0x134406589270086) (w 0xb6c79581790176 0xc4019805f00da 0x3f42d0819480db 0x248c02189008177)) (q (w 0x2ec5238f011502 0x1b402f8a2103c2 0x7c06f80310066 0x32dc52740338016) (w 0x17c5138db309a2 0x37c00580331492 0x9d43bf4033803e 0x17e20f871f032e)))) (q (q (q (w 0x8e44d4802f1355 0xa2c48d402f883e 0x5a450689d70c76 0x17c010827502ae) (w 0x7c06f800b0066 0x22841f3803480db 0x2c84785891d0c6a 0xebc395815f1436)) (q (w 0x1b420387031b66 0xc4010805f005e 0x2c019801f01be 0xcc0308033186a) (w 0x274432189128017 0x4c4518402f86f6 0x26a2018ca33135a 0xdcc50c84070262))) (q (q (w 0xce39285f91bf2 0x28344d687db123d 0x2c942cf8d42806b 0xd144778ca702ce) (w 0x2684185802f0392 0x5b402c85410e4a 0x2c34e820b13a2 0x167c041402f803e)) (q (w 0x23bc4f4809317e6 0x8e40f08d131502 0x150439285f51386 0x5b410580210072) (w 0x82c4e8802f0d3a 0x182c00f800b0d3a 0x7c005869d0416 0x24fc078809c805f))))) (q (q (q (q (w 0x26dc3828073120a 0x6ac2fc8a25149e 0x1b1a02fc03900b2 0x19ec29482711042) (w 0x9f430e80e70e7a 0x41c028804f17ea 0xc2403386f90282 0x1e6404083290006)) (q (w 0x22b42f781e703ca 0x337408f89ab1636 0x4c4387872b1642 0x10b415282c706fe) (w 0x1ec443588b30d5a 0x1a742aa83831026 0xe42fa811b0356 0x8402c85f90062))) (q (q (w 0xd1402f83af0e06 0x2a5c049404f8a82 0x34cc23a80730b4a 0xd1402780e9163e) (w 0x15042eb85f9191a 0x1fc0a788de809f 0xe7c16584ab0e62 0x43c28f84850756)) (q (w 0x26dc02f82eb15f2 0x293c51e83ff124e 0x13c02c811b0bf2 0x1e409c892880a3) (w 0x3c04488405f875e 0x13c028805f1372 0x17e401080590062 0xd9a018c0330356)))) (q (q (q (w 0x2e1c1ca8b27046a 0x2b9c0168105002a 0x2c9413e800f19ea 0x17e409383450086) (w 0x344c01080390bea 0x1a7410587250472 0x21b42e840158a82 0x24c5928ddd063a)) (q (w 0x3bfc48289e91982 0x344c2eb8a4f124e 0x3b43c640338a82 0x1f7c3cc8b1b00d2) (w 0x22b40f086310606 0x247448a891f02e2 0x3c0439580eb1642 0xdfc1d787030356))) (q (q (w 0xd0412080150066 0xe439285f50472 0x82c2fc80210aaa 0xce2eb80310d3a) (w 0x286448d832f1b51 0xebc3818275002a 0xc401985f9080e 0x2e00f800b005e)) (q (w 0xeec5448a9d17f1 0x281474a8a4a802b 0x2c2e6401f8016 0x11fc2db8004805f) (w 0x66c0a040058e56 0xd8c0328957020e 0xdbc11387b70116 0x2fe418489b5115a)))))))) (q (q (q (q (q (q (q (w 0x3c41dd80150082 0x5651186550e56 0xb9460e80131a69 0x17cc1f58dcd081e) (w 0x165c0044013844e 0xce00580dc8063 0x291452680151206 0x1f7400f873f0212)) (q (w 0x1cfc0848a23148a 0x166401d4015803e 0x541dd89030ae6 0x2734517800b140a) (w 0xa41694015803e 0x6641908dad1a52 0x4bc51186550bde 0x1cac39f8a390212))) (q (q (w 0x218443485b70c1e 0x281445088a714ee 0x288a01dc7030016 0xec020c8cb0212) (w 0x293400f80150e7e 0x299c020403b948a 0x5401d8c111166 0x7c39f800b140a)) (q (w 0x25200aca45149a 0x6dc01dc5951c12 0x2c5028573142a 0x249440d81d511ba) (w 0x2c843bd8a7b115a 0x1c0c00a841f075e 0x2814526801f0e7e 0x26c200aca450016)))) (q (q (q (w 0xe405a401f805e 0xea020c7790a62 0xbc50a8a930ef2 0xee4e6801502e6) (w 0x1940118e1f0955 0x8e0c489b5010a 0x1a6c25f873d170d 0x8c1b7808d0276)) (q (w 0x19e413682710532 0x24946e785f508da 0xe42cb8a4b0076 0x1b2c6d385991206) (w 0x28543bc853105fa 0x2c00a89cd005e 0x8c72f8af28047 0x285400a877905fa))) (q (q (w 0x2bca011c9cd005e 0x2c40de80950a0e 0x504037806511ba 0x78475a87f70f6a) (w 0x240c07881890046 0x292c01c85991446 0xbc50a85970ef2 0x273401d89250222)) (q (w 0x8e00a800b140a 0x1ec43818a67190d 0x22ac3cb81628077 0x13e2598089075e) (w 0x6dc04c80ab15e5 0x1e3c027405191ba 0x3a0a027c5b70b66 0xc3c4f78ddf18de))))) (q (q (q (q (w 0x8c1d6801501a2 0x1ac027405f81e2 0x3c401d8ea700ce 0x11d4511805f00a2) (w 0x155c642847308da 0x14c42dc89250e22 0x3a9c032872b0e06 0x28542cb8a4b0076)) (q (w 0x27b451c80150b56 0x8c047890301e2 0x2c6a01dc00b140a 0xec526404f83c2) (w 0xeb41f240338066 0x2cec526403b81e2 0xeb400f8a4b0e06 0x2f42028c9030046))) (q (q (w 0x12417085631082 0x4543f6814100ce 0x21fc4078e8f0f0e 0xfb401d80511516) (w 0x293456e8e6b07ee 0xcc34e8a3913da 0x3c401183ad011e 0x7c52587031206)) (q (w 0x2c50280391446 0xbc50a8599002a 0x12ac5988266802b 0x8e0c680d6803f) (w 0x11f42438c05145d 0x1dfa017ca3913da 0x74392871f0226 0xce2b980150016)))) (q (q (q (w 0x2201dc0590029 0x339c22940338066 0x16dc71940498b72 0x21a46088b170e86) (w 0x1fbc3cc8a77115a 0xc2c3818cf30652 0xd4a028c72b0cfa 0x196c57e8a771846)) (q (w 0x1f3c5c088110cba 0xfdc1f6872b05b6 0x113c00a405f9e16 0x1ddc0d040618066) (w 0xeec078805080cf 0x844e289d10236 0x2c03389bf1342 0x2a7a028c607002a))) (q (q (w 0x5400589bf0226 0x846fa89c480d3 0x384408b81b480d7 0x1582036c30b0422) (w 0x2682039c1e10b36 0x3c4035806d1bea 0x1a40108e4d0776 0x128a028c01500a2)) (q (w 0x11cc0ad89d10136 0x844e289bb0b16 0x270a034c0f1138e 0x844e2806900e6) (w 0x3c144df89c50e2a 0xec00a80210016 0x184019860700a2 0x269c01e8a088077)))))) (q (q (q (q (q (w 0x28ca01ec00b0d06 0x432028c9ad14a2 0x1ed44098141022e 0x12b4455838300ca) (w 0x162c239815b0256 0x26ac0128a2680cb 0x2904038802680d3 0x9408b83e91312)) (q (w 0xa013c19d0616 0x26e45ab80bd0902 0x10a44278027135e 0x79c40987fd10d6) (w 0xa5c2e182c10646 0x1a42f7862d0caa 0x3c40ce805100ca 0x107c1dd87030e7e))) (q (q (w 0x8401e8e4d0236 0xec03080150066 0x29240ce8a508007 0xec03080031366) (w 0x1632001c01500b2 0xec1dd80f1033a 0x412013c00300c2 0x3c281802d178e)) (q (w 0x16540a284ad0536 0x1c7c0ad85df0bd2 0x2882016c58b08e6 0x8c491802d009e) (w 0x1c0c39f8a490e56 0x9c50180f10776 0x2c030803b0006 0x52001c033002a)))) (q (q (q (w 0x9448340239bea 0x8447d805911da 0x18401188ef002a 0x9600189010066) (w 0xc9c483847d00bd 0x11cc016815b0946 0x23c400588f50b16 0x23bc1d7873f11fa)) (q (w 0x184019802308ae 0x23ec48080250c6a 0xe00a80210006 0x2200ec01d140d) (w 0x44c39240238ae6 0x9600a800b137e 0x9e03e80770125 0xca016c1230125))) (q (q (w 0x1e2001c0030b32 0x1644d340338356 0x9400a801d0066 0x37e44fc40338016) (w 0x5400180330077 0xce0058a090016 0x2c001803913f5 0x2b1c07080cc807b)) (q (w 0xb1c29a805b035e 0x204c0d6842d119e 0x2a0447a864116da 0x269c48c803d03c2) (w 0x27f400184dd1e02 0x6ac1d780330042 0x940058015003a 0xc01d800b1412))))) (q (q (q (q (w 0x101a005c00b002a 0x282a012c9a91af6 0x8a019c0391bf2 0xc00a800b1bf2) (w 0xc37f80d88007 0xc38383cc8017 0x18540298616802b 0xf62cb8a068077)) (q (w 0x27e2027c01b140d 0x167407240518036 0x16e01e89f880a7 0xc2bb800904ea) (w 0x18613a862080bf 0x2822018c5770061 0x36ec013406584ae 0x172406140698116))) (q (q (w 0xa035cd370b96 0x15d402f406d8aee 0x347c505405f8006 0x2542ca801880e3) (w 0x23ec03588f48033 0x172c09f406b91c6 0x1bfc023815080e7 0x6e400c40478006)) (q (w 0x1cac1dd806280f3 0x1f613a8ca280c7 0x1ae004859900d5 0x17c031807f80da) (w 0xd601a89fc8103 0x269c4fd836f0025 0x20e00d89bf0027 0x1954042c63905d9)))) (q (q (q (w 0x20401a80830113 0x17c03286ff0d3a 0x269a040c06d0006 0x6e00d89bf00ba) (w 0x24040807f00c6 0xc036806500be 0x18c078806a80c7 0x37644fd406380da)) (q (w 0x2b0c035c1d904ea 0x1954329889b0f32 0x2bf422d867d047e 0x1c2437f871d1122) (w 0xcaa03fc0030c66 0x11c15586e700d6 0x194c32a800900fe 0x19f43b6845b047e))) (q (q (w 0x224c533889b0f32 0x18cc38e889115fa 0x19400187090dfe 0x6e402040478006) (w 0x2413a89bf1232 0x1cfc02380418c0e 0x1ae13a8070808f 0x27e4038c5990d05)) (q (w 0x116c11f865500d6 0x17c03680470cfa 0x18cc38e889115fa 0xc03187090dfe) (w 0x1cfc00180650082 0x334a020c06d00be 0x102023cb890cbe 0x27fa020c0030aea))))))) (q (q (q (q (q (q (w 0x283c2ba806384ea 0x10603680030082 0x20c429f800101ed 0x1fac3f2845f0f96) (w 0x1c74308800b0c72 0x299c44888bb1796 0x298c5c685b515ca 0xc2c65e8cd70ffa)) (q (w 0x1cac00187070dfe 0xdbc5f380688003 0x27e44d4848b044e 0xbba005ca0d1382) (w 0x1a600186550c72 0x9d44df801313f9 0x1a7400186ff0112 0x1b402f80010016))) (q (q (w 0xbf458240018082 0x4c13a89be8027 0x2433d853100d7 0x32f45c688bb18da) (w 0x1fe00187070806 0x181c03f801b0015 0x1b402f80030002 0x74c5ef40018082)) (q (w 0x2bf453b8bcb1de6 0x224c448879f14ce 0x1a74319876d0e3a 0x1cac00187070dfe) (w 0x31b433d806a8017 0x100c65e8b8d1176 0x6c29880030e0e 0x400586070012)))) (q (q (q (w 0x104036805f0006 0x2e03280028003 0x10602882751411 0x6001800100c9) (w 0x1b40008063141d 0xa000c0030aea 0x1aa40c840518aea 0xcdc1fc89410d3e)) (q (w 0x1c1c1d786ff0326 0x1c2031c72b0006 0x1b4004805104ea 0xebc37f8da880d7) (w 0x2c6a038c19d0006 0xc37f807d03b2 0x14402f8001075e 0x162c054407d80d6))) (q (q (w 0x1f40348a031a12 0x15f43958035044e 0xc37f819d013a 0x1840388275075e) (w 0x4035805100da 0x18bc27a403580be 0x1b52034c003075e 0xe42398a03071e)) (q (w 0x9d401a806913f6 0x1ac00186ff0e0e 0x24028805f0002 0x1b4028804100da) (w 0x61c00c40018006 0xb6c03188c31232 0xe4501877b0c7e 0x107c1d7838b13f6))))) (q (q (q (q (w 0x1c1c39f86ff0e36 0x188201ac2750006 0x1de4303863f002a 0xc48c81b90032) (w 0x17c0008035137e 0x18fc2fd401584ea 0x1c1c37f86010036 0x17c00080350006)) (q (w 0x613a8621002a 0x400ac5770011 0x2c00185750006 0x24a000c0030aea) (w 0x39c2e5817f0736 0x154c2c7805308ea 0x11d404940038a82 0x2e0138c8518de))) (q (q (w 0x167c2c88345001d 0x370c133400f8a82 0xa00dc36504ca 0x15d402740038b3a) (w 0x404b40318062 0x123417484a8806b 0x1060008473018e 0x36a027ccaf1249)) (q (w 0xdd40dd40518002 0xe4122405f8002 0x142031c575002a 0xfc00a80630d3a) (w 0x16c40ae403f8002 0x1a601a803e80c7 0x1a41088039026d 0x8402089fd134e)))) (q (q (q (w 0x314c01f4069807e 0x1a402089bf0002 0xe402880228083 0x1c9401f40398082) (w 0x1460c089188083 0xe401f836d0081 0x14413b40398002 0x282458583e707f2)) (q (w 0x4015802113fa 0x1d403d8092807f 0x14600081f88083 0xcca034c0010631) (w 0x419c406b8002 0x1c600082f280db 0xe2203dc0011a71 0x419e407d8002))) (q (q (w 0x206000833e80ff 0x3ea041c0010201 0x408140898002 0x25600081e88117) (w 0xc5a04bc0010629 0x44f540998002 0x27600083d68137 0xfba054c00104ed)) (q (w 0x413540b18002 0x21e0008086816b 0x1022048c0010121 0x420c40bb8002) (w 0x30e000845c817b 0x126a063c0010905 0x424b40cb8002 0x34600080e2819b)))))) (q (q (q (q (q (w 0x28a069c0010981 0x423d40a38002 0x366000816a81af 0x13f206dc00101e5) (w 0x40ac40dd8002 0x386000852c81bf 0xdb2071c00105fd 0x416140e58002)) (q (w 0x3b6000810a81cf 0xdd2077c00104e5 0x40f940f18002 0xae000802a81e7) (w 0x7b207bc00106d5 0x406240f98002 0x30600080c0818b 0x32067c001019d))) (q (q (w 0x76403f40018002 0x1fe07880ec801b 0x1b207dc71318d5 0x101c525410181ce) (w 0x4161688a048207 0x26d2083cbad0469 0x292a084c7070e26 0x2e43d2410b8aee)) (q (w 0x5dc3c387ed05c2 0x2e343e38b5d1986 0x12bc45d83b31022 0x16c45328063045e) (w 0x28e449283f3021e 0x4243958017136a 0x38c4af40638356 0x147c24284ab04b6)))) (q (q (q (w 0x38741ce80d9192a 0x43c2d884af1022 0x5c4da8a45124a 0x325205cc0630216) (w 0x364094895f1da2 0x204470e839d01c2 0x16c403184af0216 0x26d45228925021e)) (q (w 0xe406680b9002e 0x18c2bb8a0480c7 0x24a031c0091aca 0x22403980d9155e) (w 0x24ca001c0030b3a 0x240c525872b0e02 0xe4511800f0006 0x5c4da83f3001f))) (q (q (w 0x54502406380c6 0x26fa031c06300e7 0x2403189cd002e 0x48452a8d0a802f) (w 0x150406c8d130126 0x384051809280c7 0x323406d8cf48173 0x9f45fa80fd0086)) (q (w 0x24a021c541024e 0x18a06dc0890116 0x3cc03540438086 0x10c00b40638116) (w 0x13c40e6401780e6 0x2e343e3838702ee 0x363425880c91176 0x28bc097867d0bde))))) (q (q (q (q (w 0xe41f98a231472 0x34dc7738d3c8193 0x33408489570192 0x2d7416b89dd11ba) (w 0x12bc4088e1d0356 0x24944da810f0b62 0x26d41f9800f0072 0x240398017002a)) (q (w 0x3c6b289c0801f 0xa0a007c0730086 0x15043de401781e2 0xc078809b01c2) (w 0x364094805310f2 0x3c404d80e1004e 0x9e07980808007 0x88400b40438126))) (q (q (w 0x405c405380ee 0x1ce0788097019e 0x9a04dc15519e9 0x10a013c0930116) (w 0x20c080404381c2 0x9e07080268117 0x5e03b8229002d 0x3e404c8053006d)) (q (w 0x17c073808b0086 0x1f8a01bc0f10106 0x13b4330865f013e 0x1f1c53381770e82) (w 0x36d445d88b3028e 0x43c2018a65031e 0x67c380872b0b62 0x3644af81428087)))) (q (q (q (w 0x22404d80d680a7 0x10c4928caf00a6 0x27b452280371206 0x15045258a231472) (w 0x285403989b501b2 0x299402740378072 0x22845178a771c42 0x26d401b87f103ea)) (q (w 0x288c51c89ed00e6 0x3c06c8a4b0e56 0xe400a8a05142a 0xe400a8a15019a) (w 0x3340398002806f 0xdc00a8a05142a 0xe01a8039001e 0x3e1b1822501b5))) (q (q (w 0xe00180390199 0x2200ac28d0405 0x84431140038006 0x87c20b83648013) (w 0x8945e1403781ee 0x8c001404381ee 0x25c00780dc8007 0x13e13a8002801f)) (q (w 0xda029c03913f6 0x18c0688641005a 0x15d4029402d812e 0xc2eb803280a7) (w 0xe451080531446 0x18bc37e80468067 0x10740624047959a 0x11c59b405380fa))))))))) (q (q (q (q (q (q (q (w 0xab43738311050e 0x3ec32285bb0b6a 0x46c1c981490f0a 0x217c44d8b8d0682) (w 0x1bf438e889314ce 0x11e39587070066 0xf6027803d0005 0x23d40e2819d03c5)) (q (w 0xcc37e80030b32 0x17e02789bf007a 0x5c039c087004d 0x4c4fe80f10d1e) (w 0x2464023862f0c7a 0x1de4019853100f2 0xc2eb805f00b6 0x165c0014013809e))) (q (q (w 0x5940308002802f 0x16e2cc8002808f 0x13c4df80470079 0x166404480bc808f) (w 0x3dc113835f0016 0x11c317863d13fa 0x269c04b80330006 0x13c01e873f0026)) (q (w 0x13c00989a700ba 0x914001400b8006 0x1a2005c00b0027 0x2812023c0a30406) (w 0xc027800b1bf2 0x4e2ba800b8026 0x1c04481808f1aad 0x292c00185990066)))) (q (q (q (w 0x273402ec0030b2e 0x4c07b89b501e2 0x18621d800280bf 0x240a044c01300b9) (w 0xe741da806d0106 0x89403b801a8117 0x2ec0a980d68037 0x18c01380db0126)) (q (w 0x24946e3800e8137 0x25c031808b15da 0x17c0308089136a 0x1b32007c00b0026) (w 0xe400185311042 0x1cfc1a080530113 0x1fc17e877900c2 0x1f401340538006))) (q (q (w 0xc3bc808d0112 0x273402989b505fa 0x17c030873f001e 0x1de403c400f8026) (w 0x17e03d80ec80a7 0x176009805d1369 0x22ea03ec03914ad 0x1a343b28a2f014e)) (q (w 0x1654579807d0cf6 0x292c39587790e22 0x100c00585b90b2e 0x2494298800f136a) (w 0x4c02e89cd0006 0x4c02e89cd00a6 0xed457640538006 0x16c48185971496))))) (q (q (q (q (w 0x1764e689250006 0x21c220821b1c35 0xec4037407d8072 0x80c07482f70532) (w 0x1f406180c70146 0x16e4388859515e6 0x292c395807b0222 0x2440de88dd0b2e)) (q (w 0x3c04b805d0ef2 0x14c4009892500a6 0x1be01c80030016 0x28c22682f70405) (w 0x1654579807d0186 0x1ec298806f07ce 0x1743bc80910b2e 0xc029800f012e))) (q (q (w 0x17601c80130016 0x1be019870101d5 0xf7c2fb407d876a 0x263a03fc3b50e56) (w 0x2c4c4568dc71036 0x6dc5798b210156 0x1f41f3807f11ba 0x165c5258701076a)) (q (w 0xcc29885991206 0x17c4e6802b001e 0x14c009800300ba 0x26a007c0031bf2) (w 0x18c0168dc70036 0x33a40054013812e 0x385c480401b801e 0xd1c53185991022)))) (q (q (q (w 0x16fc0108a2d0422 0x45c00d8003002e 0xd41f9800b001e 0x3c09a800b8036) (w 0x20c036402d8036 0xed4015806e8067 0x2c4d985991202 0xc00b85bf001e)) (q (w 0x41c05c40538036 0x25c01080d306be 0xf9c029405d81ca 0x5c20f859900ba) (w 0x2c4d9801b0006 0x3c303802d001e 0x2c33e80088017 0xe44d58a1b0013))) (q (q (w 0x2463984da801f 0xea004c00b05b6 0x17bc42781fd0c96 0x2bf4449885f0cfa) (w 0x2264440889114ee 0x6e0058707008a 0x195438080851409 0x13c4fd800b007a)) (q (w 0x139c0e6402d8072 0x2b40d382d70746 0x17bc799825309c2 0x844fe867d0c5a) (w 0xf43958655005a 0x13c4ff89fb0016 0x13c4d3803907e6 0x4b402b8266805b)))))) (q (q (q (q (q (w 0x10ac1ce82c700da 0xd8c1f380f515b2 0x6c4fe822706be 0x18e438e889b1036) (w 0x281406087070dfa 0x27ec005801d140e 0x25c1a0804f13fe 0xe401680f70056)) (q (w 0xe7401981c48037 0x25c20f863905f2 0x1954380802d01ee 0x13c4fd800b0036) (w 0xecc0d1401d8072 0xf9c5ba84e10746 0x94c627820906be 0x1c3c33e862d0bde))) (q (q (w 0x1c0432a801d020a 0x2c07b801b0e56 0xd0402789ff13f6 0xe4016802b012e) (w 0x13c15889fa8037 0xe401e800b0036 0x2fc1ce80b4803b 0x745028105007e)) (q (w 0xb400d82db007a 0xe4005804f13f6 0x1e1c3e480948037 0x1c0433e83da803b) (w 0x212016c00b0caa 0x13c4fd86550e02 0xce01c803d0016 0x414387802d00cd)))) (q (q (q (w 0x27ec4df8033140a 0x6c001803d009e 0xa400e401b8072 0xce2ba801a803b) (w 0x28c03480150195 0x5601c807b012e 0xee00d89e70015 0x286c0058635001d)) (q (w 0xe40198a230042 0xe40198a23006a 0x123c00f83c8801f 0x1dc005869d0452) (w 0x20ec0148006803f 0x146408c83210bfa 0xb7c6948b8d10be 0x13840d388bb1166))) (q (q (w 0xc2eb83f31a32 0x1432a87010e56 0x3ccc24085ef0cfa 0x2dd2002c01b0016) (w 0x16c481808f076a 0x1c0439589b507e6 0xcc00b81030caa 0x3c00580030bae)) (q (w 0x31cc0ce81fe800f 0x18b4002402991f6 0x1c441f981170052 0xcc08186550036) (w 0x1600580030bae 0x2fc79980a10159 0x31c44d789ad07a6 0x1c010805b000a))))) (q (q (q (q (w 0xc2eb80170206 0x46c019801b0016 0x16640044005801e 0xcc081800b0c76) (w 0x1e00180210bae 0x85c15a8b891cf1 0x94c0ba8295017e 0x26bc4d6867d0bde)) (q (w 0x46c3888021000e 0x3c32a87010e56 0x175c01980170206 0x1400d800b05b6) (w 0xed474840078006 0x40c00389b509b6 0x3c00282db002e 0xcc00580030bae))) (q (q (w 0x1e0198060800b 0x19f40ba801d1819 0x3bc45940098016 0xb1c22583e714de) (w 0xea41de8a930012 0xc2eb839d0076 0x1c044e680f11472 0x288c31682b90caa)) (q (w 0x14003872b0016 0x2601c8033136a 0xd0c57e855f1069 0x3541e988a1114e) (w 0x17bc0048bf9015a 0x1c44005867d0c5a 0x1c044da872b0036 0xe400380331446)))) (q (q (q (w 0xe7400f80268013 0x16644818009145e 0xc00289cd01e2 0x1a4c059400f8066) (w 0x38242f28af3090e 0x21c01980030b2a 0x249400c801f004e 0x228453b8c091526)) (q (w 0x24517800f17f2 0xc2eb85991206 0x26d451180070016 0xcc4e680f10036) (w 0x2601a8039000a 0x14cc052807517b5 0x2ac5de8040801f 0x38240f88e551626))) (q (q (w 0x2c34e858b0b2a 0x2a00bc0030066 0x19ec10e401d9856 0x7c4057850b0096) (w 0x1a74234846d1c12 0x2c60b80331446 0xa601c80030b16 0x15402b85df0305)) (q (w 0xc00c8029094a 0x2c01988dd05ba 0x1954380801c807b 0x123c01e401d8016) (w 0x37c00684f2807b 0x232c4568b8d0fbe 0x36c2ca81f1005e 0x74286858b007a))))))) (q (q (q (q (q (w 0x10fc00b88dd05ba 0x1a7400c8437088e 0x45c0058c170e22 0x166401d89250036) (w 0xe40198a230006 0x3840288092801b 0x36c219804d0102 0x2374007c00f002e)) (q (w 0xcc00582c705ba 0x382200bc0030032 0x15402b817d0b2a 0xf47018029094a) (w 0x162c0198011091e 0x76403540118006 0x2e343ef80df09e6 0x7c401788cb115a))) (q (q (w 0x162c00880db0b2a 0x1a7446e801d0a1a 0x45c0058c170e22 0x288c01d89250036) (w 0x4601c80030066 0x3e001800f0031 0x2aec2218099008d 0x4405b800f05ea)) (q (w 0x249400c800d002e 0x175c2cc803b1526 0x1c440168a2f139a 0x288c00180090036) (w 0xe40198005000e 0x270c01689c4801b 0x24002801b0e22 0xe40068021000e)))) (q (q (q (w 0x286c10a891c801f 0x4601c801b0016 0x4401d802d123d 0x2400d871100f2) (w 0x3c3bb8021000e 0xa52006c003001a 0x1ddc4d680250092 0x26844d5802100e2)) (q (w 0x14004800d136a 0x6c00580030bae 0xa002c0390066 0x2492004c03307fa) (w 0x107c045814b0026 0xcc511801b0016 0x3dc04b80090e7e 0x272006c039000a))) (q (q (w 0x2f7c1ce88b31c92 0x1c04395800501aa 0x288c00580090caa 0x9a007c0390066) (w 0x1407b801f0002 0x10c01b80728003 0x16e449284111b8e 0x27340008a2f001e)) (q (w 0x18c019801b001a 0x600280f7012e 0x2432a870107b9 0x2c00080331446) (w 0xb6c1f1400d8072 0x4004801b0016 0x31ec11e88b2801f 0x2e40ec8edf07ce))))) (q (q (q (q (w 0x1ec22880870186 0x195404b800f139a 0x40058c171446 0x28bc00d8009000a) (w 0x3e01c8033001a 0xed40a68a9517f1 0x2c00480331446 0x52004c0390002)) (q (w 0x2a4c03d8451010e 0x25c00185d7139a 0x345178001000a 0x6019800f124a) (w 0xcc00080091d21 0x1402c80018006 0x205441b80b08013 0xe745d687cf01fe))) (q (q (w 0x247408e8093016a 0xd7c1048235113e 0x2c2c1f380a901a6 0x39401080970c6a) (w 0x306420f873f0002 0x6c004800b05b6 0xe4002802b000e 0x31cc1f38b74801b)) (q (w 0x1cac39f805b00ba 0x14015841f0012 0x3450d86550e02 0x1c00580010042) (w 0x3c14001400d8072 0x22001c0050002 0x270c32a870107ba 0x1c005800d0006)))) (q (q (w 0x3400189c50072 0x194000c0010042 0xe0008a4d0aea 0xdfc5244005806a) (w 0x9d479340078002 0xd2c52640098002 0x1c50c8a490012 0x8c06640078002)) (q (w 0xe400080051432 0x24018843a8013 0x46f18a268017 0x2c0048039000a) (w 0x600089d1000e 0x40388a9f0011 0x6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h12 h28 h44 h64 h76 h100 h106 h110 h116 h122 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,Z4128,Z930,Z930⟩,Z1571,Z2566⟩,⟨⟨(R Z188 u76 76),Z3829,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1077 21),Z1785,Z2813⟩,⟨⟨(R u106 Z504 106),Z3957,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1228,(R u101 Z1996 101),(R u57 Z2951 57)⟩,⟨⟨Z774,Z4032,Z774,Z774⟩,(R Z1445 u76 76),(R u110 (R u101 Z2307 101) 110),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z968,Z4144,Z968,Z968⟩,Z1608,Z2639⟩,⟨⟨(R Z323 u5 5),Z3873,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1129,(R u100 Z1857 100),Z2862⟩,⟨⟨Z554,Z3976,Z554,Z554⟩,Z1282,(R u100 Z2044 100),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z791,Z4050,Z791,Z791⟩,Z1503,(R u110 (R u106 Z2374 106) 110),Z3372⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z996,(R Z4160 u127 127),Z996,Z996⟩,Z1646,Z2700⟩,⟨⟨Z396,Z3898,Z396,Z396⟩,(R u85 Z1170 85),(R u101 Z1896 101),Z2905⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3997,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1341,(R u121 (R u106 Z2093 106) 121),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z826 u76 76),Z4070,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1525,Z2412,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3778,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1037 u116 116),(R u101 (R u65 Z1692 65) 101),Z2771⟩,⟨⟨(R u65 Z446 65),(R Z3917 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1205,(R u110 (R u101 Z1940 101) 110),(R u57 Z2924 57)⟩,⟨⟨(R Z695 u46 46),Z4014,(R Z695 u46 46),(R Z695 u46 46)⟩,(R Z1390 u123 123),Z2188,(R Z3235 u64 64)⟩,⟨⟨Z898,Z4090,Z898,Z898⟩,Z1549,(R u110 Z2465 110),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R Z4132 u127 127),Z936,Z936⟩,Z1579,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z262,Z3835,Z262,Z262⟩,(R u21 Z1083 21),(R u100 Z1798 100),Z2824⟩,⟨⟨(R u12 Z513 12),Z3961,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1235,(R u101 Z2000 101),(R u57 Z3001 57)⟩,⟨⟨(R u12 Z778 12),Z4036,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u21 Z1461 21),(R u101 Z2317 101),Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,Z4148,Z972,Z972⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,(R u21 Z1133 21),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2872⟩,⟨⟨Z558,(R Z3980 u127 127),Z558,Z558⟩,(R Z1311 u28 28),(R u100 Z2049 100),Z3105⟩,⟨⟨(R u12 Z795 12),Z4056,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1510,Z2385,Z3388⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1013 u28 28),(R Z4164 u127 127),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1651,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z402,Z3902,Z402,Z402⟩,Z1187,Z1905,Z2909⟩,⟨⟨(R Z643 u5 5),Z4001,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1363 u28 28),(R u121 Z2106 121),(R Z3183 u46 46)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4074,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1532,Z2421,Z3488⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3784,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1041 u116 116),Z1712,Z2792⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,Z1215,(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨⟨(R u110 Z710 110),Z4018,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1421,(R (R Z2219 u108 108) u123 123),Z3302⟩,⟨⟨Z904,Z4095,Z904,Z904⟩,Z1554,(R u110 Z2477 110),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z4136,Z945,Z945⟩,Z1585,Z2604⟩,⟨⟨Z285,Z3858,Z285,Z285⟩,(R u85 Z1105 85),Z1808,Z2842⟩,⟨⟨(R u12 Z519 12),Z3965,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u57 Z1248 57),Z2020,(R u57 Z3011 57)⟩,⟨⟨(R u12 Z782 12),Z4042,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u85 Z1484 85),(R u110 (R u106 Z2362 106) 110),Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,Z4152,Z983,Z983⟩,Z1635,Z2651⟩,⟨⟨Z345,Z3881,Z345,Z345⟩,(R u21 Z1145 21),(R u37 Z1879 37),(R Z2884 u64 64)⟩,⟨⟨(R u12 Z566 12),Z3984,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1316,(R u100 Z2054 100),(R u57 Z3117 57)⟩,⟨⟨Z806,Z4060,Z806,Z806⟩,Z1514,Z2392,Z3433⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1020,Z1656,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z406,Z3909,Z406,Z406⟩,Z1191,(R u37 Z1911 37),(R u57 Z2915 57)⟩,⟨⟨Z648,Z4006,Z648,Z648⟩,Z1367,(R u110 (R u106 Z2161 106) 110),(R u110 Z3198 110)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4078 u127 127),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1539,(R Z2432 u127 127),Z3501⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3792,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1062 85),(R u100 Z1751 100),Z2797⟩,⟨⟨(R u12 Z471 12),Z3947,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1219,(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z718,Z4024,Z718,Z718⟩,Z1427,(R u44 Z2229 44),Z3306⟩,⟨⟨Z922,Z4099,Z922,Z922⟩,Z1559,Z2511,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z957,(R Z4140 u127 127),Z957,Z957⟩,(R Z1601 u127 127),Z2618⟩,⟨⟨(R Z298 u69 69),Z3862,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),Z1817,(R Z2856 u127 127)⟩,⟨⟨Z528,Z3971,Z528,Z528⟩,(R u121 Z1271 121),(R Z2033 u36 36),(R u57 Z3015 57)⟩,⟨⟨Z787,Z4046,Z787,Z787⟩,(R u85 Z1493 85),(R u110 (R u106 Z2368 106) 110),Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z4156,Z989,Z989⟩,Z1640,Z2658⟩,⟨⟨Z363,Z3885,Z363,Z363⟩,(R u85 Z1159 85),(R u101 Z1891 101),Z2893⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z3988,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1337 u122 122),Z2061,(R u121 Z3138 121)⟩,⟨⟨Z813,(R Z4064 u127 127),Z813,Z813⟩,Z1518,Z2401,Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,(R u37 (R u1 Z1666 1) 37),Z2766⟩,⟨⟨(R u65 Z434 65),Z3913,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨(R Z669 u69 69),Z4010,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1375,(R u44 Z2175 44),Z3231⟩,⟨⟨Z883,Z4086,Z883,Z883⟩,Z1543,(R u44 Z2440 44),Z3510⟩⟩,⟨⟨⟨Z179,Z3825,Z179,Z179⟩,(R u85 Z1068 85),(R u106 Z1755 106),Z2804⟩,⟨⟨(R u106 Z492 106),Z3953,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1224,(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z768,Z4028,Z768,Z768⟩,Z1435,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3310⟩,⟨⟨Z926,Z4124,Z926,Z926⟩,Z1563,Z2554,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,Z4129,Z932,Z932⟩,Z1572,Z2567⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,(R u21 Z1078 21),(R Z1787 u36 36),Z2814⟩,⟨⟨(R u106 Z505 106),Z3958,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1229,(R u101 Z1997 101),(R u57 Z2953 57)⟩,⟨⟨Z775,(R Z4033 u127 127),Z775,Z775⟩,(R Z1446 u76 76),(R u110 (R u101 Z2310 101) 110),Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z4145,Z969,Z969⟩,Z1609,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z326 u5 5),Z3874,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1130 21),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2863⟩,⟨⟨Z555,Z3977,Z555,Z555⟩,Z1288,Z2045,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z792,Z4051,Z792,Z792⟩,Z1504,(R u110 Z2375 110),Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,(R Z4161 u127 127),Z1002,Z1002⟩,Z1647,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z399,Z3899,Z399,Z399⟩,(R u85 Z1171 85),(R u101 Z1898 101),(R Z2906 u116 116)⟩,⟨⟨Z619,Z3998,Z619,Z619⟩,Z1352,(R u121 (R u106 Z2096 106) 121),(R Z3180 u64 64)⟩,⟨⟨(R Z828 u76 76),Z4071,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1527,Z2413,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1038 u116 116),(R u101 (R u65 Z1698 65) 101),Z2777⟩,⟨⟨(R u65 Z447 65),Z3940,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1206,(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨(R Z697 u46 46),(R Z4015 u127 127),(R Z697 u46 46),(R Z697 u46 46)⟩,(R Z1391 u123 123),Z2196,(R Z3236 u64 64)⟩,⟨⟨Z899,Z4092,Z899,Z899⟩,Z1550,Z2469,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z4133,Z941,Z941⟩,Z1580,(R Z2592 u122 122)⟩,⟨⟨(R Z270 u5 5),Z3837,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),(R u100 Z1799 100),Z2829⟩,⟨⟨(R u12 Z515 12),Z3962,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u57 Z1239 57),Z2009,(R u57 Z3002 57)⟩,⟨⟨Z779,Z4037,Z779,Z779⟩,(R u85 Z1475 85),(R u110 (R u106 Z2356 106) 110),Z3322⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,Z4149,Z979,Z979⟩,(R (R Z1631 u28 28) u64 64),(R Z2646 u123 123)⟩,⟨⟨Z335,Z3878,Z335,Z335⟩,(R u21 Z1140 21),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2875⟩,⟨⟨(R Z559 u76 76),Z3981,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1312 u28 28),(R u100 Z2050 100),(R u57 Z3106 57)⟩,⟨⟨(R u12 Z796 12),Z4057,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1511,Z2388,Z3390⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3752,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1014 u28 28),Z4165,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1653,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,Z3903,Z403,Z403⟩,Z1188,(R u37 Z1906 37),(R Z2910 u116 116)⟩,⟨⟨(R Z644 u5 5),Z4002,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1364 u28 28),(R u121 Z2109 121),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4075,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1533,Z2426,Z3491⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3786,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1734 u36 36) u42 42),Z2794⟩,⟨⟨(R u12 Z460 12),Z3944,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1216,(R u37 Z1961 37),(R u57 Z2929 57)⟩,⟨⟨(R u110 Z713 110),Z4019,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1422,(R (R Z2220 u108 108) u123 123),Z3303⟩,⟨⟨Z906,Z4096,Z906,Z906⟩,Z1556,(R Z2486 u108 108),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z946,Z4137,Z946,Z946⟩,Z1587,Z2610⟩,⟨⟨Z287,Z3859,Z287,Z287⟩,(R u85 Z1106 85),Z1809,Z2851⟩,⟨⟨(R u12 Z520 12),Z3966,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u57 Z1251 57),Z2025,(R u57 Z3012 57)⟩,⟨⟨(R u12 Z783 12),Z4043,(R u12 Z783 12),(R u12 Z783 12)⟩,(R u85 Z1487 85),(R u110 Z2365 110),Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,(R Z4153 u127 127),Z984,Z984⟩,Z1636,Z2652⟩,⟨⟨Z346,Z3882,Z346,Z346⟩,(R u85 Z1156 85),(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64)⟩,⟨⟨(R u12 Z567 12),Z3985,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1326,(R u100 Z2055 100),(R u57 Z3118 57)⟩,⟨⟨Z807,Z4061,Z807,Z807⟩,Z1515,Z2394,Z3434⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,Z1657,Z2753⟩,⟨⟨(R u1 Z408 1),Z3910,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1193,(R u37 Z1915 37),(R u57 Z2916 57)⟩,⟨⟨Z656,Z4007,Z656,Z656⟩,Z1369,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u110 Z3200 110)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4083,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1540,(R Z2433 u127 127),Z3505⟩⟩,⟨⟨⟨Z173,Z3817,Z173,Z173⟩,(R u85 Z1064 85),(R u106 (R u100 Z1752 100) 106),Z2798⟩,⟨⟨(R u12 Z473 12),Z3948,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1220,(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨Z724,Z4025,Z724,Z724⟩,Z1429,(R u44 (R u12 Z2230 12) 44),Z3307⟩,⟨⟨Z923,Z4100,Z923,Z923⟩,Z1560,(R u121 Z2516 121),Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3619,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z959,Z4141,Z959,Z959⟩,(R Z1603 u127 127),Z2619⟩,⟨⟨Z305,Z3864,Z305,Z305⟩,(R u85 Z1110 85),(R u100 Z1845 100),(R Z2858 u127 127)⟩,⟨⟨Z531,Z3972,Z531,Z531⟩,(R u121 Z1274 121),(R Z2034 u36 36),Z3052⟩,⟨⟨(R u12 Z788 12),Z4047,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1496,(R u110 Z2370 110),Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,Z4157,Z990,Z990⟩,Z1641,Z2660⟩,⟨⟨Z374,Z3886,Z374,Z374⟩,(R u85 Z1166 85),(R u101 Z1892 101),Z2894⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3990,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1338 u122 122),Z2064,(R u121 Z3150 121)⟩,⟨⟨Z819,Z4065,Z819,Z819⟩,Z1519,Z2402,Z3447⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,(R u37 (R u1 Z1672 1) 37),Z2767⟩,⟨⟨(R u65 Z437 65),Z3914,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1200,(R u110 (R u101 Z1936 101) 110),(R u57 Z2921 57)⟩,⟨⟨Z671,Z4011,Z671,Z671⟩,Z1379,(R u44 Z2177 44),(R Z3232 u64 64)⟩,⟨⟨Z894,Z4087,Z894,Z894⟩,Z1544,(R (R Z2459 u46 46) u64 64),Z3512⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3826,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1069 85),(R u106 Z1758 106),Z2806⟩,⟨⟨(R u106 Z495 106),Z3954,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1225,(R u101 Z1987 101),(R u57 Z2947 57)⟩,⟨⟨Z771,Z4029,Z771,Z771⟩,Z1438,Z2276,(R Z3312 u127 127)⟩,⟨⟨Z927,Z4125,Z927,Z927⟩,Z1566,Z2562,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,Z4130,Z933,Z933⟩,Z1573,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z258,Z3832,Z258,Z258⟩,(R u21 Z1080 21),(R u100 Z1796 100),Z2815⟩,⟨⟨(R Z506 u76 76),Z3959,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1230,(R u101 Z1998 101),(R u57 Z2955 57)⟩,⟨⟨Z776,Z4034,Z776,Z776⟩,(R u21 Z1449 21),(R u110 (R u101 Z2311 101) 110),Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,Z4146,Z970,Z970⟩,Z1620,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z331,Z3875,Z331,Z331⟩,(R u21 Z1131 21),(R (R u100 Z1866 100) u108 108),Z2866⟩,⟨⟨Z556,Z3978,Z556,Z556⟩,(R Z1309 u28 28),Z2047,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z793,Z4052,Z793,Z793⟩,Z1506,(R u110 Z2379 110),Z3384⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1010 u28 28),Z4162,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1649,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,Z3900,Z400,Z400⟩,Z1180,(R u101 Z1901 101),(R Z2907 u116 116)⟩,⟨⟨Z621,Z3999,Z621,Z621⟩,Z1358,(R u121 (R u106 Z2100 106) 121),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z829 u76 76),Z4072,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1529,Z2415,Z3465⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,(R Z1039 u116 116),(R u101 (R u65 Z1703 65) 101),Z2790⟩,⟨⟨(R u65 Z449 65),Z3941,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1213,Z1958,(R u57 Z2926 57)⟩,⟨⟨(R u110 Z704 110),(R Z4016 u127 127),(R u110 Z704 110),(R u110 Z704 110)⟩,(R Z1392 u123 123),Z2214,Z3237⟩,⟨⟨Z901,Z4093,Z901,Z901⟩,Z1552,(R u110 Z2475 110),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z4134,Z943,Z943⟩,Z1582,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z272 u5 5),Z3841,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1103 85),(R u100 Z1800 100),Z2838⟩,⟨⟨(R u12 Z517 12),Z3963,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u57 Z1242 57),Z2011,(R u57 Z3003 57)⟩,⟨⟨Z780,Z4040,Z780,Z780⟩,(R u85 Z1481 85),(R u110 Z2358 110),Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,Z4150,Z980,Z980⟩,(R (R Z1632 u28 28) u64 64),Z2648⟩,⟨⟨Z336,Z3879,Z336,Z336⟩,(R u21 Z1142 21),(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2880 u64 64)⟩,⟨⟨(R Z560 u76 76),Z3982,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1313,Z2051,(R u57 Z3111 57)⟩,⟨⟨Z797,Z4058,Z797,Z797⟩,Z1512,Z2389,Z3395⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3753,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1015 u28 28),(R Z4166 u127 127),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1654,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z3905,Z404,Z404⟩,Z1189,(R u37 Z1908 37),(R Z2911 u116 116)⟩,⟨⟨Z645,Z4003,Z645,Z645⟩,(R Z1365 u28 28),(R u110 (R u106 Z2148 106) 110),(R u110 Z3187 110)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4076,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1537,(R Z2429 u127 127),Z3495⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3787,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1060 85),(R u106 (R u100 Z1749 100) 106),Z2795⟩,⟨⟨(R u12 Z462 12),Z3945,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1217,(R u37 Z1962 37),(R u121 Z2939 121)⟩,⟨⟨(R u110 Z715 110),Z4020,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1424,(R (R Z2221 u108 108) u123 123),Z3304⟩,⟨⟨Z920,Z4097,Z920,Z920⟩,Z1557,Z2488,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z4138,Z954,Z954⟩,Z1591,Z2615⟩,⟨⟨Z288,Z3860,Z288,Z288⟩,(R u85 Z1107 85),Z1810,(R Z2853 u127 127)⟩,⟨⟨(R u12 Z521 12),Z3967,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u121 Z1265 121),Z2026,(R u57 Z3013 57)⟩,⟨⟨(R u12 Z784 12),Z4044,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u85 Z1488 85),(R u110 (R u106 Z2366 106) 110),Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,Z4154,Z985,Z985⟩,Z1637,Z2654⟩,⟨⟨(R Z349 u69 69),Z3883,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1889 101),Z2887⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z3986,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1328,(R u100 Z2056 100),(R u57 Z3124 57)⟩,⟨⟨Z811,Z4062,Z811,Z811⟩,Z1516,Z2398,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z1658,Z2764⟩,⟨⟨(R u1 Z411 1),Z3911,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1195,(R u101 Z1932 101),(R u57 Z2917 57)⟩,⟨⟨Z657,Z4008,Z657,Z657⟩,Z1370,Z2170,(R u110 Z3204 110)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4084,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1541,(R Z2434 u127 127),Z3508⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3820,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1065 85),(R u106 (R u100 Z1753 100) 106),Z2802⟩,⟨⟨Z476,Z3951,Z476,Z476⟩,Z1222,(R u37 Z1974 37),(R u121 Z2943 121)⟩,⟨⟨Z747,Z4026,Z747,Z747⟩,Z1431,(R u44 (R u12 Z2233 12) 44),Z3308⟩,⟨⟨Z924,(R Z4101 u127 127),Z924,Z924⟩,Z1561,Z2537,Z3568⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z962,Z4142,Z962,Z962⟩,(R Z1605 u127 127),Z2620⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,(R u85 Z1111 85),(R u100 Z1848 100),Z2859⟩,⟨⟨Z550,Z3973,Z550,Z550⟩,(R u121 Z1277 121),(R u100 Z2042 100),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u12 Z789 12),Z4048,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1500,(R u110 (R u106 Z2372 106) 110),Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,Z4158,Z992,Z992⟩,Z1643,Z2662⟩,⟨⟨Z378,Z3896,Z378,Z378⟩,(R u85 Z1168 85),(R u101 Z1894 101),Z2899⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3991,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1339 u122 122),(R u57 Z2083 57),(R Z3155 u127 127)⟩,⟨⟨Z823,Z4066,Z823,Z823⟩,Z1520,Z2404,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3775,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,(R u37 (R u1 Z1677 1) 37),Z2768⟩,⟨⟨(R u65 Z440 65),Z3915,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1201,(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨⟨Z677,Z4012,Z677,Z677⟩,Z1384,(R u44 Z2179 44),(R Z3233 u64 64)⟩,⟨⟨Z896,Z4088,Z896,Z896⟩,Z1545,(R u110 Z2463 110),Z3514⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3827,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1073 85),Z1765,Z2811⟩,⟨⟨Z502,Z3955,Z502,Z502⟩,Z1226,(R u101 Z1988 101),(R u57 Z2948 57)⟩,⟨⟨Z772,Z4030,Z772,Z772⟩,(R Z1441 u76 76),(R u37 Z2287 37),(R Z3313 u127 127)⟩,⟨⟨Z928,Z4126,Z928,Z928⟩,Z1569,Z2563,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3598,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z4131,Z934,Z934⟩,Z1574,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z261,Z3833,Z261,Z261⟩,(R u21 Z1081 21),(R u100 Z1797 100),Z2823⟩,⟨⟨Z512,(R Z3960 u127 127),Z512,Z512⟩,Z1232,(R u101 Z1999 101),(R u57 Z3000 57)⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,(R u21 Z1452 21),(R u101 Z2316 101),Z3319⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R Z4147 u127 127),Z971,Z971⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,(R u21 Z1132 21),(R (R u100 Z1867 100) u116 116),Z2869⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,(R Z1310 u28 28),(R u100 Z2048 100),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u12 Z794 12),Z4055,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1507,Z2382,Z3385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3727,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1011 u28 28),Z4163,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1650,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z401,Z3901,Z401,Z401⟩,Z1182,(R u101 (R Z1904 u69 69) 101),(R Z2908 u116 116)⟩,⟨⟨Z622,Z4000,Z622,Z622⟩,(R Z1362 u28 28),(R u121 Z2102 121),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z830,Z4073,Z830,Z830⟩,Z1530,Z2417,Z3467⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3783,(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1040 u116 116),(R u101 (R u65 Z1704 65) 101),Z2791⟩,⟨⟨Z455,Z3942,Z455,Z455⟩,Z1214,(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨(R u110 Z707 110),Z4017,(R u110 Z707 110),(R u110 Z707 110)⟩,(R Z1393 u123 123),(R (R Z2217 u108 108) u123 123),Z3301⟩,⟨⟨Z903,Z4094,Z903,Z903⟩,Z1553,(R u110 Z2476 110),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z944,Z4135,Z944,Z944⟩,Z1584,Z2594⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,(R u85 Z1104 85),(R u100 Z1801 100),Z2839⟩,⟨⟨(R u12 Z518 12),Z3964,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u57 Z1245 57),Z2019,(R u57 Z3010 57)⟩,⟨⟨Z781,Z4041,Z781,Z781⟩,(R u85 Z1482 85),(R u110 (R u106 Z2361 106) 110),Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,Z4151,Z982,Z982⟩,Z1634,Z2649⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,(R u21 Z1144 21),(R u37 Z1875 37),(R Z2881 u64 64)⟩,⟨⟨(R Z562 u76 76),Z3983,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1314 u28 28),Z2053,(R u57 Z3112 57)⟩,⟨⟨Z805,Z4059,Z805,Z805⟩,Z1513,Z2390,Z3432⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1017,(R Z4167 u127 127),Z1017,Z1017⟩,Z1655,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z3908,Z405,Z405⟩,Z1190,(R u37 Z1909 37),(R u57 Z2914 57)⟩,⟨⟨Z647,Z4004,Z647,Z647⟩,(R Z1366 u28 28),(R u110 (R u106 Z2150 106) 110),(R u110 Z3192 110)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4077,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1538,(R Z2431 u127 127),Z3500⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3789,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1061 85),(R u100 Z1750 100),Z2796⟩,⟨⟨(R u12 Z470 12),Z3946,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1218,(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨(R u110 Z717 110),Z4021,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1425,(R Z2222 u123 123),Z3305⟩,⟨⟨Z921,Z4098,Z921,Z921⟩,Z1558,(R u57 Z2490 57),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z4139,Z956,Z956⟩,Z1596,Z2616⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,(R u85 Z1108 85),Z1811,(R Z2854 u127 127)⟩,⟨⟨(R u12 Z522 12),Z3968,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u121 Z1268 121),Z2031,(R u57 Z3014 57)⟩,⟨⟨Z785,Z4045,Z785,Z785⟩,(R u85 Z1490 85),(R u110 (R u106 Z2367 106) 110),Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,Z4155,Z988,Z988⟩,Z1639,Z2656⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,(R u85 Z1158 85),(R u101 Z1890 101),Z2888⟩,⟨⟨(R u12 Z570 12),Z3987,(R u12 Z570 12),(R u12 Z570 12)⟩,(R Z1336 u122 122),Z2057,(R u121 Z3137 121)⟩,⟨⟨Z812,Z4063,Z812,Z812⟩,Z1517,Z2399,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1026,Z1659,Z2765⟩,⟨⟨(R u1 Z423 1),Z3912,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1197,(R u110 (R u101 Z1933 101) 110),(R u57 Z2918 57)⟩,⟨⟨(R Z666 u69 69),Z4009,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1373,(R u44 Z2171 44),(R Z3206 u122 122)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4085,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1542,Z2435,Z3509⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3823,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1066 85),(R u100 Z1754 100),Z2803⟩,⟨⟨Z491,Z3952,Z491,Z491⟩,Z1223,(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨Z749,Z4027,Z749,Z749⟩,Z1433,(R u44 (R u12 Z2242 12) 44),Z3309⟩,⟨⟨Z925,(R Z4102 u127 127),Z925,Z925⟩,Z1562,Z2541,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,Z4143,Z967,Z967⟩,Z1606,Z2636⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,(R u85 Z1112 85),(R u100 Z1851 100),Z2860⟩,⟨⟨Z551,Z3974,Z551,Z551⟩,(R u121 Z1280 121),(R u100 Z2043 100),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u12 Z790 12),(R Z4049 u127 127),(R u12 Z790 12),(R u12 Z790 12)⟩,Z1501,(R u110 (R u106 Z2373 106) 110),Z3353⟩⟩,⟨⟨⟨Z87,Z3701,Z87,Z87⟩,⟨Z995,Z4159,Z995,Z995⟩,Z1645,Z2665⟩,⟨⟨Z379,Z3897,Z379,Z379⟩,(R u85 Z1169 85),(R u101 Z1895 101),Z2901⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z3992,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R Z1340 u122 122),(R Z2086 u42 42),Z3158⟩,⟨⟨(R Z825 u76 76),Z4069,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1521,Z2409,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3776,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1036,(R u37 (R u1 Z1678 1) 37),Z2770⟩,⟨⟨(R u65 Z443 65),Z3916,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,(R u110 (R u101 Z1939 101) 110),(R u57 Z2923 57)⟩,⟨⟨(R Z694 u46 46),Z4013,(R Z694 u46 46),(R Z694 u46 46)⟩,(R Z1389 u123 123),Z2181,(R Z3234 u64 64)⟩,⟨⟨Z897,Z4089,Z897,Z897⟩,Z1548,(R u110 Z2464 110),Z3515⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3828,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 (R Z1075 u69 69) 85),Z1782,Z2812⟩,⟨⟨(R u106 Z503 106),Z3956,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1227,(R u101 Z1995 101),(R u57 Z2950 57)⟩,⟨⟨Z773,Z4031,Z773,Z773⟩,(R Z1444 u76 76),(R u110 (R u101 Z2304 101) 110),(R Z3314 u127 127)⟩,⟨⟨Z929,Z4127,Z929,Z929⟩,Z1570,Z2565,Z3575⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
