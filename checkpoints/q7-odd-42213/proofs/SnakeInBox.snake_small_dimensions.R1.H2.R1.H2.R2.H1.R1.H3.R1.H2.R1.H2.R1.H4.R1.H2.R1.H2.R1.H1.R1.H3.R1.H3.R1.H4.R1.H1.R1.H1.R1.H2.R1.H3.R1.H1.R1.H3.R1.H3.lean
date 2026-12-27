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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 1613957) (lf 13577312605488510795824)) (node (node (lf 24740957921293) (lf 100067638165556) (lf 24740957921293) (lf 24740957921293)) (lf 11745419407) (lf 14966972615) (lf 16980484285)) (node (node (lf 5838921751) (lf 15772418144) (lf 5838921751) (lf 5838921751)) (lf 1499191) (lf 1843419) (lf 3293467)) (node (lf 4362346525) (lf 7084401006900703232156) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 1409359877) (lf 123155906297886) (lf 1409359877) (lf 1409359877)) (lf 101716168335497) (lf 127007486173319) (lf 974947)) (node (node (lf 927837191354310790) (lf 117659958689846) (lf 927837191354310790) (lf 927837191354310790)) (lf 91882494649641645491191848) (lf 132505178595473) (lf 17249050817)) (node (node (lf 188437) (lf 16644923512) (lf 188437) (lf 188437)) (lf 855785096552431766) (lf 53332689936415) (lf 3195179)) (node (lf 1008894837821505680) (lf 106115691405471) (lf 66528037642281) (lf 3375473))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 1794253) (lf 8389566565)) (node (node (lf 1204243) (lf 15772155968) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 14698602707) (lf 3162371)) (node (lf 1286173) (lf 4228341787) (lf 122609976598687) (lf 3473719)) (node (lf 55528088969221) (lf 1441187619047702576) (lf 132507057823949) (lf 3539321))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 1712333) (lf 2056315)) (node (node (lf 3556941829) (lf 16107724912) (lf 3556941829) (lf 3556941829)) (lf 12550824083) (lf 122060220711062) (lf 3227913)) (node (lf 122606352326807) (lf 33538661785629) (lf 59930162274341) (lf 3342661)) (node (lf 8412526040113556504708) (lf 9445602263833815416992) (lf 132507192058063) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 15771861020) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 1630279) (lf 141303419363537)) (node (node (lf 9887797121271134789636) (lf 117659824472116) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1450033) (lf 16040714383) (lf 17249034431)) (node (node (lf 100615985488019) (lf 126459138850916) (lf 100615985488019) (lf 100615985488019)) (lf 11437512780695877238806) (lf 1794205) (lf 3522845)) (node (lf 53330676293661) (lf 9298023808193998979228) (lf 127008761233574) (lf 3424613))) (node (node (node (lf 2483200005) (lf 131951999451166) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 13356277897) (lf 811059)) (node (node (lf 82209907429028706310520840) (lf 12214689846) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132503030849705) (lf 132506252353741) (lf 17248952545)) (node (node (lf 1261025489326342152) (lf 138554572243056) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 136901614297269) (lf 15101321435) (lf 3326251)) (node (lf 319523) (lf 12953575607) (lf 1007723) (lf 3482023))) (node (node (node (lf 4764803079) (lf 15033172003) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 1925327) (lf 8121147479)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 1728661) (lf 3252619)) (node (lf 103914386186389) (lf 12819325107) (lf 1585320401457250336) (lf 3277119)) (node (lf 88253503491431971867082756) (lf 1441187618913386528) (lf 132507057627309) (lf 3391869))) (node (node (node (lf 1140924421) (lf 100066832859176) (lf 1140924421) (lf 1140924421)) (lf 8707709976289488437388) (lf 1941709) (lf 2072827)) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (lf 11363716799950764785700) (lf 991319) (lf 3293453)) (node (lf 8191210140627843104910) (lf 106115557187765) (lf 107598678076771388835266596) (lf 3195211)) (node (lf 30239321546759) (lf 811075) (lf 132507191861423) (lf 15771762704)))) (node (node (node (node (lf 1204359) (lf 10603487262) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 12027664488512300269574) (lf 1153054011731837104)) (node (node (lf 918820095555379332) (lf 12080472116) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416605737) (lf 53331750412305) (lf 140754267521246)) (node (node (lf 118208171532423) (lf 138553766936676) (lf 118208171532423) (lf 118208171532423)) (lf 101717107957911) (lf 16980385997) (lf 3227943)) (node (lf 53330676293649) (lf 35738356211759) (lf 66527500755045) (lf 3408231))) (node (node (node (lf 9463472261) (lf 11275624488) (lf 9463472261) (lf 9463472261)) (lf 828759099802173576) (lf 114362498449544) (lf 2056371)) (node (node (lf 97317584773257) (lf 138550679928886) (lf 97317584773257) (lf 97317584773257)) (lf 106114751766697) (lf 132506252353681) (lf 141304224751841)) (node (lf 50029859659795) (lf 106115288703145) (lf 123710025162911) (lf 3375413)) (node (lf 1368227) (lf 12819325111) (lf 2056427) (lf 3506547))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 1679437) (lf 7986667575)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 1761367) (lf 3416479)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 15101206689) (lf 3440961)) (node (lf 125905692598437) (lf 106115691323553) (lf 9298240007368015970476) (lf 3506557))) (node (node (node (lf 9731907719) (lf 117659019165736) (lf 9731907719) (lf 9731907719)) (lf 7449485359) (lf 5436465223) (lf 2072701)) (node (node (lf 810733704834072708) (lf 14362173526) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363716799950764670996) (lf 12765696389844703002650) (lf 3358995)) (node (lf 2214846493) (lf 139100906021045) (lf 129757741858980) (lf 3440973)) (node (lf 56628540137479) (lf 1859779) (lf 8855513644349823500462) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 100066161770526) (lf 1597587) (lf 1597587)) (lf 10920940892388331913224) (lf 15503909063) (lf 1153054011597390000)) (node (node (lf 96217938927759) (lf 138550545711156) (lf 96217938927759) (lf 96217938927759)) (lf 35737416572945) (lf 15101206735) (lf 137454927200446)) (node (node (lf 963857191810515078) (lf 138553901154406) (lf 963857191810515078) (lf 963857191810515078)) (lf 105015642742935) (lf 2072733) (lf 3424553)) (node (lf 123708011454623) (lf 34638307647519) (lf 66527500754985) (lf 3539303))) (node (node (node (lf 10000375941) (lf 12215148598) (lf 10000375941) (lf 10000375941)) (lf 1532077) (lf 647245) (lf 137454121795762)) (node (node (lf 7674638247921714299016) (lf 123158187999296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 6107586579) (lf 141303956250817)) (node (lf 102815008792731) (lf 864792845495992488) (lf 14967070935) (lf 3506485)) (node (lf 29140078370853) (lf 12819226783) (lf 68727060930605) (lf 3408249))) (node (node (node (lf 13355786375) (lf 1925283) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 5167947789) (lf 17181909176)) (node (node (lf 1946329107) (lf 1925187) (lf 1946329107) (lf 1946329107)) (lf 12550840499) (lf 122609976533143) (lf 3547567)) (node (lf 52231030431771) (lf 68723839311925) (lf 6913040483) (lf 3178821)) (node (lf 125906229502117) (lf 9445602264933595545776) (lf 62129856897071) (lf 86871082516496))) (node (node (node (lf 11342520453) (lf 15771959336) (lf 11342520453) (lf 11342520453)) (lf 12819243183) (lf 5302181903) (lf 1711436586065690684)) (node (node (lf 2080563207) (lf 138552827412566) (lf 2080563207) (lf 2080563207)) (lf 846777897163571348) (lf 1794203) (lf 3424537)) (node (lf 4362346527) (lf 106115557073053) (lf 1892455) (lf 3342687)) (node (lf 127005338443943) (lf 1679557) (lf 62129722695729) (lf 100066027552796))))) (node (node (node (node (node (lf 286725) (lf 125354795368476) (lf 286725) (lf 286725)) (lf 127005875298439) (lf 15369543813) (lf 13577312604388730732592)) (node (node (lf 42333143965709) (lf 105565196386356) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 16040714439) (lf 1153060609606910140)) (node (node (lf 47830836371475) (lf 131956428636256) (lf 47830836371475) (lf 47830836371475)) (lf 11437260579116744491030) (lf 16980386011) (lf 3391773)) (node (lf 6509830173) (lf 9298023808194401697948) (lf 131407143297191) (lf 3539297))) (node (node (node (lf 2483101701) (lf 125354929586206) (lf 2483101701) (lf 2483101701)) (lf 97318121808009) (lf 127008023044231) (lf 974899)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 15101206733) (lf 17249018097)) (node (node (lf 188425) (lf 16912449643) (lf 188425) (lf 188425)) (lf 855784546461073558) (lf 52232909938719) (lf 3244331)) (node (lf 1008911880453062800) (lf 12953575611) (lf 1925227) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 1597603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925307) (lf 1925325) (lf 8389566517)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 14430134419) (lf 3187075)) (node (lf 85835946946058649289785356) (lf 8254906427) (lf 14967038111) (lf 3506487)) (node (lf 55528894341157) (lf 1441187619047702560) (lf 132507057823917) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 15906513101) (lf 8389615707)) (node (node (lf 99516339626131) (lf 16643981379) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 999917328870719638) (lf 3293449)) (node (lf 105014166282383) (lf 68723570810925) (lf 107598678076773038304280644) (lf 3211591)) (node (lf 1368103) (lf 1597507) (lf 132507192058031) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 131951865233436) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 56630687948871) (lf 141303419347153)) (node (node (lf 86321394720901) (lf 123157382692916) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622121) (lf 8781650092566125265038) (lf 17248936159)) (node (node (lf 118208171532435) (lf 15772450916) (lf 118208171532435) (lf 118208171532435)) (lf 11437512784544503480342) (lf 1843405) (lf 3490079)) (node (lf 4362346513) (lf 1564735) (lf 130857387475110) (lf 3457381))) (node (node (node (lf 4630683653) (lf 136350046027806) (lf 4630683653) (lf 4630683653)) (lf 828759099802173604) (lf 14027382921) (lf 111830139851395718072385586)) (node (node (lf 82209907429036952849072136) (lf 15772074038) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783057) (lf 16175079633) (lf 17248952513)) (node (node (lf 17044376608787) (lf 138555109113976) (lf 17044376608787) (lf 17044376608787)) (lf 106115288719529) (lf 123710025195679) (lf 3522861)) (node (lf 417827) (lf 106115691307167) (lf 1941739) (lf 3506545))) (node (node (node (lf 2617368583) (lf 15033720928) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 1794243) (lf 8121147447)) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 14161584277) (lf 3293443)) (node (lf 10537361549) (lf 12819325083) (lf 15101321425) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 106115691389105) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 2751537157) (lf 105564391079976) (lf 2751537157) (lf 2751537157)) (lf 1433647) (lf 1679501) (lf 2056411)) (node (node (lf 10537312389) (lf 123159664394326) (lf 10537312389) (lf 10537312389)) (lf 11363716799950764785684) (lf 991329) (lf 3326221)) (node (lf 8191210140627843072142) (lf 106115557187741) (lf 107598678076773038304034852) (lf 3244363)) (node (lf 56628540153895) (lf 1614019) (lf 16040911055) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (lf 10920940892388331929636) (lf 14430101703) (lf 1085498367919390896)) (node (node (lf 918828892453707908) (lf 15772057652) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695672361) (lf 62128917192781) (lf 140754267521214)) (node (node (lf 118209782210711) (lf 15772467302) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 15101173917) (lf 3309863)) (node (lf 88521357631633) (lf 35738356211743) (lf 57731273498665) (lf 3424615))) (node (node (node (lf 10000343173) (lf 12080021539) (lf 10000343173) (lf 10000343173)) (lf 828759099802157192) (lf 13289160840) (lf 1859795)) (node (node (lf 114910844690577) (lf 12885450816) (lf 114910844690577) (lf 114910844690577)) (lf 97318390276241) (lf 8855446076609906966672) (lf 141304224751809)) (node (lf 10404369013426501156891) (lf 136902151184565) (lf 15101321423) (lf 3391797)) (node (lf 1466531) (lf 12819325087) (lf 1941613) (lf 3539315))) (node (node (node (lf 79187223900077411688054791) (lf 15436374118) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315234829) (lf 5436448837) (lf 2039929)) (node (node (lf 12013756563) (lf 15302418532) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 6376054855) (lf 3449251)) (node (lf 1302559) (lf 68723570860085) (lf 17248821409) (lf 3473729)) (node (lf 99517145063557) (lf 141300197744817) (lf 9298226494919463764140) (lf 3539325))) (node (node (node (lf 11342520455) (lf 123156577386536) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 7449747535) (lf 1711436586065756268)) (node (node (lf 1237015) (lf 15772336214) (lf 1237015) (lf 1237015)) (lf 101716973740181) (lf 1827035) (lf 3490067)) (node (lf 18144022470673) (lf 106115557138605) (lf 125909249589412) (lf 3293529)) (node (lf 88858040197222780681601030) (lf 1613893) (lf 1974385) (lf 10940022812)))) (node (node (node (node (lf 873787397950718084) (lf 105563719991326) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335525) (lf 14430036103) (lf 1007733)) (node (node (lf 113810124972175) (lf 105565330604086) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446953) (lf 16174948559) (lf 17249050873)) (node (node (lf 963870386419851410) (lf 16107044971) (lf 963870386419851410) (lf 963870386419851410)) (lf 855785096552530086) (lf 1135030266031079580) (lf 3457321)) (node (lf 123708011454621) (lf 11732417495893935505438) (lf 66528037642341) (lf 3211631))) (node (node (node (lf 11074117765) (lf 12885426211) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 12175328519692063703106) (lf 8389599349)) (node (node (lf 7674638256168252850316) (lf 125357211287616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 1761491) (lf 141303956119745)) (node (lf 120407194837147) (lf 1116998273120780456) (lf 122610245099679) (lf 3522869)) (node (lf 55528357437477) (lf 7084410014100092207262) (lf 68726792429645) (lf 3424633))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 7315496973) (lf 17181909176)) (node (node (lf 3556941843) (lf 1597547) (lf 3556941843) (lf 3556941843)) (lf 12148170899) (lf 122060220809414) (lf 3383707)) (node (lf 86441664369572614550798358) (lf 35738221912093) (lf 15504023779) (lf 3195205)) (node (lf 125906229436549) (lf 9445602264933595545760) (lf 13503521126143666798638) (lf 9663963152))) (node (node (node (lf 11342585993) (lf 131952670539816) (lf 11342585993) (lf 11342585993)) (lf 11879702671) (lf 14027448519) (lf 14020088513050675347516)) (node (node (lf 3691241495) (lf 125359358771296) (lf 3691241495) (lf 3691241495)) (lf 828761849185206420) (lf 14967070931) (lf 3473689)) (node (lf 6509830175) (lf 139101174472877) (lf 108203214782563847118798918) (lf 3408225)) (node (lf 100616656707719) (lf 15369609413) (lf 62129722499121) (lf 105563585773596))))) (node (node (node (node (node (lf 286727) (lf 126454307012636) (lf 286727) (lf 286727)) (lf 6715398561535624495238) (lf 15369609413) (lf 141303419363565)) (node (node (lf 42333143932933) (lf 12080144436) (lf 42333143932933) (lf 42333143932933)) (lf 16040583343) (lf 13893165199) (lf 17249034479)) (node (node (lf 47832446984211) (lf 136354475212896) (lf 47832446984211) (lf 47832446984211)) (lf 11437512784544503578662) (lf 15101288605) (lf 3440925)) (node (lf 35736342732817) (lf 9298023808194401632412) (lf 130857387704518) (lf 3375461))) (node (node (node (lf 4630585349) (lf 126454441230366) (lf 4630585349) (lf 4630585349)) (lf 101716168319113) (lf 8486466157489704943750) (lf 1007715)) (node (node (lf 26939175837705) (lf 125356540198966) (lf 26939175837705) (lf 26939175837705)) (lf 91882494649641645491191824) (lf 16174948557) (lf 17249018081)) (node (node (lf 270357) (lf 16913358972) (lf 270357) (lf 270357)) (lf 106115288719541) (lf 12913148743045081579550) (lf 3260715)) (node (lf 1335331) (lf 106115691372719) (lf 893035) (lf 3441009))) (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 1695939) (lf 7852564533)) (node (node (lf 82814444134824463330082835) (lf 136352327729216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7084346957107568115856) (lf 14698569875) (lf 3195139)) (node (lf 10478020867438799962132) (lf 12819341499) (lf 14966972575) (lf 3522871)) (node (lf 55528357404677) (lf 11806208975238779502624) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 1679557) (lf 8389615675)) (node (node (lf 10537312403) (lf 16644595832) (lf 10537312403) (lf 10537312403)) (lf 1482805) (lf 8120967255) (lf 3178765)) (node (lf 8191075032088930599054) (lf 68723570810909) (lf 107598678076773038304280612) (lf 3342663)) (node (lf 30239724216359) (lf 565315) (lf 16175194319) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 56630151012359) (lf 141303419347121)) (node (node (lf 95118293082253) (lf 125356405981236) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688745) (lf 1712209) (lf 17248936127)) (node (node (lf 118209782145171) (lf 131956697071716) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730988573316399126) (lf 2072801) (lf 3178789)) (node (lf 6509830161) (lf 35738356244535) (lf 1071983720075411622) (lf 3539301))) (node (node (node (lf 4630814725) (lf 138549069316126) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 13960265924) (lf 2056419)) (node (node (lf 114908697059469) (lf 131953610063926) (lf 114908697059469) (lf 114908697059469)) (lf 132504104607919) (lf 15101206673) (lf 17248821441)) (node (lf 32437673631771) (lf 136902151184567) (lf 123710025162959) (lf 3178801)) (node (lf 811043) (lf 12953575599) (lf 1958123) (lf 3539313))) (node (node (node (lf 2617434119) (lf 15301640227) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 1925339) (lf 7986798679)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 1613973) (lf 3326211)) (node (lf 103914654638229) (lf 12550824091) (lf 15101321377) (lf 3375425)) (node (lf 99517413531813) (lf 106115691389089) (lf 130307497500845) (lf 3441021))) (node (node (node (lf 2751602697) (lf 11274838056) (lf 2751602697) (lf 2751602697)) (lf 3288719399) (lf 15906480269) (lf 2056379)) (node (node (lf 12147990677) (lf 125358687682646) (lf 12147990677) (lf 12147990677)) (lf 11363716796102272647188) (lf 189124053827670) (lf 3457297)) (node (lf 8191210140077751713934) (lf 139101174472891) (lf 130307497435301) (lf 3293515)) (node (lf 56627600613383) (lf 1630403) (lf 16040911023) (lf 136349106503696)))) (node (node (node (node (lf 1597575) (lf 92369580261406) (lf 1597575) (lf 1597575)) (lf 10920940888539839889416) (lf 15503843527) (lf 9445818464107209818288)) (node (node (lf 43432789794823) (lf 131953475846196) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446957) (lf 62127843418129) (lf 140754267390142)) (node (node (lf 118209782145159) (lf 131956831289446) (lf 118209782145159) (lf 118209782145159)) (lf 105015777091735) (lf 2072781) (lf 3375401)) (node (lf 106113677910161) (lf 35738356146207) (lf 66528037642343) (lf 3457383))) (node (node (node (lf 11074084997) (lf 12080930868) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 13960265864) (lf 1859763)) (node (node (lf 6493974569610265067656) (lf 13087801408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833321) (lf 6107619411) (lf 141304224686273)) (node (lf 10404369013426501148690) (lf 136901614280873) (lf 123710025097375) (lf 3424565)) (node (lf 1859747) (lf 12819292335) (lf 68727060930661) (lf 3252619))) (node (node (node (lf 10134560903) (lf 1925155) (lf 10134560903) (lf 10134560903)) (lf 90673421238059478307602444) (lf 5436448781) (lf 1693419988264583272)) (node (node (lf 7748434236364146507923) (lf 15435874371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 47834326425623) (lf 3514795)) (node (lf 34636696870935) (lf 68723570860061) (lf 1153045214564843680) (lf 3522881)) (node (lf 125906229469349) (lf 106115557105825) (lf 1957999) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 125355600674856) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 6375989319) (lf 14020088513050675347516)) (node (node (lf 2080563219) (lf 131955757547606) (lf 2080563219) (lf 2080563219)) (lf 101716973625493) (lf 1794259) (lf 3375385)) (node (lf 35736342749213) (lf 106115557138589) (lf 1062975421309026468) (lf 3490139)) (node (lf 88859811084653856798556166) (lf 55530505150469) (lf 62129856946257) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 15503777927) (lf 958515)) (node (node (lf 927837190414786694) (lf 12214362166) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695639569) (lf 14027448465) (lf 17249050865)) (node (node (lf 963870385950048390) (lf 16108052592) (lf 963870385950048390) (lf 963870385950048390)) (lf 855785096552530070) (lf 1826911) (lf 3522857)) (node (lf 123708011454609) (lf 11732412989545260630046) (lf 62129454227497) (lf 3285391))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 1695949) (lf 8121131109)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 1794259) (lf 141303419248833)) (node (lf 981886983818403986) (lf 4228358203) (lf 14967070879) (lf 3359031)) (node (lf 29139809902597) (lf 1581121) (lf 68726792429613) (lf 3449251))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 12249124497688531337228) (lf 2039992)) (node (node (lf 1946329093) (lf 1925315) (lf 1946329093) (lf 1946329093)) (lf 12550856883) (lf 122060220809366) (lf 3490055)) (node (lf 105014166282395) (lf 68723839311917) (lf 8634112179769926238370) (lf 3227973)) (node (lf 6641602578041397330052) (lf 9445602264933595480224) (lf 13503516619794991923246) (lf 92368640737296))) (node (node (node (lf 756683911430455428) (lf 136350717116456) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 14966989007) (lf 1711436585663037500)) (node (node (lf 5838725143) (lf 126458870415456) (lf 5838725143) (lf 5838725143)) (lf 846776247694688404) (lf 16846151899) (lf 3490073)) (node (lf 53330676293663) (lf 103915996946589) (lf 108203214782563847118798886) (lf 3473761)) (node (lf 127005875314855) (lf 13758931077) (lf 13577312605488510992464) (lf 13087506460))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 15369543813) (lf 132507192107217)) (node (node (lf 9887797121270329483268) (lf 13087703092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452239) (lf 16040845519) (lf 17249034463)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578646) (lf 2072795) (lf 3490077)) (node (lf 53328528777233) (lf 9298010295745849426076) (lf 130857387704486) (lf 3391845))) (node (node (node (lf 4630618117) (lf 15771877406) (lf 4630618117) (lf 4630618117)) (lf 101716705222793) (lf 14027382981) (lf 1007667)) (node (node (lf 82208726765350394861289480) (lf 126456051843126) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 106114751783081) (lf 14027432081) (lf 17249018049)) (node (node (lf 270345) (lf 136355548954736) (lf 270345) (lf 270345)) (lf 101717107974313) (lf 123710025195735) (lf 3309867)) (node (lf 303139) (lf 106115691372703) (lf 909419) (lf 3457393))) (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 1794255) (lf 8121147495)) (node (node (lf 10134659219) (lf 138551351017536) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320616) (lf 1728709) (lf 3227907)) (node (lf 10478020867438799912972) (lf 16845873339) (lf 1843297) (lf 3211583)) (node (lf 55528894275589) (lf 1441187619047604256) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 2751537159) (lf 98967321215016) (lf 2751537159) (lf 2751537159)) (lf 15906218125) (lf 15906480325) (lf 8255135803)) (node (node (lf 12147925139) (lf 16912449603) (lf 12147925139) (lf 12147925139)) (lf 11363464594523139899412) (lf 794711) (lf 3244301)) (node (lf 8191210140627843104918) (lf 68723570745373) (lf 107598678058756990325784612) (lf 3162443)) (node (lf 56628003282983) (lf 581699) (lf 16175194287) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 56630687883271) (lf 1153054011731837136)) (node (node (lf 112711552835717) (lf 126455917625396) (lf 112711552835717) (lf 112711552835717)) (lf 62126769446959) (lf 62128917192783) (lf 16846282943)) (node (node (lf 100615985488007) (lf 136354743648356) (lf 100615985488007) (lf 100615985488007)) (lf 101717107957927) (lf 1843357) (lf 3227941)) (node (lf 6510092321) (lf 35738356244511) (lf 62129454243941) (lf 3359079))) (node (node (node (lf 78582687194285503361908741) (lf 11274616867) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 828755251310133384) (lf 114362498449544) (lf 2056403)) (node (node (lf 114909770817677) (lf 136351656640566) (lf 114909770817677) (lf 114909770817677)) (lf 132503030849681) (lf 16174948497) (lf 141304224751857)) (node (lf 50029859676187) (lf 136901614297257) (lf 15101321431) (lf 3309873)) (node (lf 1351843) (lf 12953575583) (lf 1925347) (lf 3359091))) (node (node (node (lf 4764917767) (lf 15302156388) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 1053962173398220994) (lf 7986798647)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 14094467220) (lf 3350935)) (node (lf 10537312397) (lf 1548349) (lf 17248821457) (lf 3408193)) (node (lf 95119098552453) (lf 141300197744825) (lf 9298240007368016167116) (lf 3473789))) (node (node (node (lf 9740061023700435124228) (lf 13087604776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228259887) (lf 1695823) (lf 16846119099)) (node (node (lf 12147925125) (lf 126458199326806) (lf 12147925125) (lf 12147925125)) (lf 93091568025196665124454420) (lf 1794139) (lf 3522833)) (node (lf 1318945) (lf 103916399665309) (lf 129757741859012) (lf 3342667)) (node (lf 56628540203047) (lf 1728707) (lf 16040714415) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 98966650126366) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 13893165191) (lf 1153054011731607728)) (node (node (lf 87420906365063) (lf 136351522422836) (lf 87420906365063) (lf 87420906365063)) (lf 62125695672337) (lf 62128917192721) (lf 140753462083774)) (node (node (lf 819742003734659206) (lf 136354877866086) (lf 819742003734659206) (lf 819742003734659206)) (lf 101717107859607) (lf 1679517) (lf 3408169)) (node (lf 123705863954577) (lf 34638576148511) (lf 62129454243881) (lf 3506535))) (node (node (node (lf 13221568645) (lf 12214255651) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 13960249480) (lf 1728691)) (node (node (lf 7674566190327676371080) (lf 117660629778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 5839151123) (lf 141303956250849)) (node (lf 87421711769747) (lf 136902151184553) (lf 15101321375) (lf 3473717)) (node (lf 1351717) (lf 12819292319) (lf 68727060930637) (lf 3375481))) (node (node (node (lf 11208302727) (lf 1335403) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 7315497029) (lf 2097401)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 122609976631495) (lf 3522821)) (node (lf 52228882915351) (lf 35738221977629) (lf 1859683) (lf 3547567)) (node (lf 125905424130181) (lf 106115288670369) (lf 62129856897103) (lf 85771570872336))) (node (node (node (lf 9731907717) (lf 11275165736) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 7449731143) (lf 1711436586065756220)) (node (node (lf 3691175955) (lf 136353804124246) (lf 3691175955) (lf 3691175955)) (lf 846777897163571364) (lf 2056411) (lf 3408153)) (node (lf 2214846481) (lf 139101174472885) (lf 129757741613220) (lf 3318163)) (node (lf 100617059377319) (lf 1459208065340948484) (lf 62129856946225) (lf 98966515908636)))) (node (node (node (node (lf 872488965) (lf 117658348077086) (lf 872488965) (lf 872488965)) (lf 101716705222823) (lf 127008023109831) (lf 1007735)) (node (node (lf 927837191354318991) (lf 13087719478) (lf 927837191354318991) (lf 927837191354318991)) (lf 62126769446929) (lf 132506252353743) (lf 17249050849)) (node (node (lf 963870386419851398) (lf 16643981419) (lf 963870386419851398) (lf 963870386419851398)) (lf 828762948696850582) (lf 53332690034719) (lf 3162411)) (node (lf 864779649745649808) (lf 106115691405495) (lf 66527500738601) (lf 3342703))) (node (node (node (lf 11074183301) (lf 1597475) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 1679555) (lf 8121131061)) (node (node (lf 7674638256168252833928) (lf 12885778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 1728659) (lf 9482761497348356702400)) (node (lf 981886983952621714) (lf 8254890043) (lf 14967038159) (lf 3408183)) (node (lf 55528894308389) (lf 11806208975238779502624) (lf 139104396091621) (lf 3473785))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 14027432133) (lf 17181909176)) (node (node (lf 3557007381) (lf 16107044931) (lf 3557007381) (lf 3557007381)) (lf 12282388627) (lf 118211594469526) (lf 3178761)) (node (lf 105014166282391) (lf 68723839311901) (lf 1876069) (lf 3293509)) (node (lf 8412490009117514285188) (lf 9445602264933327044768) (lf 16175194343) (lf 98965710602256))) (node (node (node (lf 15944059559941) (lf 138549740404776) (lf 15944059559941) (lf 15944059559941)) (lf 12819226791) (lf 16040730831) (lf 17249050861)) (node (node (lf 3691175943) (lf 15033262176) (lf 3691175943) (lf 3691175943)) (lf 846777897163456660) (lf 14967070875) (lf 3522841)) (node (lf 2214830097) (lf 139100905971885) (lf 108203214755541699262988326) (lf 3490145)) (node (lf 127004935774343) (lf 1876165) (lf 13577312605488510992432) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24b60ba83930785 0xbfa497c2d70639 0x912498c0e903a6 0x1e1a499c3a3075a) (w 0x24d63d187878f96 0x1cf249bc53f09b5 0x1f2c3e449398faa 0x276143809c9277)) (q (w 0x1382143c62f0d21 0x133a49ec52d0826 0x2506077893f8802 0xbaa4a1c93b0f45) (w 0xeac122494581be 0x15642bd43a18742 0x1c0e3e587028757 0x241441581991189))) (q (q (w 0x1cd43de8704928f 0x252e3e5874e9293 0x2536353869b118d 0x1ebe36d87af0c55) (w 0x195a4a7c3b90489 0x254e48289518d36 0x13724aac7bd0e69 0x1a524abc4bb0a86)) (q (w 0x1cc24acc543075e 0x177c349495b9272 0x51c4a482ee92bb 0x1dfe3c0877e9293) (w 0x23da4afc94b0e65 0x106426f496192ae 0x2596334868292c7 0x150c4b3c41b09c1)))) (q (q (q (w 0x754485824492d3 0x197a4b5c1af039a 0x164447d496d866a 0x25c649c874c92df) (w 0xc124b9c2b10489 0xb34176473d8e7a 0x25de167839c92eb 0xb9e178861d05cd)) (q (w 0x1db2178c6d50e0d 0x8d421d87270eee 0x1c1e0fd831e8dab 0x25e607382db05f1) (w 0x6a4bdc0e70035 0x73417f497d8836 0x8d4367872892ff 0x1ccc3e587b88e53))) (q (q (w 0x260e16f831c9303 0x113a4c2c6290acd 0x10d24c3c5090a2e 0x1cca4c4c43308be) (w 0x239400d498b8f96 0x106c26f48e590c2 0x263e1d88244931b 0x25f24c8c95f0791)) (q (w 0x1ef43dd497d87da 0x19544c9c7510f77 0x265e3ea878e932b 0x1c9c11a49998f0a) (w 0x266e0ff82308e4f 0x2076409881d0035 0xf0a4cec2bf0461 0x25543e6499f92e2))))) (q (q (q (q (w 0xd9433b82eb1343 0x1f324d1c64301be 0x268433b49a58f7a 0x25ea4d4c2e7134f) (w 0x2644173497b81de 0x19f24d5c1bf0536 0x1a8c47c88f50b6a 0x1cd436987cd0d36)) (q (w 0x7f445082cd05d6 0x1a9c45b46d38c8a 0x21c435188f51356 0x1acc45b46d38da6) (w 0x1cd61b2835711f2 0x133c25e8469089d 0x86c13181dd007e 0x23b41ff856f0ae6))) (q (q (w 0x222406f87350da6 0x195c32e88f30362 0xd417e46d38306 0x14542308385086e) (w 0x12fc227801b07f2 0x18e239ac637097a 0x113c16d89ad89ee 0x133c20083f90036)) (q (w 0x8f439ac97b0e6a 0xcd41948205046e 0x6c40a086d30666 0x1ffa369c65d11e6) (w 0x106447986d3130e 0x160403083ed082a 0x26be4af82ea8da7 0xf2414d86a311e9)))) (q (q (q (w 0x61e0c385489363 0xc0a4d9c4bb09b9 0x26d61c9892d12e2 0xf0c4a5c94b0f91) (w 0x1ccc3e58716936f 0xa6c2ce82e90426 0x1ef43a847cb837e 0xffc2b949b98e32)) (q (w 0x19be33786389377 0x1cd24dec4bd1359 0x81411b823d130e 0x1b4e27386d28e6b) (w 0xccc19a83290e69 0x1a4239ac65d0362 0x1ed436349bf8cd2 0x17424e0c0070e46))) (q (q (w 0x270e2b7857304c6 0x1c624e2c37f0489 0xdc44e247198f7a 0x271620389c286e3) (w 0x19d24e3c2cd05d1 0x18942b249c98f92 0x273616b82fa9397 0x1b324e7c2cd0609)) (q (w 0xb6c06a46cd8d9e 0x274603b84368d9f 0x274e2ce81bf0425 0xf0a4dbc9b70ced) (w 0x2756175895f92be 0x184423d85c9089d 0x183a4ebc3ed0c2e 0x174c12ec61704ba)))))) (q (q (q (q (q (w 0x19b412249d98c1e 0x27764a5867493b7 0x277e1ac86430792 0x27224f0c5b90ce9) (w 0x1b6437f49c98da2 0xa6c2da89de8dff 0x1b24363800693c7 0x1b2636d873c8d8f)) (q (w 0xd4436dc7290f3d 0xb5c17b473d86ba 0x1c7636c871c93cb 0x9123a2c6d90e89) (w 0x1b6439d49e783f2 0x1cee4e082348db3 0x8d24e0c3291399 0xe2c34c47238e46))) (q (q (w 0x27a63128562939b 0x9123b5c76b0875 0xdbc122436986d2 0x252c33e436f86fa) (w 0x1e9e3d487a693d7 0x1a6c488477d8efa 0x1a6c351892893db 0x274e14d89d293df)) (q (w 0xbe24f8c7870e2d 0x34c17149f384be 0x27d619489e481a7 0x27de0c781830ff5) (w 0x1b0636186c1000d 0x84a361c74f0791 0x1ea438d49f98e2e 0x276e2d889da93f7)))) (q (q (q (w 0x19ac4fec53d0d31 0x280603687e293ff 0xc0a37cc7bd0df1 0x2282181c30b0c46) (w 0x2062185c8b7065a 0x105439a4a0381fa 0x1cd62c0806107da 0x15ca502c3350cb9)) (q (w 0xa6c4ef4a07880e 0x261e1f689869413 0xbac505c6270ced 0x1b4439987c9141b) (w 0x12fc16f86388da3 0x1f261d986988e67 0x190c3e887391419 0x283e3ea8714941b))) (q (q (w 0xba2508c0c902c9 0x16d4339495f92be 0x8141d886989427 0x28560d8823d0cda) (w 0xf223e4c66d0f91 0xd943fd4a178532 0x19d43d487ce9433 0x1f2c4e986270e36)) (q (w 0x1c6e2da83590c86 0xe121b4c37306d1 0x8e41c4425f84be 0x256c17543838706) (w 0xf1c4b883028713 0x274e19486588f97 0xf2250dc71d0425 0xfec2b74a1d86b2))))) (q (q (q (q (w 0x19ac22785cd143f 0x6c450a8699048a 0x160c2c0806107da 0x1b4c32b86a51202) (w 0x285610084150416 0x2002510c035086d 0x1b4c48080df130e 0x118c510801a930f)) (q (w 0xfec2b9856f0e66 0x1a1c31c84fb089e 0x222c38d88fb142a 0x1974194830f0626) (w 0x1841f681b103c6 0x240435189030b02 0x1a9c45c869b120e 0x105436986570d4a))) (q (q (w 0xc4e19c865c861f 0x195c353830f05ca 0x12ec267430f8416 0xd7c0c083c889f7) (w 0xc3c39a888a8b03 0x195c35286d31202 0x261c1c48308861f 0x78c3218359059a)) (q (w 0x1a9c45c869b120e 0xc3c43981fd1146 0x1c6e32b86a50da6 0x40438d8a051115) (w 0x21cc0fe88a30ca2 0x195c35286d3061e 0x195c35288eb082a 0x158a187c4190da6)))) (q (q (q (w 0x18a42b246218c42 0x184239ac2ed0e37 0xda24c3c61708c6 0x28561ef83db0556) (w 0xf6c1f082b71265 0x4b409786d49443 0x289635d865a9447 0x462513c55b0b11)) (q (w 0x912514c00b0012 0x9641644a2b8bda 0x9f61ef83db04fa 0x136a4d2c9a50f11) (w 0x130c26f4a2d8a5a 0x137a518c10d145f 0x4344724a338976 0x1a5251bc05d146b))) (q (q (w 0x91251cc3a90a5e 0x1a5251dc36b06f2 0x1f143ad4a3d8a6e 0xb640ef82f68eb7) (w 0xfb44bd4a3f8472 0x29062ad858692f7 0x1e4c2ff87bd0f49 0xab41ef47938afa)) (q (w 0xf841d28a3a8f4b 0x18942bd4a4387be 0x1e263de8788948b 0x5123cac7a90f29) (w 0x283c3c747bd82b2 0x283e2da86748f1f 0x97a3c5c7a90f15 0x97e17d82f9068a))))))) (q (q (q (q (q (q (w 0x912523c27707bd 0xf841cf83a50572 0x80418d4a4987b6 0x29361cf82449497) (w 0xbfa527c3a90635 0x28e2528c033006a 0x1741024a398d5a 0x1a0a529c27f0632)) (q (w 0x1642c44a558b7e 0x19cc4a1860294af 0x296625586169287 0x288a366c6cd000d) (w 0x5cc0a281470102 0xe94523831a94b7 0x25e04b80bc948f 0xc6a4c7c3b5131d))) (q (q (w 0x9fc18f4a5d8506 0x15f213fc2d7125e 0x107421a4a5f8ab2 0x27ce4f982fa94c3) (w 0x1a62531c52f09b9 0x299e1c58a658baa 0x1fae14d82990fd5 0x15fa3aac7570ea9)) (q (w 0xea44974a698ab2 0x29b604d848a94d7 0x77a537c9db0d25 0x29c617d84cf07fe) (w 0x10d2539c9990acd 0x198431c4a758956 0x47c008811a94ef 0x47e2e08a1e8237)))) (q (q (q (w 0x287e1bd836d0489 0xe1e11b823d070d 0xf1253cc55b0b09 0x230a1e2c5b513d6) (w 0x276a53dc7e1053a 0x29f634b86950bce 0x1984183838b0d29 0x253c53e4a7f8c4e)) (q (w 0xf824a7c5df0f92 0x1a52540c3730572 0x2a0e4ed82450766 0x294a04ec4890139) (w 0x6cc17144898362 0x10961f6842485c7 0x15722f8c5ad0be1 0x6c4102455d87e2))) (q (q (w 0x8260d88208840b 0x173a103c1b1040d 0x16ac2e845cf8b56 0x174e2d585d28ba3) (w 0x7720efc1af03bd 0x6bc0f041dd835e 0x34e1a680d283c3 0x7ca1a6c32514d5)) (q (w 0x6a40fa41f38352 0x10461f3841083eb 0x176a0e4c1a70391 0xf941fb45db8b4e) (w 0x17762d385dc87ef 0x25d20e5c1a70395 0x4444b449758c7e 0x266e039899a92d3))))) (q (q (q (q (w 0x275a529c32f0cb9 0x90451f49d78476 0xf1632083c48483 0x25da51fc61f14fd) (w 0x1b2c0034977859a 0x1e36280068d97 0x14a017c6d7005d 0x1bc406240538dba)) (q (w 0x31637980c48d8b 0x8d236bc71f0469 0x1c9411a46dd8e42 0x9563958254846b) (w 0x10ea378c7670875 0x1db421d46f38ed2 0x10ee3b7843a8e3f 0x13c222ec77108b9))) (q (q (w 0x1ecc31544f18eea 0x18ae3d8862a8e43 0x1bb2362c7d50d89 0x1e0437e46ed8f52) (w 0x1c2e3c0870a8dfb 0x312029c78100a5 0x1e0427840c58f02 0x1c263ab870889e3)) (q (w 0xba377c7570ddd 0x1d5c12a402f8eae 0x1b5e3e186d684ab 0x1a378c7c30de1) (w 0x1f1436e40078f8a 0x1bce3e286f28dbb 0x1c3a370c7b50dc1 0x1ed4388470f8f6a)))) (q (q (q (w 0x1c963da875c8e23 0x1b8a11ac79d0469 0x1ddc37446e38eee 0x1c063bb87008dd3) (w 0x1dca395c7770ebd 0x1ddc36547578eee 0x1c7e3bb871e8d97 0x6a375c74b0dd5)) (q (w 0x111400d474b91ba 0xfbe1f7801a888b 0x6a1f5c3eb0035 0x236c00d475d907e) (w 0xf8e1f1801a8ebf 0x6a1f6c3ed0035 0x10fc00d43f187e2 0x112e225801a887f))) (q (q (w 0x6a3b3c86f0035 0x22d400d476991a6 0x1dbe474801a8edb 0x6a3b8c8e10035) (w 0x227c00d47739196 0x1dde46b801a8eeb 0x6a3c0c8cf0035 0x1ff400d479d910e)) (q (w 0x6600c844e8037 0x113a3d4c843089d 0x54227400f801e 0x113e42c87a8802b) (w 0x15723a5c8590e95 0x6cc069455d836a 0x1d760d2875c81a7 0xf8a3afc8570ebd)))))) (q (q (q (q (q (w 0x6d41f843e39082 0x1d9e418876687e3 0x1db23b4c84f0ed1 0x21943b7476d907a) (w 0x1dc642e87708edf 0x1dd23b9c8470ee5 0x214c3bb47759072 0x1e0642587808eef)) (q (w 0x6a3cec8350f39 0x6fc39a401b8fe6 0x1ea64ca83c88e6b 0x1ec60df898505d1) (w 0x1ece1ab8359101d 0xb3e16882cf0e75 0x1ed625583ff086d 0xbec4f9803503bd))) (q (q (w 0x262c3c387b08f87 0x6447247b18c8a 0x1f16490800f002a 0x18943a787870ac9) (w 0x6fc2da89e30792 0xba23eac59d0c8a 0x1f3436c87890e36 0x16742da86750fa6)) (q (w 0xc1a38dc643037e 0x283a3f9c393020e 0xe1417c47fd8c82 0x20fe318866d13e6) (w 0xb3432a898105d5 0x210e4c7831c9083 0xf0a427c3f3099d 0xd5c3d448539326)))) (q (q (q (w 0x214e429865490bb 0x24b2308c5df0c21 0x74c17d486f932a 0xd641af87f6910f) (w 0x18ec31e8910913f 0x1b1609586c4916b 0x189439b878b0ac9 0x19142ce871b05d2)) (q (w 0xba2465c5b5037e 0xadc52648cf9322 0x234e1f083db0556 0x1f5246bc3a507bd) (w 0x1f560c7829b06b2 0x1c6e38d86271195 0xbda465c4f309b5 0x90416c88db807e))) (q (q (w 0x23764f583c88483 0x238614d85b50c82 0x24ec2b286250ce5 0x2382474c6410f0e) (w 0x19a434a4981831e 0xb6412082f8930b 0xadc15582448483 0x3de07b86c69323)) (q (w 0x264e24784930875 0xf224cac1eb14bd 0x169c2ff49e38536 0x69c10949eb8b4a) (w 0x42c06a4a0f8352 0x38c09b82db0986 0x4de03888e481c7 0x29362d0859d121d))))) (q (q (q (q (w 0xbf2535c5390f89 0x3bc3b64a7f836e 0x2a1e08984dc950b 0x1564544c1eb0afd) (w 0x39c07783e29517 0x2a3e20b842e951b 0x24da548c4650f89 0x141c3e24a938826)) (q (w 0x12ec5498a958a2a 0x2a6606c86ca952f 0x2a6e209854109b5 0x3c00a80190ed9) (w 0x2a7e07984dc953b 0x2a860458077017d 0x25a551c6a11309 0xebc1ee409780e2))) (q (q (w 0x6b42b2884c87bb 0x3fc07b4aa5834e 0x6ac54f830881ef 0x18e207fc4bb0352) (w 0x3ec1834a9f85b6 0x259e0888966954f 0x2aa62758a9711ed 0x19da555c5b50ac5)) (q (w 0x10da556c3550cca 0x25c4724aaf8802 0x14243e240979542 0x38c04b849d094e) (w 0x60c0bd880d1056 0x1fb414488f702de 0x1f12550c4eb053a 0x2ac628485171526)))) (q (q (q (w 0x2392559c4bb101a 0x106420d855d153e 0x264c2a4851d09b6 0x2ab433086630e52) (w 0x248448f885f0ce6 0x243c32085b511c6 0x25a408588e4953f 0x20ac4b0c961156b)) (q (w 0x2ade47b84bb1282 0x1564073884f0ac5 0x106420d891711ca 0x136a427c4bb1282) (w 0x2ae647b84bb0a3a 0x10bc06b80650251 0x3cc3e283f9099e 0x2a4c26d84df0a72))) (q (q (w 0x2ae42a48abb891a 0x1f3437f8789109e 0x2a843208a9f0fa6 0x16d414682931566) (w 0x24ac4a08a4d121e 0x13ac47b84bb1552 0x136c279851a953f 0x158c3ac83f708a2)) (q (w 0x2ab40e086250dae 0x24ec474884f0ce6 0x50454f877b0f0e 0xa3414984bb1566) (w 0x247c42f8a4d0a8e 0x243c32085b511ee 0x2a7e55484eb1256 0x2a86275817b156d)))))))) (q (q (q (q (q (q (q (w 0x23da558c4bb1561 0x79c3c9496192c2 0x1e4e312861f0bb2 0x1dfc4278ab90a91) (w 0x180c3d187ab0f0e 0x39c09b47ab91ee 0x1f141fc84cf085e 0x245c20c84db0a72)) (q (w 0x264c3f687290f26 0x247c42f848d092e 0x12ec549894111c6 0x2ac440683670f56) (w 0x19f43398663067e 0x4de32085b511ee 0x180a19fc1151469 0x1e243d3884f1576))) (q (q (w 0x1f4c3e687cf0dfe 0x293425d8aa1026e 0x243c32085b511ee 0x2a7c55484eb1256) (w 0x1e4e2ea8614826f 0x1cb21eec6ab07b9 0x136a152c2a50dae 0x1b343b047ab8832)) (q (w 0xf94015884f87ee 0xb5c19282f8946b 0x2a8634e89be953f 0x26ca554c3b71309) (w 0xdcc53e4ab78226 0x1aac19283a907b2 0x6a40d382149573 0x2af6125867c9577)))) (q (q (q (w 0x19ca1eec19507b9 0x150c40d4abf93d2 0x13e027857e9583 0x9b6138826d14bd) (w 0x13a138c78b0f7d 0x150c416404d809a 0x2b0e2ef8616809f 0x21a562c5590ac5)) (q (w 0x1d6c1fb445588aa 0x2b1e2ef86968eb7 0x2062564c4190b09 0x191c5344acb8a86) (w 0x16f4125867494d3 0x2b3e4f48674959b 0xf0a568c04107d5 0x2b32569c351071e))) (q (q (w 0x852566c5bd1396 0x543b44ad58052 0x2af256bc00f0032 0x1ac10c4abd849e) (w 0x191c52f4ad98382 0x2ade2a18ab695b7 0x2b7637d89fb042d 0x2b4256fc5df0b15)) (q (w 0x230454e4ad1835e 0x2b8607d8308953b 0x146a571ca931539 0x2592572c4cf08ca) (w 0x29a1bfc37f0b8e 0x6440e40a78112 0x145c5714ae7802a 0xfb2571c4bb0a12))))) (q (q (q (q (w 0xa443934ae98032 0xae453e4aeb8516 0x2ae635583a91572 0x6400780150ee5) (w 0x64c04b4aed91e6 0xe763a4839c95df 0x177c27186330b09 0x26e410b4af18832)) (q (w 0x26e60f28391078e 0x1614244862d0d31 0x10642ef8adf15e2 0x2b7e19f84dc8913) (w 0xb6c07389f314e1 0x106c26d4a719282 0x106c08a84de95e3 0x13fc2098a9095e7))) (q (q (w 0x39c06a8a31099e 0x2b7c57988e5021a 0x13fe25d894105ae 0x1f1425283f9085d) (w 0x136c26f853900aa 0x2a4620d84bb1526 0x13fc19d8a7111ca 0x218410584bb1282)) (q (w 0x13ac09b892711ee 0x29c6038843489ff 0x29f257ac64f1329 0x85a57bc6ab1266) (w 0x24cc5374af98f1e 0x29be35582b9055a 0x14744308ab9115d 0xe5c1cc82a495f7)))) (q (q (q (w 0x26542d98792854b 0x1d043c387950aca 0x84415283030e7e 0x8460f5864f0ab2) (w 0x179433584510f89 0xe6434b86950daa 0x247c42f838b072e 0xf3405f42a591c6)) (q (w 0x1854318826705ee 0x6dc2ea86910d2e 0x27ec3ca8213132a 0xa9418187938e82) (w 0x3ec28f85210422 0x1fb425783dd1056 0x247c42f806500da 0xae41b98247077a))) (q (q (w 0x2bdc1bf892b0c82 0x1aac43089210a3a 0xf760f5864f124e 0x6dc134808f12c1) (w 0x1e642e4871d042a 0x179433589950f8a 0xebc34b86950baa 0x2bdc15c83730d56)) (q (w 0x7ac32788611242 0x82c28e8489122e 0x136a047c8f715f6 0x15fc2ea8409050e) (w 0x1d043ca8961932a 0x147c29082a50606 0xf74047882b01f6 0x248457b82470d56)))))) (q (q (q (q (q (w 0x7ac327855910c2 0x82c28e8489122e 0x164c47b892715f6 0x23dc1058489122e) (w 0x158a047c51d124e 0x2ad44d942a5934a 0xf7641584bb1282 0x4dc275808f121d)) (q (w 0xcc3e1408f89fe 0x1f141fe84a5085e 0x14e429f84d9146e 0xc9455c834d149e) (w 0x15fa26cc86105ae 0x15642c9899508ee 0x1cea3e1c1eb0c9e 0xc0c16982d50732))) (q (q (w 0x1e4c4d2c0fb15c2 0x1b43f684af0422 0x217c032806b00ce 0x91c1de88e3123e) (w 0x193c2c982b906e6 0xdfc495864103d6 0x1aac430892115ee 0x29fa108c0fb124e)) (q (w 0x4a410a82cb01ae 0x1d1437f871d15c2 0x1e644b0479381f6 0xdcc35582110f26) (w 0x164c430892115ee 0x245c0f5864f0ab2 0xf7410589270912 0xf762ef89868423)))) (q (q (q (w 0x6ec109824f0ac9 0x1e1c57089a50c3a 0x1e643c887450e3a 0x1904278862a8913) (w 0xb5425c86630262 0x171400386f31256 0x175420886150ec6 0x12244ca857f0f86)) (q (w 0x1144471891f10be 0x164c0f5864f0ab2 0xb0c1ee8917000f 0x1ac033806d0fda) (w 0xf72098c4a50d56 0xf7635585df14de 0x1c04a840d00a5 0x85c10a82890382))) (q (q (w 0x1f0c3cc87970e3a 0x1b6a003c1eb01f6 0xb4c1cc85db0376 0x2b841818995042a) (w 0x1bec49c899713f6 0x7ac32780fb0dea 0x2561fc84ce80a7 0x103609480d70976)) (q (w 0x10342c9800700a5 0x129409883dd122e 0x14fc41587c501f6 0x22bc10885390a86) (w 0x218410586ab09b2 0x243c490891f10be 0x4dc275892711ee 0x1eaa003c08f09fe))))) (q (q (q (q (w 0x102427040538976 0x106421a408f81e6 0xb0c25780968263 0x231441587ed01c6) (w 0x63c0bd818d101a 0x249c003816f0306 0x1e09b84eb11ee 0x162a04bc3470481)) (q (w 0x18b42c240e38bc6 0x1d143cc41378d22 0x9061dc8a7c8423 0xf0a1a3c35f136d) (w 0xa2c4dc440d93ba 0x136620a858a8913 0x1b2438a44ff8bc2 0x2aec4f885668c57))) (q (q (w 0x195a364c1a7035a 0x2be42bf46f38d46 0x164c2ac864f03d6 0x1e5e37e81288f27) (w 0x4a2430c69b12c9 0xab412249618df2 0x16c434849958572 0x6cc0d782f6934b)) (q (w 0x26962d689a4936f 0x6a1bfc37f1265 0x1fba4dcc0ed01de 0x26e607689b90222) (w 0x2776209841b15d1 0x133c232850915cd 0x12ec4a080ed1526 0x2a22232c7ef104e)))) (q (q (q (w 0x28de3c885590c9e 0x20b253fc35f1301 0x1a8c4148a7f0d36 0x2a2640d882308ca) (w 0xfaa55ac6a3000d 0x145c2678019002a 0x20e4573c0ed0a12 0x2ba625d87f91156)) (q (w 0x247400c80150ee1 0x1e1c49d8abe95f3 0xa6c2da83c70e9e 0xfe42848af90b3a) (w 0x250407684cf07e6 0x177255fc6410976 0x7ac0f2848f0db6 0x1e9c18186030bfe))) (q (q (w 0xf1c3a687531272 0xa6c2da835106ba 0x1fc440589810b3a 0x3ec1c98abf100e) (w 0x260657187fa8db7 0x2194407892515cd 0x2b5a432c4bb1282 0x3b426783f90a12)) (q (w 0x219436d890b1006 0x1a6c5498ae91302 0x177236dc4bb1282 0x794470848f0e7a) (w 0x27ac30185ff03d6 0x1e1c3d38303154a 0x1d343a787531272 0x167414d85b5078e))))))) (q (q (q (q (q (q (w 0x2ad436d473d8c82 0x21960038a890652 0x1d3455ac939060d 0xf0c313861f157f) (w 0x2b8e1af8641068e 0x22944588a7f1159 0x2b8c4f74ae79136 0x1a2c2c54ae3921a)) (q (w 0x2422574c41900a6 0x7ac574891914fe 0x1d3449c830303c6 0xe4c571829b078e) (w 0x62571c0fb0d36 0xfb422882db135a 0x136c36a855d00be 0x147c29080531366))) (q (q (w 0x147e25d89410a3a 0x133c03880e707d9 0x2a741fc8437085a 0x2504246899309de) (w 0x2bee41e88bf1166 0x834313861f15c1 0x1d1449d88e90ce6 0x2bec2a487830ef6)) (q (w 0x12ec14987290a3e 0x20f445f88b31076 0x16d4320859d1182 0x1e0e1cc83971176) (w 0x22f420488e9146d 0x147c02984db0376 0x20ec45d84bb0a3a 0x230441e88bf1166)))) (q (q (q (w 0x22f228fc399072e 0x20f60f181eb15d2 0x1df6301877d0a91 0x1ca40dd88e913f1) (w 0x1e0c28f877d15f6 0x20ec25d83970732 0x22ec2da859d117e 0x106c03884328a3f)) (q (w 0xfcc26780e7150a 0x24ec33986250ac6 0x147c181873f0f0e 0x167432085b5107a) (w 0x22ec3f088c71186 0x2a4c57380fb15c6 0xca425d86a30d36 0x147e00388651512))) (q (q (w 0x10da3c1c4bb1281 0x20f625383fd87fa 0x6bc1a789b905f9 0x1dc44708a7f0366) (w 0x1db43b7876907da 0x26cc3c184db0216 0x19ca0a9c1530976 0x16e446e476d8cc6)) (q (w 0x1a6c0a9486586ba 0x54e351854312d2 0x10d228fc51f000e 0xa0c10248dd80ee) (w 0x20f2141c5890b0a 0x2b9c36d483d80ee 0x26e600386a30d36 0x20624fcc05500f9))))) (q (q (q (q (w 0x26e600383291372 0x119635186db08c9 0x1b6e21a89890965 0x2b8c41187931049) (w 0x1024351806d0532 0xa743c94a378832 0x28dc45d88c3117a 0x1a8c03684090832)) (q (w 0x137c4fc86da8f27 0x1a8c54984650f26 0x12ec051820b0a8e 0x16bc2ae44658f06) (w 0x119619484648abb 0x1e4e21a80370859 0x147c00384651371 0x18e20a9c00702a6))) (q (q (w 0x28c426d83f10d0e 0x147e0f587ca88cb 0x19724dcc0e7099d 0xbe20a9c00702a6) (w 0xa142f848db91b6 0x28de4c289bf13f3 0x1cf2542c055085d 0x195a544c0fb0726)) (q (w 0x17fa0a9c00702a6 0x1e9c2b28a5f041a 0x106c08a84e0841b 0x2b8e26183ee94bf) (w 0x54c573c3330cb9 0x19045094153800e 0x63c0c1898095f7 0x54e003815315ce)))) (q (q (q (w 0xbe24c0c5e513b1 0x19724ecc0ed06de 0x1c4508afd8652 0x63c5444aff82a6) (w 0x2c0637980069513 0x26c0b4814b016d 0x14245768545093a 0x1cf40c9838b0a2e)) (q (w 0x19403681230fc6 0x207c0c78a7f0ffe 0x22dc57f88f91512 0x17720a5c15311da) (w 0x1e9c10b85ff03d6 0x123c3e987cf0e3a 0x158a0c9c9430ce6 0x1c743c38ad907ee))) (q (q (w 0x14943d687a30872 0x198c4c9877d0c06 0x1de43cf81930c4a 0x52c24487290ec2) (w 0xd7432088451512 0x232447888e106a2 0x23b42ce829b0b6a 0x22dc0c78aff11f2)) (q (w 0x2c0447a414b82a6 0x1a0a5c1530296 0x207a0c9c14b12a2 0x2b9c0c9448981f6) (w 0x9b41e34525800e 0x14602884108e7b 0xd1c3a686271569 0x1d8607d8393125a)))))) (q (q (q (q (q (w 0x193c1c881ef0609 0x3dc0f883088ef3 0x1df639387230d96 0x11c623984710af5) (w 0xc605e80310175 0x2ee07d83930605 0x161a3bec64f0ef9 0x19d2187c585061e)) (q (w 0x3c1f648e186b2 0x133c2858501018e 0x24ec3fe494380be 0x11ac0a7809294ff) (w 0x2dc05e825b0072 0x53e24084248073 0xdb450f899511ad 0x177c537446b9492))) (q (q (w 0x292602b8a5691af 0x281a52bc5c10c31 0x1a9c32d4a6f806a 0x16d4152867c9513) (w 0x11aa152c64506b2 0x125c301446b8d6a 0x2a0449983da956b 0x1614369858695ff)) (q (w 0x2c062ad856e8da7 0x1d9a142c28514b9 0x81a52ec0ef01ce 0x156c3694b0380ba) (w 0x15643208aaa960b 0x2c1e20c842c9557 0x1a5c34a828513b5 0x1a9c34a4285931e)))) (q (q (q (w 0x2c2e13b82069613 0x12ac30c4b0d8642 0x15642c78564961f 0x1264542893c9623) (w 0x1404266850b002a 0x6ac182493d8836 0x156c31c43058352 0x2c4e1ac871a950b)) (q (w 0x233258ac5e70d2d 0x10542c24b1789d6 0x1a4258dc5eb1633 0x14cc34b4b1d8bbe) (w 0xf8a590c5e5163f 0x133a591c019001e 0x1ee432a4b2587fe 0x2ca613181dc964f))) (q (q (w 0x172c334837b0d05 0x172e27488c886f7 0x15da341c55b1375 0x286c3c64b2b87fe) (w 0x2cb636c878c9437 0x2a9a597c41309bd 0x1c5c10c4aa7859a 0x2cce27388cc9663)) (q (w 0xf0a59ac41f126d 0x10644c44b37957e 0x2cee2ea857a9673 0x281a59ec6a50cad) (w 0x1adc32b4b3f83b6 0x2d0e0cb85549683 0x2bc25a2c4bb09b5 0x130400a4b478976))))) (q (q (q (q (w 0x262426f84e108fa 0x2d2602b805d086a 0x4fa5a5c05d09bd 0x17340ee413f89f2) (w 0x1a444fc869489f3 0x27e61ff856e8b9b 0x2d36166864305d5 0x13ea5a7c35705d5)) (q (w 0xb341754b5187fe 0xe4c0bc83c296a7 0x2d5e25d896296ab 0x2c8e46c80151645) (w 0x2a4a5acc2790c29 0x2c8c2e58b5b8976 0x17422e5c5010a16 0x12fc5924b5d84ce))) (q (q (w 0x2d862ad857296bf 0x1a5a5b1c98b05d5 0x27825b2c47d08fe 0x195c47149e186ba) (w 0x14dc5a14b678b96 0x238c3528b669687 0x130457845cb8b96 0x2da6273852496cf)) (q (w 0xba2599c5cb1665 0x1a9c32b4b6b86b2 0x11a429c8b2296db 0xbd4546857715e2) (w 0x12ec1ff8a93164a 0xa0c5a48588951b 0x17e42bd4b498832 0x19f40c783c90bee)))) (q (q (q (w 0x1b644cb874f0fa6 0x35c17587311316 0x23341f483e7164a 0x2ccc46484bb059a) (w 0xd6444e864f0c86 0xf9e2e5895111ce 0x2344152c58f0549 0x239c1f483e507ce)) (q (w 0x2db445943e792a2 0x2ce459143e787ce 0x2a4c57485390442 0x12ec38d886d00a6) (w 0x14a1f4c65d06b2 0xfa44688b050d16 0xf9c46a8b6d1166 0x172c466895111ce))) (q (q (w 0xf9e59988c90cae 0x21b21f4c55b1691 0x172c4668a0502a6 0xf9c4428b331192) (w 0x54c546865c82a7 0x2ccc46483e7110a 0x54c37988de82a7 0xf9e24d861682a7)) (q (w 0x54c47185cb162d 0x172e1ff842c82a7 0x10d244ec4130936 0x130426e48d1882a) (w 0x237e319856e91ab 0x18cc2b98b290add 0x2c1634d865a951b 0x77258bc4bb14c5))))))))) (q (q (q (q (q (q (q (q (w 0xedc191426184c2 0x2ca61ac83c29647 0x1aa421e849f1301 0x13742118ae29303) (w 0xa9c4b94ae389c2 0x120c02c842492e7 0x772599c42d086e 0x12745364b498082)) (q (w 0x12fc07386ce94db 0x28460638a108d9f 0x2dbe24c84a30029 0x2be648e800f15f1) (w 0xbce06582f305c5 0x2dc628b850915f1 0x232a167c2cf05d5 0xacc11648cb8982))) (q (q (w 0x289a159c075039e 0x94433e4b738832 0x24ec4c5836305d2 0x291e3188a4684a3) (w 0x21225bac2db0eb9 0x2da44244b77967a 0xcd4417855f0d4a 0x6ac5b54b798cae)) (q (w 0x1d725b5c643034e 0x2df617c8b7b818e 0x274a5bfc0e70eb9 0x3bc4434b818d36) (w 0x1c1e08a8706910f 0x4545c1c4e91089 0xd7c0ba8852970b 0x236e46d8b7c90a7)))) (q (q (q (w 0x1d725bec29d141d 0x7ec0738b87910e 0x2e2619382d7063e 0x2e2e0e98033045d) (w 0xc645c58b850eb9 0x31c1938afd10be 0xc6c02e8b86970b 0xb5c5c480c7170a)) (q (w 0x13a442f4b85864e 0x8aa5c5cafd1713 0x43413c875d03a6 0x1c1c0fb827f0636) (w 0x2e1a13fc2d7064e 0xb5c1938707021a 0x221a5c3cb8b108a 0x912443c32705ae))) (q (q (w 0x130c06a834b13e6 0x2e1c49788870eba 0x2e2c422870704fe 0xc9c16b8855034a) (w 0x1e0c3ae40d5970a 0x13a44228115021a 0x290213fcafd10be 0x3bc5bf434b8402)) (q (w 0x167c5b9884c8e0f 0x28c43c9875c910f 0x211444384190406 0x168442d84ab1716) (w 0x2bf442f859910a2 0x2122443c0d5105e 0x217c4438a4189d6 0x149c4ee488795fa))))) (q (q (q (q (w 0x1064534885096e7 0x29cc5c2c1a90812 0x69c21b843507e6 0x2902539c63d035a) (w 0x2bf442f8a73095a 0x1e3c55d4b87910e 0x1dc3ae8a31170a 0x217c5c3806500e2)) (q (w 0x221c06a882f15fa 0x12ec579807c8f1f 0x10ca55dc0d50f06 0x128c3c189b316e6) (w 0x1b4364884907e6 0x2aec53984eb04fe 0x213431e878f0fb6 0x2bf442f8855034a))) (q (q (w 0x35644380d5105e 0x26cc1ff854b086d 0x217c275827f1092 0x26e206ac0d515fa) (w 0x1d742618a310852 0x35455d807100ee 0x35657e885f1706 0x1d7213fc29b141d)) (q (w 0x152e00780150032 0x21223aec1010611 0x29023c7c50d09ce 0x221e32b885f0a1a) (w 0xc12520c55b1591 0x217a539c3c712e2 0x1a6c42f4abb89d6 0x221c286884909d6)))) (q (q (q (w 0x21541f48192910f 0x193c4288651108a 0x281441786a51092 0x195c06a88370d4e) (w 0x15fc2a1808e8327 0x24e44cb88110612 0x283c53987150726 0x6b40d581a90536)) (q (w 0x23e41d80d5106e 0x195c04786a310b5 0x2cf4424818f0326 0xcd441783331076) (w 0x29ce379885a811f 0xcd4417808f0b2e 0x23c1f48850811f 0x20bc59e88490296))) (q (q (w 0x35442a83350666 0x23e32e84d1110e 0x215429d85410a95 0x6ac0d4875c8297) (w 0x20ec13f87151272 0x64c06a883715ce 0x23c4228a05105e 0x156c23489c2811f)) (q (w 0x165c1ff88511602 0xcd45bc882f109a 0x17cc44388550cba 0x2e24047ca73011e) (w 0x64c4ab88448327 0xc2407980bb1022 0x1d140d581a90c96 0x35441b808f10be)))))) (q (q (q (q (q (w 0x14bc422427f8f82 0x1cc5bf453b8326 0x216c42687b5164a 0x16642ca8591105e) (w 0x1e0c29d805310a2 0x195427588490976 0x218c31d864b04fe 0x20dc047885f110e)) (q (w 0x9fe0c9884501aa 0xda417b8a5116e9 0x8ac11981ff03f2 0x20ec1988855034a) (w 0x7e4071453b84fe 0x18d446d8b5681c7 0x38c1b485df0b0a 0x21540d282bf1336))) (q (q (w 0x9fc41d83310832 0x19541388aa481c7 0x192c426859b0b6a 0x218c31d80d5106e) (w 0x696047885f110e 0x14ec1fd82b10ba1 0x156c0ea85710ae6 0x221c071885b034a)) (q (w 0x5aa071c27f1076 0xe2c3ed81950a86 0x2b841828b7d1022 0x1d1438e805d00b6) (w 0x156c3e085890506 0x216c2d081a50caa 0x18ec32581ab0352 0x9fc41d888710c6)))) (q (q (q (w 0x35441b808f10be 0x656071882f0832 0x1624141805d16ad 0x696071841901aa) (w 0x29d41f980650d91 0x167c42484ab085a 0x6942ad884d000e 0x1064071882f032a)) (q (w 0x23c42f863b09a2 0x2112003c88710c6 0x2a92003c0070326 0x2122071c84d0b6a) (w 0x1c1c42a84eb127a 0x23c42f8193108a 0x6560c9884516a2 0x11dc208875b0ec5))) (q (q (w 0x159c2be857f0b76 0x1edc3c38997154a 0xc0d486550f72 0x192c0d681a7000a) (w 0x64c44388630c76 0x21342c880d5106e 0x217c0038851032a 0x24cc3d24003811e)) (q (w 0x1657f8a8106d2 0x1e0018b6b1065 0xc419864301c5 0x145c284854a811f) (w 0xcb45c440d590aa 0x64e35c865681c7 0xf9a0cac3370cb9 0x262c00341a58bca))))) (q (q (q (q (w 0x7e65b6883a83ab 0x8ca0eacb8903aa 0x63c5bb4271839e 0x1d3c539829b0792) (w 0x13a442f835904ff 0x20bc001883303aa 0x20ec274885f065e 0x1d7441b40e381c6)) (q (w 0x1cfc0d581a901c6 0x168432a40e383aa 0x75623184368357 0x1972182c4630add) (w 0x38e274885f01c6 0x195a1f3c5df061d 0x1e3c431453b8d62 0x262c59340e381c6))) (q (q (w 0x1b261968a888a83 0x192442f8651106e 0x197442f470781c6 0x9fa3adc0e30c92) (w 0x20cc1ac8b6b1316 0x1d6c197882f0006 0x192442f8651106e 0x9fe383883b01c6)) (q (w 0x9fc383c95110c5 0x38e071864910be 0x1c1a13fc7d30ced 0x1e5b6883b000e) (w 0x216c507829b03f1 0x1c39b89fb0de6 0xfa418b8a26800f 0x21344288b570832)))) (q (q (q (w 0x1c2ce85970cba 0x38c42288550416 0x10ca003c6f310b6 0x7e620c8a270442) (w 0x137c019805516f5 0x1c1e07188450866 0x2ec07f85431021 0xd5c17387311272)) (q (w 0x1c1c20980d50fe2 0x35c0fc88510c9e 0x69c0d48b2507fe 0x20dc25d80031066) (w 0x197419b883b14a6 0x1c41780e3108a 0x12ec38384ce81ab 0xf1a07fc0e3108a))) (q (q (w 0x1e1c3a685690bf2 0x2ec0bc873f1272 0xfe40a588110726 0x106402980ff07e6) (w 0x2134322858f10a2 0x6b40d381a901aa 0x1bcc42d80031066 0xcdc41d8a53106e)) (q (w 0x20bc07188450cba 0x35404740ff800e 0x218c5b587370f16 0x197419b883b0d36) (w 0x216c00188330cae 0x3fc003882f0de6 0x1e42a854a8007 0x2aea047c5ed0695))))))) (q (q (q (q (q (q (w 0x140400340038006 0x104c26d40078a16 0x3fe29784da81ab 0x1c06ac52d01a9) (w 0x211425d80031092 0x11b45ae400381c6 0x38e350837a800f 0x2b6a0a5c59114d1)) (q (w 0x19443f941a78b22 0x6b6334883e8353 0x21020fcc4491301 0x6241a3434b8c96) (w 0x163558004868f 0x21721bdc6ab06fd 0x192c437437f8c7e 0x15a632287348a97))) (q (q (w 0x2b32383c641159d 0xa5443247358492 0x1d8e2c98af48eb7 0xf721a5c63f0695) (w 0x190439a43dd8886 0x16642cf89088e6b 0x21f403d87ec8f1f 0x21f403988e48f4b)) (q (w 0x1fc60638a2e8fb7 0x15640df86450acd 0xc06e8a988fe7 0x30c026873a9023) (w 0xbb4174826f067a 0x1b644e783090426 0x193c16687450e3a 0xba219ec00303d6)))) (q (q (q (w 0x1b6419e82130496 0x92e0f582cd0e3a 0x9b413a862b0425 0x1d8c0f5864f0b26) (w 0x13406186ca867b 0xbb42b383090056 0x1c544c587871272 0x54c16686450e2e)) (q (w 0x6fc32785590602 0xae00181eb0b26 0x1b64125802105d9 0x1361808153059a) (w 0x1594012845707ed 0x854026878d0ace 0x1914393872b0056 0xcf42ac81eb0b26))) (q (q (w 0x1d8c2d381bf059a 0x12e439040258006 0x1c941fb402b8cce 0x92e22b80c38ed6) (w 0x94125802b109d 0x159c2b28457049e 0x54c322804d0f1a 0x1d8c2d387c30602)) (q (w 0x15fc10a80490426 0x156432781eb0b26 0x139c45b402b8006 0x193448b404d9172) (w 0x242c56b424b8c92 0x12e63348638867b 0xc220f9c04703e5 0x162a315c10505aa))))) (q (q (q (q (w 0x1a1431c46678bda 0x192432588a08e2b 0x22bc32888f68e43 0x272c3fe47258e42) (w 0x16342d68a2a8e57 0x20be1d78a3c8e77 0xf022b4c7870ad1 0x1642704833957e)) (q (w 0x1a7c554483780aa 0x20fe0018a229077 0x1b02420c00314b5 0xc36646c18006) (w 0x1b1e00186c68d9b 0x1c9a365c0030d95 0xc39447278006 0x1c8e00187228e53))) (q (q (w 0x1b7236bc0030dad 0xc11a46dd8006 0x1b5600186d4846b 0x28d2422c00315d5) (w 0xc07b48498006 0x1df6001877c81ef 0x21c2001c003059d 0x100421942cf89ce)) (q (w 0x1b2c38981f4909b 0x2c9431989ba83eb 0x106418b858a8e27 0x184a427c65d16ae) (w 0x1b7a428c26304ae 0x1e02360c06f0d82 0x240400c800f002a 0xc24314857c8dbf)))) (q (q (q (w 0x43426e4855932e 0x6fc176485b8986 0x2176230842e85db 0x217e1fc80950066) (w 0x218e11880350455 0x2792432c1b113cd 0x108c2c4486f864e 0x25c4496488783fe)) (q (w 0x1944080830691b7 0xf2c32d493d859a 0x16ac4fc43cb87a6 0x25c648589578b5e) (w 0x16b42c380610b09 0x3ec18149818b5e 0x13ac36f499b83d6 0x269629789a4939f))) (q (q (w 0x13ac274890115da 0x110c224844d07a6 0xf4c1e5892087a7 0x84c0db85708797) (w 0x15d21e9c5af0b56 0x13a447949e787fe 0x16bc2d589e6941f 0x288e2dc86d493cf)) (q (w 0x1a4a513c6a70d25 0x28ae2d885ad0796 0x248451586ad139d 0x110c2d685b1144e) (w 0xf2e1e5844d0892 0x2122513c1eb042d 0x6fc173484981b6 0xc6c581831c9457)))))) (q (q (q (q (q (w 0x286e50d8564945f 0x16bc2d884bb0c71 0x2b245764a3585ae 0x112422185ad09d2) (w 0x85a221c5af089a 0x1464404444980da 0x2d242b7444d924a 0x16bc2d5823b0ae2)) (q (w 0x296e02e8204947b 0x1972221c4431241 0x16bc2d68587043e 0x12c43074a698886) (w 0xb1c36989010d6e 0x8ec2218a69058a 0x16bc2d5823f0b5a 0x25ac2b844438796))) (q (q (w 0x16ac121823f1216 0xd5c22646b78b5e 0x150c34c444d86b2 0x16c4297869892d7) (w 0xb5c18d4a698b5a 0xe4c4b5882694e7 0x25ae2d685b10716 0x1fa253ac3cb1182)) (q (w 0xbda3f4c18b00f6 0x1e41a7874b05b6 0x88c3f487a900e6 0xf2c4608289044e) (w 0x89e22189130c8e 0x133c3f4c41b12f5 0x22aa540c4bb0866 0xf1c1a7886f12d6)))) (q (q (q (w 0xf2c46082890f52 0x191c32a87c10eaa 0x2022437c4431226 0x6dc43781810a1e) (w 0x1e1c54083f30ace 0x23cc48086550f72 0x230442c84e909d6 0x89c2ac86470796)) (q (w 0x18f422189130b22 0x16444b842278d6e 0x209c2978a868d6f 0x22ac27581791202) (w 0x1f043aa83c114ea 0x113435b86550f52 0x244c32382890976 0x89c449863f0886))) (q (q (w 0x89e50783cb1182 0x1a6c4b685190701 0x16ac121823b10c2 0xcbc1dd43818796) (w 0x1a4c348865f0a6e 0x8fc2d685b10d4a 0x48418342438486 0x25ac3a689d51272)) (q (w 0x190c1ac88f30792 0x224c273818f059a 0xa2419783351156 0x240432e83cb1182) (w 0xe0449283cb0486 0x22aa090c2271242 0x244c090864f14a6 0x48611389210886))))) (q (q (q (q (w 0x89e20886cd0ec9 0x16b425886a90c1d 0x13ac48042438b56 0xb1416382430703) (w 0xf2c11f823b0242 0x90c37989208487 0x8fc11d8121058e 0x18f432a41218796)) (q (w 0x25ac27388f28477 0x72438787228487 0x289c09383c6858b 0x1d0449c89fb0e9a) (w 0x24921ddc1eb0606 0x24821e0c9010a1a 0x1845a543cb89d2 0x110e394879e8823))) (q (q (w 0x812226c5d90da9 0x92258c5871302 0x960df8b111332 0x16bc11f85ad0961) (w 0xd8c1a98024847f 0x9632185b50e36 0x8fc4898a3d1216 0xccc19b889310f2)) (q (w 0x267c49e423f9156 0xf4c080852486a7 0x1d4449c87190606 0xa6c0c783c70e9a) (w 0x2474196823e878f 0x195c35989250d72 0x2da443c423f8cba 0x1a94480865d066a)))) (q (q (q (w 0x1df21e9c6570abe 0x70c06d89390ef2 0x2754332874d038e 0x25ac20683c312be) (w 0x22ac16684e711e6 0xd643ea8879065e 0x19042da83d31126 0x254449288d90b46)) (q (w 0x16b418789130cba 0x63c351891d0b5e 0x230432b86a51202 0x90c1e343d3847e) (w 0x22ac43c859703d6 0x8fc4608329066a 0x16b418789130cba 0x247435289010b5e))) (q (q (w 0x257a1e3c6570d46 0xcbc45582cd0486 0x224c51e864306b2 0x242c4f381b7078e) (w 0x1a94480818f07a6 0x2544492823f1182 0x83211fc6570cba 0x1f343e789970f12)) (q (w 0xba2106c5590f8e 0x1df2121c1bf0c8a 0x28d445543c781b6 0x184c255838087a7) (w 0x248409085ab0b5a 0x1b1a1c0c91d047e 0x224a0f4c72303d2 0xa6c58983bb07a6)))))))) (q (q (q (q (q (q (q (w 0x3cc1c588c11226 0x242c34c86ad00a6 0x269429784bb09ba 0x16c427488f312ae) (w 0x249443c85a10b5a 0x8fc49083810a1a 0x8fc49084eb1202 0xf2e11f83ca8777)) (q (w 0x29a21e9c327125d 0xf2c47989010716 0xc54431874a8963 0x29a4531885b0632) (w 0x48425d8af30a5e 0xf2c47989010776 0xc1c16586388243 0x16c425d89b301e6))) (q (q (w 0x8fc490864b0b5e 0x2b2448943158a5e 0x24842d785ad0b2a 0x1d1418a43bb847e) (w 0x12c41dd86550f82 0x23cc09088ab0c96 0x24041e0863b0796 0x13ac1c0823f1242)) (q (w 0x2ca2090c23f1242 0x10a42bb423f831e 0x9cc13a857c862b 0xe0629b883a84eb) (w 0xeee3fc8b230fdd 0x52e0a584770bb5 0xf061db86a90d2d 0xe6a1e5c06d0431)))) (q (q (q (w 0x199433a439b8e8e 0x6fc1ab82e688ef 0x157e255842c8963 0x16222d1c35108ed) (w 0x8456a45ab8406 0xa4c14687228043 0x16be2df85768b5b 0x16c61c783950e45)) (q (w 0x81a359c6270ce5 0xec130405b80b6 0x6cc0d8831a8077 0x1a8434f88b884c3) (w 0x1ade03282168d3f 0xd860dc836105cd 0x1a52082c1050189 0x40c06246b98752))) (q (q (w 0x48449940c58256 0x91609082448207 0x27121d0c1210741 0x4841b7470f8242) (w 0x1d1e09089c286df 0x28ea1b4c12106d1 0x484521474b8242 0x1f56090894e8f3f)) (q (w 0x287a404c121131d 0x4841b848278242 0x20ee0908a8286e3 0x210a42cc1211429) (w 0x48400748438242 0x218609088d2801f 0x2642431c1211441 0x48400a486f8242))))) (q (q (q (q (w 0x660908018802b 0x276243cc12115ed 0x4844ca48938242 0x230609089429157) (w 0xdea002c1210009 0x48446b437b8242 0x11ae090846a91a7 0xa1246bc12113b9)) (q (w 0x4844b942858242 0xfa609083e891b3 0x2192479c12116dd 0xb4c3d741218242) (w 0x21962ad87468f5f 0x1e723d7c6650f5d 0xa6c3014901801e 0x244e1c887269217))) (q (q (w 0x247600780190ee9 0x248635686ab1205 0x2402492c3730205 0x40a480c019002a) (w 0x24be1ed83e10562 0x24ce0e885c30ae1 0x250e00780190ecd 0x236608188d907bd)) (q (w 0x9124a7c5590ac9 0xd6433e43b98772 0x25ae31382e892af 0x19da4b8c35f0fe9) (w 0x62c3eb496b92d6 0x6cc0d782fa92e7 0x159e2ac85669303 0x25fa2b5c5b50ad5)))) (q (q (q (w 0x25fe1da880906de 0x24bc1b5837911b1 0xad4122436b8d5a 0x17541d543798552) (w 0x6400a801a91b3 0x544a1401b801e 0x247600a891c925f 0x29621cfc39f0489)) (q (w 0xe7a4a1c2bf1666 0x43c3c0439f874a 0x178c2c343a58212 0x263e29a87c48bc7) (w 0xf122f4c5e90c29 0x27a450943c5853e 0x15c423385d09323 0x26661f98436932b))) (q (q (w 0x9124cfc7550f59 0xbe417f82d9039a 0x269635388bc85f3 0x270e2ec81ef0af9) (w 0x2c224e2c5b71445 0x11cc2ff49d9875e 0x90441d44738c06 0x17041fd85768483)) (q (w 0x14a429987c49077 0x91409085e293bb 0x10dc23d84248bc7 0x100c2bb49e78866) (w 0x1b1c2d849e983ae 0x283e25286188b63 0x2d943e2866b105d 0x14dc0cc855508c2)))))) (q (q (q (q (q (w 0x19444534a13875e 0x66c1b54a158c9a 0x244e1c6891286d7 0xaa50fc07b0465) (w 0x1e343c2871d132e 0xb342ac81bf0aca 0x38e07181028f0b 0x19a434984871309)) (q (w 0x288602e8588930b 0x288e3fa85a11015 0x28d6481859b11f5 0x100e20181d716c1) (w 0x21060a380831081 0x2c6210cc7190431 0x164c4a74a3b8bc2 0xece1d983b8929f))) (q (q (w 0x2fc05b827b058d 0x9ee3118b62817f 0x1132163c9351215 0x6044d543b98bae) (w 0x1fce2c987f2889b 0x18aa417c6ad105d 0x18fc5a9462b8ca2 0x6ae31d81aa926b)) (q (w 0x412513c599144d 0x12dc062410585aa 0x15ae320856a818b 0x255a470c64311c1) (w 0x193c4e149578c86 0xbe64db82f89387 0x25fa128c64304a1 0x16944e2497f864e)))) (q (q (q (w 0x27163568a12936f 0x1e121dcc5a70771 0x6fc01545a78b26 0x8362cb820c8057) (w 0x169a082c4b70209 0x18c419145a78c8a 0x14ae295898e8f0b 0x29b24b2c46912c9)) (q (w 0x84a4c7c5450bd6 0x110c2ee4a138b2e 0x4ee09d81668887 0x23f210cc1b70431) (w 0x3c1f845dd92de 0x15a24b7c0150032 0x143c40645699316 0x290e2868904947b))) (q (q (w 0xd5c534c5191001 0x139c4a88a4294db 0x195c33f856e94eb 0x290a540c55b07fe) (w 0x26c0b54a8389ce 0x29d62748a74950f 0x9121cec2350739 0x139c451427984f2)) (q (w 0x2a9627389049533 0x1e72554c4ad086d 0x5e41a94abb81ca 0x6045344abf8726) (w 0xbb632282ec94d3 0x1b52564c3010625 0x13a44064acd88a2 0x5400c83ea959f))))) (q (q (q (q (w 0x10162038405089e 0x2da501c1011405 0x1f7201bc03d006e 0x5201ec29b053e) (w 0x2c923eec45f08fe 0x237e2df83ff11be 0x6d422784bd0c71 0x841764ad58366)) (q (w 0x253c3c6871d0db2 0x19142c981bf0b4e 0xb9a010c1eb059a 0x121c30a45a7965a) (w 0x209c45585e8929f 0x14a458e436d86da 0x141c28a86de9157 0x2b6e1d68b1e95af))) (q (q (w 0x2b6a49ac0df1269 0x31c0784adb8bde 0xe261c4893c95d7 0x2cc249ec44f07dd) (w 0xe257ac29d00da 0xfe436f4af78136 0xabe157824495ff 0x2002581c09b02d1)) (q (w 0xa544894b098302 0xeaa58cc3c90786 0x17fa205c5d70816 0xa441e44a6594ca) (w 0x18cc2ba435b86b6 0x234624e88d09647 0x26ea218c3ff0861 0x10b2594c1af036a)))) (q (q (q (w 0x3a596c43700b2 0xf2a598c49b094a 0xc9c53943cb853a 0x1ad44624a7383fa) (w 0xb1c5884b498d5e 0x1ec436142c78b26 0x248c504891a8d87 0x16a42d2869b0d46)) (q (w 0x213c34586568b4b 0x169432b47b180a6 0x21dc0c78afd1122 0x247c3648a53117e) (w 0x2302491c8a909d6 0x297c209875f0802 0x216c25d89b301fe 0x215c49188ff0a5e))) (q (q (w 0x29e207fc8a911e2 0x264c2a445e18bc2 0x14842a448578e52 0x7960f281e88a43) (w 0x21a0f4c5b311c1 0x16742ff48a988b6 0x18410249238b6a 0x1802030c5870b0a)) (q (w 0x6d431c4205933e 0x5e43ec41b38366 0x5dc3f046018316 0x1ae23ecc6011036) (w 0x13a4423499f8a52 0x2d2e24186149413 0x297c42d879307dd 0x14b424c841301aa))))))) (q (q (q (q (q (q (w 0xfac46b855e90b7 0x5400c800f15f2 0x23dc2cf88ec94bf 0x18743594b5390e2) (w 0x19e430d867c8d67 0x17ac20f85848c37 0x45408683ea8cf3 0x24d61b289348cfb)) (q (w 0x246a419c9131065 0x18dc04a49eb93d6 0xfb41f784da96bb 0x1e24310865496cb) (w 0x2c9a310c63d0f76 0x1c1c33a87870c3e 0x188631087cd0c7a 0x1eee3328663136d))) (q (q (w 0x2dae0cd874b07b5 0x285a5b7c0c70231 0x7a42bb4b738316 0xb9c17581b70c4e) (w 0xb341c441e986b2 0xcc41b482f88713 0x2dd6292887085f3 0x6c60d881b50b11)) (q (w 0x2dde29f85391201 0x2b525bcc52f1689 0x158430d4ad58cd6 0x2dee1b2871a8ac3) (w 0x1106223844115a9 0x15d450285250ecd 0x113c28b846901e2 0x133c0d984f71526)))) (q (q (q (w 0x5c27387730976 0x6d40d78013001a 0x15d627588e48367 0x4c00680170366) (w 0x2a4c220844e8367 0x139c3b983f90976 0x4c00680170366 0x15f4028857a8367)) (q (w 0x110628780f080a3 0x212a296c52d1689 0x4a256ac1b3167a 0x13a44724b7d81e6) (w 0x5c0068ad516ff 0x3542274ad58026 0x212c5c1c50b0a02 0x2b543b984bb0366))) (q (q (w 0x6ce00680170026 0x2b5614f818b0791 0x2d925c1c4bb1705 0x5e440e4b858366) (w 0x1b7a298cb850a62 0x11142258531031e 0x2de2298c1b3087e 0x273c5bcc1b307da)) (q (w 0x6cc225843f088a 0x2e1e2a18116939f 0x196c26d84df0622 0x18e44e787c50d36) (w 0x11141f6844b07e2 0x19a40d983ef087e 0xb341ac8b369713 0x35c50589d49717))))) (q (q (q (q (w 0xf0c3a7893b099e 0x11925c6c64306b2 0x45c232c9d305ae 0x137c2a18b8d0f3a) (w 0xfbc1f683eb09b6 0x1f145c4876f0a62 0x10fc2258445139e 0x150c5b245318366)) (q (w 0x6cc4e7c393103a 0xb5c25c4b898a62 0x1dd423285748973 0x1b7c1f783ed1712) (w 0x112c21f844516f2 0x1d1c19e44658366 0x1f1452987671626 0xfac1f885f309d6))) (q (q (w 0x10fc2228b790dbe 0x11943ce81b30896 0x273c3ba44658ce2 0x119629881b308ca) (w 0x2c1431c8311022d 0x136c26f87c50a86 0x11943b7866909d6 0x112c1f88b790dbe)) (q (w 0xfbc21f844507da 0x2e1c26f43118366 0xfb4544832d16ca 0x11141888a9d07de) (w 0x15d40d9843f0896 0x1114225852f0dbe 0xfb426d81b3087e 0x1b7a232c1b307de)))) (q (q (q (w 0x1194576853189ce 0x6cc225843f088a 0x10cc03d84b2939f 0x11044e74b65885a) (w 0xb941f783eb099e 0x153c5b244418366 0xfac2f9896d085a 0x6cc21f844507da)) (q (w 0x2bb45bf84410f3a 0x10fc222844b08ca 0x13a4576496d8366 0x112c222843f08ca) (w 0x16243bb49cf8366 0x2d961f881e303d6 0x133c54e82f31511 0x1d8c1dc84531216))) (q (q (w 0x1e543d385630376 0x1cfc3a0878711d2 0x11141f5844b07c6 0x16d40d983ef087e) (w 0x1d72179c3010c82 0x2d942328aed0ca2 0x1114225896d0ece 0xbcc0d983ed087e)) (q (w 0x198c332863905b2 0xfbc31386610c4a 0x1d1c3b484410f3a 0x1d9c2f983eb0ce2) (w 0x1f1418082830eee 0x1114225896d139e 0xfc40d983ed087e 0x1ebc26a830885e7)))))) (q (q (q (q (q (w 0x18ac365872705a6 0x159420781bb0382 0x265c3c485d90afe 0x1f1c3e6820d0e8a) (w 0xbcc2ac8afb0fa6 0x1d7c5b282830eee 0x25b43b383ed07c6 0x1d1c3b486410b6a)) (q (w 0x17cc1f883eb0ce2 0x119457686510602 0x6cc225843f088a 0x161438a86588383) (w 0x5240b48118841b 0x8dc1408385029a 0x1a2418e831b145e 0x1194364865b0d0e))) (q (q (w 0xfac3a38097041a 0xb5c31c896d0be6 0x10fc220879d0652 0xfc40d983ed07de) (w 0x2c440db89c113ea 0x1f343c4820d0eee 0xb5c31c866115f6 0x19040e087750652)) (q (w 0x1f143a387690b6a 0xfac1f885f3139e 0x111422583ef07da 0x11043ce81b3087e) (w 0x143429840978ce2 0x119457680970ede 0x6cc21f84450896 0x1d1c25c8282812f)))) (q (q (q (w 0x16742cb833d0eee 0x1e744b68767012e 0x112c1f885f30882 0x10fc22283ed07d6) (w 0xe1204bc1b307de 0x5261a28237075a 0x293a0a6c3050e8d 0xb5c192834d00ba)) (q (w 0x9d413683be8383 0x265c3e087550ab2 0x9d439e420d8f6e 0x3c04b426d8ab2) (w 0x23cc00c827595f2 0x24ec30d42818946 0x252c4f142f38e9e 0xd7c0c083058c36))) (q (q (w 0x24ec5058242867b 0x64450b42439316 0x262c49d896a870b 0x7ac2ac8a1a87c7) (w 0x114e4f189ee8883 0x1d2a232c3ff1519 0x119459242ab8556 0x128e14d8a1288cb)) (q (w 0xba425cc6270ff9 0x1e343c586d90f9e 0x135632185b51622 0x14c62da87d312ad) (w 0x12ec020803f099d 0x18ae28587468083 0x137c27984810809 0x136a32cc4bb15c6))))) (q (q (q (q (w 0x138232dc585090e 0xa0a343c483090e 0x142400746899442 0x107c516473d8a2e) (w 0x1d76280800e8e97 0x33c0a8475f8a16 0xd9417340cf818e 0x12fc4dc476981be)) (q (w 0xd9c2dc861a8edf 0xd7c0c283c88eef 0x149e29388d4830b 0x1b643e784b905dd) (w 0x190c588878d0f16 0xafc11542ef8b6a 0x182c21b422b8662 0xfc06583ec8973))) (q (q (w 0x1f1e3548ac28f5f 0x283a3fec89f0609 0x111c28d45c98b92 0x1ec3ef443d887a) (w 0x278c1e48867053e 0x252e273888891e7 0x3a4b5ca751111 0x141c46bc8d70826)) (q (w 0x12ec28a84db12db 0x25ae4b588351373 0x174411b82090565 0x17cc2a3896b0966) (w 0x230444542098012 0x163c44689e90412 0x45c0298a9b111e 0xcbc41a89b309b6)))) (q (q (q (w 0x1184004800b0cba 0x12ec2008079086e 0x10cc27988d68017 0x1e421b84610016) (w 0x2402005c8350802 0x826279847d08c2 0x2402159cb2b1119 0xbcc0c248c18a02)) (q (w 0x10343138b3692d7 0x103632085b5113e 0x162a13ec27d0d25 0x254444c49c18bd6) (w 0x27be00480f0939f 0x2b124fac1130671 0xb4c0f24a0b8b1e 0x283e5b6889685a7))) (q (q (w 0x1122509c6f3112d 0xfcc27d4449853a 0x2182510c0d7142f 0x295a155c79f0556) (w 0x142c460479f894a 0x137427e863890c3 0x18e227ec0c70196 0x13dc32c88c181a2)) (q (w 0x156c25d84fd099e 0x17062e08b0089fb 0x14c20c82090859 0x28b6275888a8cb3) (w 0x118428084991201 0x295e1ff8864945f 0x222a54dc6ab1639 0x2b162758a2f945e)))))))))) (q (q (w 0x225a571c287126d 0x28ba5b2cac50cae 0x18cc3a34b7989ce 0x2e1e59283ff16ff) (w 0xaca5c4c47b1689 0x17f2159c5b30b6a 0x1d543d383c314ce 0xacc30d87d30f9e)) (q (w 0x27d435188950016 0x142432e8041113e 0x123441a810b0896 0x23545b384f716ca) (w 0x273c5c48901031e 0x28bc5bc888908c2 0x2b1444b8a0f1106 0xb8412))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,8892199939423304171680),(3,138554573168781),(5,114911046000692),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(16,3984960646211910934569),(18,37783101291044110716018729),(21,7261835529744121302002566739337220),(23,130868728892618215167950853),(24,7674638256168252850309),(27,7674732831760427630725),(28,7674566192526900969608),(29,98967322140813),(30,756683909819277361),(32,14429757573),(38,123159665180736),(39,1135029716073283614),(40,7261909810680282510471119617310798),(41,15503966423),(45,1035923583082487951),(48,8781690634856698331304),(71,127008962437295),(74,14094540948),(75,80273342496881),(78,131401304367238),(83,370271745889421828350556932640439307141124),(93,1396151622304055327),(95,4868293345967529398097962876371080),(97,32039854985043497856811012),(98,129660504112334830194294803),(103,6936696433976968110220),(105,100067639189659),(106,123709488251087),(113,1139536612759691426),(123,1787965339640979460),(127,7181353014),(129,106115691282594),(130,15827698258648691277843),(141,117659959279767),(143,132506520928461),(144,1040433780048076967),(152,127008023117960),(155,1153052361994518726),(157,67103463518288104782012566),(159,102265185853586),(164,1135012122142826652),(165,7424248316578778321412755483377702),(166,9298240002969432629444),(167,1035950524204638342),(169,1491011),(194,11806479192864883712017),(195,12986944728737794727953),(201,16712081601),(202,16711688361),(210,140753663287472),(211,13208413752811003355174),(212,11437373174605322534943),(213,13872514559911377379369),(214,9261130317297867784340),(216,15503769763),(217,163),(224,106115154485383),(228,10773132750418941878276),(229,10773348927599370608644),(234,130305886814344),(238,810742502202318980),(239,1026915284316102788),(240,1026919682631049348),(242,2150098843603716459575852614696964),(244,7708078289670069414977437203603476),(249,10846928735012546469897),(250,252559716987521837668862312452),(252,1135039612551176399),(258,11843318662559812943920),(259,1035923583082487942),(260,122609573724212),(262,7646760605861822893731833157378080),(264,2941239),(268,15532901661179784798216),(275,25994783133581884581265412),(277,8892199937773231456420),(282,1806001728584532012),(285,1693419988264484965),(287,11806479210458210877493),(288,9445818455306821451935),(289,126035128903316604990169129),(290,102266259734690),(293,136354877857879),(296,1878069767647412269),(298,130870204740245898366582796),(302,1153054011731607725),(303,623979815286658158755778363540),(304,104465954168995),(310,7261894955399589720474234959290400),(312,6789194547778630516869),(314,8855419053362740609158),(316,860289795288826018),(317,15385120549605124513812),(318,5192915901097140794543243806376080),(319,1945623766689022012),(320,1080987620258488526),(321,8523413684433464918150),(322,77379443638467942919012514),(323,140753462083795),(338,309519165776233378626132254773),(341,633883637574137173534135525521),(343,8892168410377017901201),(354,262460819671553603842240454660),(355,2353039321117269878901727427895332),(359,117659019255848),(361,2150098842696874520912291057254404),(369,837769598330101906),(371,1387141674136010772),(374,11363649242107862130708),(375,309519165776233357734404456468),(376,3514653),(377,176480005750844),(380,7121258459653295325332),(385,1396149973036613654),(386,37783101313542317979017248),(389,9187442420738211446838),(391,136905171460322),(392,7932757550916841644097),(393,1121501872546807976),(394,1062975419496824969),(414,4612194984563271082013),(415,9150553435095270719608),(419,37783433390982034291671069),(421,4464580473187998277652),(422,106115154485398),(425,26296534932603932728795168),(429,11806208965891655467037),(432,11363433064927097757716),(436,869298644079460514),(437,8301904129063793213597),(438,5192923329041194462796328870584482),(439,851279847053607069),(440,1139514621721690274),(444,1085469776657326242),(445,9335137974922920763554),(447,299617156655956188533887336477),(448,139103321907359),(449,1135012671898681500),(450,11806353092076122742801),(451,1135011022027219100),(452,35062058781549237465686036),(461,14462535618802949144606),(462,32038858770779428822024222),(463,869299743725289634),(464,869299742987010207),(466,8264965591174996852832),(469,108203214782563847118823494),(473,105014904504479),(476,279808000370424893023302664236),(477,53803323994527478711566364),(480,8892402623949275848863),(482,309519165702284252952962269201),(483,3456759802610970293228846919682433648594952196),(485,10920981455571303825425),(489,855784546662424726),(494,1085494517548196002),(497,15385147571202888736804),(499,136905372786914),(500,1040457422433861800),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(507,178125984538628),(510,114362967720069),(513,127008962322565),(514,125908712800453),(517,886400735609443500039659511887),(518,245029226664586888014762433511059028705302),(520,118211594215559),(530,1035945575865442438),(536,125908041646216),(541,15053020595190753755202),(542,138553499181212),(543,923326993851793540),(544,2353026940507951205470604225749028),(545,33551602663459632861003820),(546,932334193106534532),(548,10920981455571303841809),(549,986377388634980484),(550,279804976653788186213557182484),(551,119860593524899),(553,792359307813590646659219791904),(554,9887819639268466335748),(558,15495751454661412421644),(562,1031423281989845124),(565,76473450290564718738555040),(568,108203214755541699263078479),(569,13577312604388730724400),(571,14020088509751603200059),(580,963857187447693335),(593,89464680079549715785760804),(600,93091014645392451370721300),(604,1157557611291771016),(618,37783101291044111051563044),(620,130857387548838),(632,15827855906080488570906),(636,71637304344289428509073540),(637,14430011540),(638,69823915677937120580886660),(639,132506654990502),(655,255035295425001063863829135382),(656,12986944721041146249247),(658,1026920227353051177),(659,123709756727446),(661,9150598493085333971064),(662,123709488226502),(664,15938549891767659405365),(669,16980582625),(672,1391678813230760040),(677,299616552193046385068060434461),(686,15436906723),(687,132506252263620),(688,14020088501502648746021),(691,107598678058758090038738980),(692,126034501659974902867107860),(693,107599010140684363212816420),(698,1116972980930379873),(704,1441220604597764125),(721,14020088509751603241019),(722,77682670870709529645228064),(723,1607818055877165076),(725,1040455772025577607),(726,14610330271413866733609),(727,1139543212245418148),(728,2150098845719631791801134055735300),(736,1085494519158907076),(740,1153054009516753069),(741,15369633990),(742,9445858997602965242062),(743,1135039063399366860),(744,1135039063399170220),(745,1135037413527748780),(749,1648379043718479918),(750,8486529217774857560160),(752,1085494519158923462),(753,72846304045459243500118178),(756,77380144848943670346776751),(760,1080995317645164718),(768,86871082803233),(776,1153054011597578416),(781,208915598770236),(784,37783396461468940560269372),(789,9298240002969432760516),(812,1040449724577382452),(813,8523413693781193121990),(819,127006881996966),(823,1017933926403367090),(828,127008761372879),(830,7932987261437885997188),(833,15504023716),(835,131406069620886),(836,8523413684433464918167),(847,141304223498304),(857,208915598770227),(859,10921089541962830520358),(860,1153058958460068023),(864,19948751844240868136501252),(865,2109620683221846651329439890481184),(866,1022563257273840241868556894227),(867,1787965337157812228),(868,16711688375),(869,1823994134176776196),(870,1842008532686258180),(871,99516138307731),(872,15385147571202888736788),(873,1121527164602957921),(874,262470492037476332793191841836),(875,1751958533056086060),(876,3547445),(877,8855446074960102162568),(878,1769972931565568044),(879,1008926177124515936),(880,3252489),(881,3318025),(884,3318029),(885,3350797),(886,3481873),(887,3547409),(888,14352044320389790793794),(889,2040049),(892,3449113),(894,3514649),(895,3547417),(896,3318043),(897,3416349),(899,940942028867007175288410374204),(900,3547421),(901,3514655),(903,9298240002969432588421),(904,3252519),(905,15369273492),(906,1157556511042060466),(908,3449129),(909,4612194980714644938793),(910,3547433),(911,14942340130748496445506),(912,117659958976631),(913,1783483730447679532),(914,136353804632183),(915,1819512527466643500),(916,1842030525603495980),(917,63145550647122476797166260155119534116),(921,137454121574547),(922,114861087508177387602190381),(925,69823804902881143901438114),(926,13825712261),(930,3547447),(931,9298240002969432588484),(933,1040455223410835663),(938,3547457),(939,3318105),(941,4612208498110932295712),(942,123708884222085),(943,15101182085),(944,2535593389366977268538327271989277),(945,13208364209366676987945),(947,756685010740740136),(948,1387177408263913501),(949,14610298737421724516418),(950,1711436585663037531),(951,13154820243),(952,1080944183911415920),(953,963850593599782998),(954,819735405523927094),(955,1711436585461194781),(956,11437445232199360462895),(958,421967749342159459622661963987299036446724),(959,3514721),(960,1008886589873487968),(961,14429888645),(962,1130507972356915350),(963,3416421),(964,3449189),(965,3481957),(967,1035953266741813289),(969,13960265861),(970,3481959),(971,1932061833804546056),(974,810728206269186100),(975,1153054011127603376),(978,1116968032187777040),(979,3481969),(980,299617157098853693286259228704),(981,127008492937426),(983,7342610376390283010182),(984,136904701567159),(985,1134992872366907445),(986,132506520920200),(989,37783470270965980770877486),(990,703178656626871830444914221076),(993,13208332683068297371689),(994,1117012568181407864),(995,1085494518890496176),(996,130856783405215),(997,19647332212727234408218646),(1002,77380144826433366442393759),(1004,105563720646689),(1005,9150242661430939549736),(1006,1076480171736342663),(1012,968383333439651989),(1013,1080943079768596521),(1016,118210788761747),(1017,13134545706772720951337),(1022,445705566861896854064769343520),(1028,105015642783906),(1032,1823994134915096582),(1038,711649014467035166),(1043,1139516821281816738),(1047,137454054547615),(1049,67128407373934418065678652638176313366),(1051,122060220211335),(1053,132506520756388),(1054,13758505093),(1055,2150128559605231334346751075393563),(1056,386578382675321619935310031556661039235089),(1057,6789226075725002719382),(1058,14905446628855839596585),(1060,342311508388257798),(1062,13288669317),(1063,1121527164602867895),(1064,1085498366040055973),(1065,2535600817613557656686692804059165),(1066,8377402724799867251619418779992086),(1067,479136350120297425260912114396912823926816),(1068,633883637795502616463772221585),(1069,1013428127551381666),(1070,112713231007880),(1071,115462479855749),(1072,123708884025396),(1073,77378373745326614956474513),(1074,9298240004069145542852),(1079,869296994543485073),(1084,1085489568940392610),(1091,1040455773166313607),(1097,6789217068525882196125),(1102,132506520838351),(1103,810733703222796349),(1108,9887945740058032709636),(1109,9445858998152788189403),(1114,138553766912117),(1120,1126024165750661267),(1125,14698602694),(1127,287221736372624968617094840352),(1128,127007485730952),(1129,1085494516742758562),(1130,122060489285782),(1131,981902929958592674),(1132,108207678930658481849278534),(1133,11474167580812160262173),(1134,114362498031749),(1135,139104396026004),(1136,14020088513050138124341),(1138,1116972980930379896),(1140,15385147566807795408932),(1145,792336031859442852940766150688),(1152,981897982156111924),(1157,111225344855152482161532969),(1161,14905446628856175190060),(1166,981897982156128310),(1168,141300197097568),(1169,111225787599531549271654441),(1170,869299744128016546),(1174,11806208974138932191261),(1175,981897982156013608),(1176,6936804533563372576901),(1177,1085493419445690537),(1178,11363757365882650009629),(1179,118211594543302),(1180,3383607),(1181,3416445),(1182,65894242622850078675615876),(1183,14094073989),(1184,14094344325),(1185,5192893615155299808382027172421801),(1186,11363716799950764785693),(1187,9150310206077084893214),(1188,2352908082848419961259257281806348),(1189,117659824562228),(1190,141303955292224),(1191,77380144848951916751347888),(1192,2072825),(1193,139103254282336),(1194,3449141),(1195,1711436585125814325),(1196,1153058957990305951),(1197,2548021),(1198,1153058959735447742),(1199,287221736446443471758726299680),(1200,1896033036785582088),(1201,127008023134358),(1202,140754468577468),(1203,122060220391559),(1204,14429708423),(1205,37782916652444047322095633),(1206,1139528916916560034),(1207,124809201172684),(1208,6198808639032118452264),(1209,702640711069343772),(1210,11363739315200122454036),(1211,11732412986796280234014),(1212,103366442524819),(1213,896315842521899142),(1214,968383332164452484),(1215,57732960210173972947640468),(1216,101167217795220),(1217,855785096552300691),(1218,140754468593854),(1219,1153054011731583152),(1220,13758939272),(1221,3416373),(1222,118211594076295),(1223,1040445326664917137),(1224,7708197100478817968404084491591748),(1225,123314603042287727034376258),(1226,76171182104325591294902436),(1227,3383655),(1228,13959757893),(1229,11437445230550092947487),(1230,8892199939422498898056),(1231,9445858989355889598647),(1232,3121461),(1233,563017027187785757),(1234,1157562008867749952),(1235,1391681012522451004),(1236,37783433390961692521037844),(1237,279804976653788186213557207060),(1238,124259512500402),(1239,11843332145867213127700),(1240,6491007449612255085943938483560480),(1241,14899929238),(1242,160950341023760704156727484438),(1243,309519165997544756919495245870),(1244,139103120842914),(1245,15369781412),(1246,15168397490),(1247,140754468847838),(1248,127007486165158),(1249,108203030288100962167349295),(1250,1117016415599321208),(1251,11363716799950899028004),(1252,15385147574505182167100),(1253,107598936367221066481573924),(1254,137454927200319),(1255,136901278269492),(1256,114362363814021),(1257,140754199961781),(1258,287221736446443471758726266900),(1259,77380144857956366622785709),(1260,1126036810940031135),(1261,138000387637410),(1262,1117016417612955768),(1263,37783433354935644281241632),(1264,114852565098911132782436397),(1265,11806425149670160670752),(1266,846777897297813668),(1267,1035945575193837702),(1268,129757741392005),(1269,1657456611449176112),(1270,1157562008733712484),(1271,810733704834072711),(1272,2924841),(1273,828761849185280148),(1275,105563586043937),(1276,15839568098),(1277,3481897),(1278,1126030763424727199),(1279,130856582103199),(1280,963849490866184201),(1281,100066162040855),(1282,16711590057),(1283,125909249327237),(1284,14362632313),(1285,107598678099293235598630980),(1286,1927609364018274324),(1287,106114952658996),(1288,8191075032088595030158),(1289,132503231725620),(1290,126456051982423),(1291,14429618245),(1292,7084252354570109820981),(1293,2353026940507877404979661744947236),(1294,11806479192865219412000),(1295,828759099802157201),(1296,14428971029),(1297,8855193845888011018268),(1298,136904298733752),(1299,89464975227449398050234376),(1300,117658348609669),(1301,11363649245956354154516),(1302,123157382897716),(1303,114911045484596),(1304,118210789040275),(1305,14430027926),(1306,8855464099249048592480),(1307,9445872508401847353550),(1308,1126023616330735799),(1309,132506655146191),(1310,136354542321692),(1311,11438134369258574372886),(1312,130857387729111),(1313,139104864895072),(1314,108203399286036679835312198),(1315,77380513590157164810723488),(1316,127008760733831),(1317,8523251547150365376687),(1318,1117018059497611305),(1319,869295895434641574),(1320,846777897163235461),(1321,16711606441),(1322,9445872513900143747260),(1323,1135039062996721868),(1324,1153054011731746992),(1325,819750800968704151),(1326,815243901531111464),(1327,68010121102126211715580016),(1328,127007552766087),(1329,123709488251030),(1330,911199434968975911435071455280),(1332,1139533857470029857),(1333,9150589481488167305336),(1334,9335061360394484817973),(1335,125909249106053),(1336,114362498031751),(1337,1040435979809628329),(1338,2072663),(1339,124258908258427),(1340,130857387729094),(1341,8855301925678172479529),(1342,9445818455308029493410),(1343,15385147574504980783164),(1344,139104932913381),(1345,139104864895063),(1346,1126026915805282482),(1347,67103020796430335752716433),(1348,16711688376),(1349,886400735277397602011667947561),(1350,8449559153044570308740),(1351,936862535100989575),(1352,1117025213168541816),(1353,14430126287),(1354,139104865599608),(1355,139104865673336),(1356,123157516836918),(1357,1126032413497737409),(1358,981897982156210240),(1359,869298094457921684),(1360,139104396099806),(1361,139103120662718),(1362,136354475212887),(1363,11437512784544503603231),(1364,123708212650120),(1365,107599010140684363347304516),(1366,1711436585662636061),(1367,13959757957),(1368,136353871536248),(1369,136353871233052),(1370,111225344855152483302244369),(1371,14429905055),(1372,8892330548760434614434),(1373,6641535013599545688116),(1374,1711436585662554157),(1375,3210026235790281318431),(1376,1004420927289032734),(1377,1153054011261845680),(1378,114911045689396),(1379,1153054011261960382),(1380,1121501872412491831),(1381,1004420926617862174),(1382,507587455961990950708201242668),(1383,136349911539740),(1384,108312969494662),(1385,11806479192865621934111),(1386,1441214007528095761),(1387,139103254986848),(1388,10920940921525859852293),(1389,1153045213558087855),(1390,10367538570177045381128),(1391,74961592138865116760277112),(1392,11437512780695877238815),(1393,9445804944510825390278),(1394,9298167939327006572692),(1395,16711688373),(1396,141302748078246),(1397,810733704968315012),(1398,981902380337037398),(1399,614081130122138649675026276472),(1400,122060220809351),(1401,118211594346631),(1402,15348200033261596213265),(1403,62871780292670594393186440),(1404,1080983771162443888),(1405,1711436586065731685),(1406,16711606453),(1407,1008926177124458592),(1408,129757876101316),(1409,67103020796430335752749201),(1410,16980582584),(1411,127008023118020),(1412,1008892084880941089),(1413,1035925232349929606),(1414,569509848836932696514374058118),(1415,1153054011597529264),(1416,107598678099293235598630948),(1417,4612194980714980483113),(1418,1153054010657718447),(1419,15101255830),(1420,1000352269977598010409483690016),(1421,15503999183),(1422,1153058959735447774),(1423,1153052361591742654),(1424,1153054010859184318),(1425,1062975420302393508),(1426,15369650324),(1427,1873563973359403112),(1428,1876131),(1429,15839568036),(1430,13960249479),(1431,118211594543254),(1432,132505782591621),(1433,1076486769141743812),(1434,127008023134415),(1435,292173496603584993957834391574),(1436,127008023093384),(1437,108207678930658481849253958),(1438,2040033),(1439,125909249466501),(1440,16712081633),(1441,1153045213624918161),(1442,14899929286),(1443,14899929223),(1444,1157564208629350464),(1445,77380144848943670346965168),(1446,11363757332347545362452),(1447,93091568047714663261249556),(1448,15369691284),(1449,9150611998933997396054),(1450,1441187618913443871),(1451,15503909014),(1452,77380144857966262831538351),(1453,1761487),(1454,13758783636),(1455,15369142419),(1456,127008962543780),(1457,15385107008019447037972),(1458,140751515582516),(1460,125356473065513),(1461,633893309312767021187264168093),(1462,2040001),(1463,963857191810539654),(1464,131955221045360),(1465,1441187618913329169),(1466,8412679167448890220630),(1467,1004420928095289396),(1468,114911045410868),(1469,4612194980714175078429),(1470,1261090910939283464),(1471,9298240002968425955524),(1472,139104932520117),(1473,15101255843),(1474,999917324575228036),(1475,1135039062862299284),(1476,122060220801231),(1477,309520675531379683284700364822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c06b87bd0785 0x273c28484fb0fee 0x1d54384877f0a92 0x220c0c787d30fa2) (w 0x2232159c897141e 0x186c2d985b50aee 0x13ec44f8aeb007e 0x1a8c44a82b30a12)) (q (w 0x2354213800b102e 0x2e2448084f509b6 0x28bc5b28b791112 0x225c50789cf1106) (w 0x12341048461158a 0x61e24b81868017 0x2612104c10b0f39 0x28b2071c6a101c6))) (q (q (w 0x19c44e788970a1a 0x125e2568b428567 0x225a27ac401085d 0x14fc55045fd89d6) (w 0x108c26f47bd8bca 0xb7c086831e89bf 0x1cc20b84309203 0x263625d898c8863)) (q (w 0x2ddc1fc800b085d 0x106c4c6805515e2 0x3ac55d498d8976 0x26cc06383ec93eb) (w 0x822517cb45168e 0x28b444b41118222 0x27be00889ee8413 0x45a2e6c66b0b99)))) (q (q (q (w 0x2b1a516c3af0752 0x265c46c4a678d56 0x13ac430888a91b3 0x158a550c4bb1526) (w 0x1d543c488f31332 0x16d430d87d30f9a 0x2264320858f0ab2 0xcc21b45638566)) (q (w 0x22345a883ff15d6 0x1bcc44a889f0ac6 0xace0c782b31132 0xacc28b850911ad) (w 0x220c00588611116 0x20d45508897141e 0x12ec54984db09ba 0x1c1a2b1c053111e))) (q (q (w 0x2d5a383c7871276 0x2d82430c4010cfa 0x88411285890852 0x19b41bc48998ab6) (w 0x9e21bcc6170d22 0x1ffa13cc34504b2 0x23ce444834581be 0x16c23b6c6410ed9)) (q (w 0x1b1a2d8c0f501f2 0x1b5a07ac0f501f2 0x16aa07cc395071e 0x13144d64999883a) (w 0x19be262866e9543 0xb5c25f89db0c71 0x8e411e80170ab6 0x99407382fc847b))))) (q (q (q (q (w 0x80412281d90ae2 0x8f400b82d70ab6 0xc8c34786388403 0x161c16b80c7019a) (w 0xbf2066c55b0402 0x8060ec857104ca 0x334100808f0489 0xb5c2ad8017047a)) (q (w 0x15cc50383ea811f 0x80c1f681db019b 0x23c2ad85870b0a 0x25c3b8423d9652) (w 0x33606681db012f 0x76410084cb0ae5 0xc8c34788090c72 0x334101858900be))) (q (q (w 0x2ca404782d70ab6 0x181c216405f847a 0x2cfc1ff83ed0ade 0x2ca411e805f1332) (w 0x16aa02fc08f0ab6 0x19b439d408f8846 0x80627388b883b3 0x210a101c1790fdd)) (q (w 0x29ea11ec2d713e6 0x10142b744cb8fd6 0x133c28489ee8ae7 0x13e45b045ab897a) (w 0x13e62ad84050ae6 0x24ba347c6a513a5 0x61239dc5010a16 0xfac21947718532)))) (q (q (q (w 0x129421b484387da 0x298c42549d387f2 0x5c25d84eb145a 0x28260818a090026) (w 0x13a44258b830ee5 0x4c006801709d6 0x189459d8698801b 0x142c3e240138cc2)) (q (w 0x4e40b44a2d8a02 0x5a62868ad68273 0x22a2531c6ad15b5 0x6bc3d7425384a6) (w 0x1ebe07689f4835f 0x102a454c66b133d 0x107c32d440b8c9a 0x267e29f8ae28cb7))) (q (q (w 0x7624fac47d1711 0xb3401541d98c5a 0xdb635a836c8057 0xf8a227c44f14bd) (w 0x260411e43e38c86 0x90e3208242847b 0x25aa220c5930881 0x5cc420496b86be)) (q (w 0x210625587c682e7 0x22aa2e0c3fb0b81 0x29f2455c6a90cd6 0x3440449819012) (w 0x297e46987c6801b 0x18b44ed82770b0d 0x122e24f848a84ef 0xc6a124c2490ac9)))))) (q (q (q (q (q (w 0x25122c3c325073e 0x17824a2c64306ca 0xfbc00a87470842 0x133c3b78469097a) (w 0x14bc57844218ab6 0x276e15e8a1e8bc3 0x1ce250fc2210869 0x38401547978f2e)) (q (w 0x27ec39f898b05da 0xc24015c7410f2a 0x125e352849685db 0x9c253dc40709f5) (w 0x75c119427180f2 0x9f452382c894fb 0xea41ef83db04b2 0x19ac29e869484b3))) (q (q (w 0xb263558ac284fb 0xc7a1edc1b70d05 0x8642bb4a4785ae 0x278c44687510246) (w 0xa6c2cb84690b6a 0x223c44a87fd113e 0x2d5c37983f90f5e 0x26cc5bb8095131a)) (q (w 0x3cc0c784bb0bfa 0x16f417983c88433 0x284a2fec29106ba 0x174a3fec89509d6) (w 0x612133c26708da 0x10745384185853e 0x17640f3857c88db 0xabe15d82ae8bb3)))) (q (q (q (w 0x194c50782b31105 0x10644478b3d1116 0x1e421b42b38016 0x235428482b29427) (w 0x2d145bb883511ae 0x118c2bb42b396ee 0xfec4c4842d044a 0x894234857694e3)) (q (w 0xacc1fd800b086e 0x193c20642b38cba 0x263432c87af111e 0x273c25d83f9012a) (w 0xe4c59e888b02fa 0x3ec3298a0f1106 0x1966159888d081b 0x44418884c309b9))) (q (q (w 0xff603c83fc9577 0x220c20d85431575 0x138255dc653141e 0x4460888abb0a86) (w 0x196632c881707fa 0x2234088840d102d 0xd7458c41118566 0x15ec2eb83b90e3e)) (q (w 0x24ec4cb876d0b46 0x1eb43d187a10eaa 0x193c2ac858f156a 0x2ce4219888f0812) (w 0x64414f811100f2 0x1964253845f0fbe 0x222c442889108a2 0x194c5078883167a))))) (q (q (q (q (w 0xacc44685b50c82 0x2c5574111939e 0x2ddc26d419180f2 0x103222fc633081b) (w 0x117c44383110986 0x194c50788830832 0x235406889ac881b 0x106c46b83110982)) (q (w 0x10342ae8b77168a 0x20d415981110322 0x4463298a0f1106 0x44608886f31129) (w 0x4460888a531101 0x6463298a0f1592 0x12ec4c6885f0f39 0x6444408b771462))) (q (q (w 0x1d4403289608323 0x1fdc0058581086e 0x26341fc829b0f5e 0x86404a80d70ffa) (w 0x2ddc2a1881702fa 0x220c4e78b3d1116 0x4444338653141e 0x2e2b1819109ae)) (q (w 0x4463198a6f1519 0x2cf4445800b1295 0x5f635688a88017 0x158a0c8c00b0411) (w 0x225c27488890a5e 0x81a005c1910016 0x1e453e41918656 0xdac15582588413)))) (q (q (q (w 0xe4436b42198d5a 0xaae15f82c884b3 0x2bb2159c4470b99 0x179457642c988f6) (w 0x1a5c13c86148623 0x2bb429985e5093e 0x16fc52a85030a22 0x207a1b5c669108e)) (q (w 0x10361c583af1336 0x1862ef855b00c1 0xa241618a01144d 0xda61b4800a888f) (w 0x297a22fc4750af5 0x1404188449f8956 0x250a188c50b0d2e 0xddc00544a78956))) (q (q (w 0x14a42998aec86ef 0x2cf4273890689af 0x144633586948a07 0x23b21e0c5df0781) (w 0xe8409c456389ce 0x29aa09cc86f056e 0x218421942b78a7e 0x6b60d6800a8743)) (q (w 0x23d2169c2d505a5 0x2b9c00542d589ce 0x196629c82b28b9b 0x1c7e07580e5012d) (w 0xbb23cec0eb127d 0x150c4ec42ed83d6 0x5de0bb81288f43 0x2282185c4e70615))))))) (q (q (q (q (q (q (w 0x193c17647ad969a 0x35457c42ed859a 0x35625d85010a16 0x1ebe27588f51206) (w 0x42c4d947df89d2 0x42c3ce80968217 0x249a3fbc4bb12ce 0x23523efcb6d0fbe)) (q (w 0x13a449347fd8a72 0x20d620b842c902f 0x2dc2430c0d716a1 0x2a433c4bb1526) (w 0x43404b4325864a 0x35447a486f822a 0x174a40bc81701ab 0x2c3c10483fd04e2))) (q (q (w 0x1af4286832b057e 0x104c29642098956 0x23ba1fec75f04e3 0x1722296c6490c8e) (w 0x10542af42b98572 0xf441eb8b0c8abf 0x15540cc8a290c2e 0x12ac35e814f0906)) (q (w 0x1d742af82090012 0x142c25587930802 0x2c82104c7df07fa 0x13a42808aed0752) (w 0x10b21ebc7df0d7a 0x454086867d07da 0x641f5842c87fb 0xff429388d7002a)))) (q (q (q (w 0xf5c5c184ab10b6 0x2a104c2090fbe 0x142c10443d79572 0x188c30f89a28413) (w 0xff627488ea87d7 0xff2293c4eb11d5 0x115c424467d89d6 0x156c0e889ba88af)) (q (w 0x156c4ca8b608ebb 0x15b40ea85d08ebf 0x25443af822513f2 0x1a8c3ae865d0ab6) (w 0x2a64450456d8cae 0x1d7435d83388ebb 0x1aee2b6865d0cae 0x2cfc17a84211601))) (q (q (w 0x19742ad868307fe 0x1aee35d88390843 0x108e211868909bd 0x2474202876f09f1) (w 0x196c41c877509fa 0x156c2b684bb0846 0x10140208a06880b 0x10164a886bb0ab6)) (q (w 0x62102c2050791 0x18144fc44238cde 0x137e2ad86d30cae 0x2c0227cc55b1331) (w 0x156c387840708d2 0x1ccc27c809709fb 0x195c2ad86d30d0a 0x137e2028a8109be))))) (q (q (q (q (w 0x2b4416f84c31509 0x4ea047c55b011e 0x1040ee413b8a7a 0x17c5808b6104c6) (w 0x130c203886e8987 0x13e62ad830e880f 0x156c2b88685011d 0x1ff436f408f8cae)) (q (w 0x1a1c0478467167a 0x137c261840709f2 0x189c5b1408f880a 0x2382203c9df0e9e) (w 0x13f40ee44678c4e 0x2d8402f8b0104c6 0x29d435888ea8987 0x13e41ff84c289f3))) (q (q (w 0x2cf448344c38cae 0x13f6294851089f3 0x101426f808f0985 0x1014529855b07ce) (w 0x232c59c891c811f 0x106425d8a930442 0xf9e32b865d15d2 0x228c1f384e71141)) (q (w 0xce21f3cb3d14a6 0xf9c43486a716d2 0x228a202c657011e 0x267a202c405167a) (w 0x1972261c5eb083e 0x119c1754405880a 0x8660cd821888cf 0x2be226fc3b51495)))) (q (q (q (w 0x213c42f84f3090e 0x121e25d841900a6 0x12ec243886f12c5 0x2cf4202890305aa) (w 0x144627388f8890f 0x23ca2b6c3e7059d 0x2c4c27388f90a32 0x158e2b183290016)) (q (w 0x23e41ab85190ffd 0x23b458989ab0ae3 0x23c0c7856309ce 0x1014194800b090e) (w 0x10143d8830b0ada 0x1494005430b8cba 0x22dc58988f88ac7 0x1e1c49d872a8adb))) (q (q (w 0x542302c5b50c82 0x37c226465b827e 0x2884361444d86ae 0xa6c005859d1356) (w 0xcb453488b88cdf 0x29d433788ea8d0b 0x29b40058b13120e 0x22e458989070d0a)) (q (w 0x1974194832d0016 0x121c18588fb10e6 0x23c1f38405167a 0x1e0420089d0811f) (w 0x294c451430b88da 0x2bf4005432d90e6 0x144c282800e87cf 0x23e379808e880b)))))) (q (q (q (q (q (w 0x29a243c29b1245 0x16ec37480470096 0x255c0e3883303ea 0x9443768309128a) (w 0x24e44c5893b07c6 0xe443a6874f0ea6 0x54c0c583530792 0x40432882cd0602)) (q (w 0x9942e9404786b2 0x1e1c49d89908097 0x2d32053c5b50c82 0x1f7421a41f586b2) (w 0x255a128c4330b16 0xe4c59b43539342 0x14164f8856a87c7 0x54c18382d30605))) (q (q (w 0x17ac58f43038602 0x218c49288588ad7 0xbf40db8a1a8b77 0x162c31a855703c6) (w 0x155e20a8b1b0bd6 0x18122e9c415131d 0x24ec2da87070ac2 0x18d6367800a8ac3)) (q (w 0x2382328ca4914c1 0x21d2337c6411396 0x40424446858b6a 0x1a1e28884f88913) (w 0x1a144918b6911f5 0x1d4c49d87a70c36 0xf601e83c90e9e 0x13216ac2d51205)))) (q (q (q (w 0x1f6434382d5007a 0x27417e816b069e 0xd42ea868d0d16 0x11840d18437061e) (w 0x1cf40078515107a 0xa0c08e80cd082a 0x2814047830107de 0x18dc32e83330cae)) (q (w 0x12fc25d84bd0c66 0xf60d984c70992 0x13620e8a490865 0x1dca04ec00f1279) (w 0x1a8c01e41a389ce 0x195c31984c7009a 0x1360d18780807b 0x139c5ba41a38ede))) (q (q (w 0x16d419e44c9940a 0x200437989030d0b 0x22e443988fb0d13 0x141c28484c909f2) (w 0xfe41ff804d0032 0x105420c841d0346 0x250432e8333140a 0x1a2427c41a3807a)) (q (w 0x10f2264c5070a12 0x132400c865312a6 0x281443983ff11f6 0xfe432e83331172) (w 0xd3c18246898ede 0x16d42ce85570d1b 0x39c37989030536 0x21cc32e83331172))))) (q (q (q (q (w 0x23ec27c8641140a 0x1f922abc76f07fe 0x5e40c588210ba6 0x6434485190aae) (w 0x21cc1ff88fb0992 0x197419988b9140a 0x622abc76f07f2 0x21c402984f31526)) (q (w 0xffc1fc8a050a4a 0x25c443f45d38ede 0x155c27385d28d13 0x10445744557807a) (w 0x25c210852510e2 0x195c50286f30d36 0xf427381b11282 0x2c59e85570346))) (q (q (w 0xc2c24e86de8a4b 0x20043f285090a2e 0x1f2a185c1810316 0x18b40f18101139a) (w 0x1fac2c2858b11d6 0x127424d847f00a6 0x23c230801508fa 0x270400a45d390e6)) (q (w 0x10b421a83f900ae 0x23ea02bc8b90ba6 0x15c28384c90842 0x22e443987810616) (w 0x68c0d885570a4a 0xccc502803d1282 0xf659e800b0cba 0x15e02a805d04a1)))) (q (q (q (w 0x21aa02ec29b0b01 0xd7c3ff41a38d12 0x96c0494251916e 0x9d2049c0bd016e) (w 0x2a05ec019002a 0x5404e40ed81da 0x96e27980bc813b 0x9d628385150179)) (q (w 0x232c05e430b8986 0x226421a860908fe 0x10641f48a4114e2 0x195c32e808f0602) (w 0x25441ff874687d3 0x75458044218ab6 0xce444c842107f6 0xb9404783010d4e))) (q (q (w 0x75632b865d007a 0x226432b84b91601 0x23c18081930672 0xfee32e803d05ca) (w 0x1086213860914f1 0x178c170c2e10845 0x1084328804d002e 0xce4201893307f6)) (q (w 0x7540c985c11476 0x156c32e865707d2 0x23c01e82e50602 0x208444f8abe802f) (w 0x23c27c88eb1172 0x64e4a8803d05ca 0x207c3ff889f1369 0x64c27388f9116e)))))))) (q (q (q (q (q (q (q (w 0x2bc05681650912 0x344284838304d2 0x232c21a86db01a6 0x87c09086a70e2a) (w 0x1a2c0f1821b0442 0xc042c285890506 0x23c01e82cd05ca 0x4432b865d12a2)) (q (w 0x186a056c6f3098a 0x4864a280af9342 0x1ffc0b2c89f0b6a 0x23e447a88b711da) (w 0x59440041d585ca 0x13e448188b911f6 0xb9428481d509ce 0x2544047803d059a))) (q (q (w 0x173c05684190d4e 0x195c00b89510de6 0x64a056c01905c2 0x8b427380b302ce) (w 0x18242c184b303aa 0x2544047803d059a 0x1e74279803f061e 0x133c06982e30692)) (q (w 0x10044de8437097a 0x4740268079001e 0x195c00b8419083a 0xc045b68339015a) (w 0x197401e82e5011e 0x8844268842809b 0x1340d8858903fe 0xc040568b6d0672)))) (q (q (q (w 0x197401e82e5011e 0x13cc4b7404d9636 0x18cc20c84db166a 0x16d41a98944815b) (w 0x23ec48188b91002 0xf416681d509ce 0x1424059c951011e 0x2b44b786a70de6)) (q (w 0x34e00b804d0cae 0x1f8c0c783590789 0xf427388ed116e 0x1f9414f8046823b) (w 0x23ac47f88fb1172 0x11f434c838b023a 0x162c110843511a2 0x2db419c820b0bd6))) (q (q (w 0xc042bc84450182 0x18b4047803d05ca 0x5c056865d036a 0x18cc3ce80d3082a) (w 0x7fc4e04047809a 0xc040238b6d0672 0x197401e82e5011e 0x287a023c0d3082a)) (q (w 0xb5420a84ff0936 0x23c1808b6d0672 0x2b432e803d05ca 0x10f208ec0d3009a) (w 0x2544069811d008e 0x254402680ad0d0e 0xfe42308b06808f 0x254427c8511009b))))) (q (q (q (q (w 0x1bcc05940ad808e 0x11c00b804d0a2e 0x23a00bc0ad032a 0x5c01e82e51592) (w 0x26ca00bcb3d16da 0x1f4c337403d809e 0xba439b86d90f16 0x2bd2023c3590c86)) (q (w 0x26845a6408f8ad2 0xe22056c6430cea 0xcd400540b38716 0x4762ac82a481a7) (w 0x282a0b2c18112e5 0x7ac251416787e6 0x6561c682588327 0x2a0d8c3750015))) (q (q (w 0x12841b641b58666 0x270c1088ae083ab 0x2aaa108c64f03de 0xd94057421b8b1e) (w 0x2a4c49740af928a 0x87e25d85150a0e 0x14fc49b8483137d 0x2db4275887c8443)) (q (w 0x98c34185f084b3 0xa0e2e885cf046e 0x133a152c545150d 0x9c439d42e18c5e) (w 0x21f4174c4e910e2 0x96612c887316da 0x24d2187c4eb10e5 0x1d9a199caa712b6)))) (q (q (q (w 0x12ec04a885f0fe2 0xcd402a885c866b 0x2a4c4978a3307f2 0x297219ac8cb0976) (w 0x2c25d852f15e2 0x192c2748b8b10e2 0x3ec0bc8b3d10fa 0xd2612c886b0726)) (q (w 0x2d3419a87e90015 0x20c45aa874f1316 0xd4e12c886b01ae 0x19c40d1835901d9) (w 0xd4c16741a390d6 0x9640d1834910e6 0x1ff4597892e84b3 0x179c5ac86928693))) (q (q (w 0x9062a1824086a7 0x1d2433189771345 0xa3c11a883f0daa 0x1d6c11f83c90682) (w 0x8d62478643031e 0x15221b6c6430da1 0x74517851d046a 0xa3c39386e9010e)) (q (w 0x8fc56a83c90682 0x51c0a2836d0e9e 0x1d6c3fa82f10efe 0x21b43218517141a) (w 0x35c228883110ee 0x63c25d80950346 0xcd211acb6d10d6 0x8d40058a5d0836)))))) (q (q (q (q (q (w 0x1bcc43d84bb012a 0xc4a11ac2cf10fe 0x26cc5a3811314ba 0x215a189cb6d0a86) (w 0x51414a839502b2 0x21ec11f8ad30792 0x1bcc3a7877b05e2 0x146c277836d141a)) (q (w 0x1d9c00580eb0fea 0x21b4063811514ba 0x63c06b854710ee 0x21a45b681a310d6) (w 0x8d4189881504b2 0x8d425d834910fe 0x23043b341a3859e 0x24bc20d866b0ffa))) (q (q (w 0x2a4c20083350aba 0x8d400b84bb16a2 0x2a0d1c1a309f6 0x189c4ea423585b6) (w 0x190c1ab83470312 0xb6e1db827c84b3 0x2a189c37d0015 0xb9417141cd839a)) (q (w 0xbde17b800a85c7 0x2a17dc2fb0015 0xdcc00543298652 0xbf617e800a866b) (w 0x2a17fc2ff0015 0xb9407843499262 0x3a6074800a81e3 0x2a073c0e70015)))) (q (q (q (w 0xbd400540ef81de 0xcc6198800a85eb 0x2a0e9c1d30015 0xb5c0054327864e) (w 0xb6616c800a85af 0xce20edc1db0015 0xb940ee433985ca 0x78617281e083bb)) (q (w 0x2a1b9c9e50015 0xd34005436f86de 0xdd6528800a869b 0x2a1bec9f30015) (w 0xdc4005425f84be 0xe0e172838686e3 0x2a1c3ca9f0015 0x224c00543c59282))) (q (q (w 0x16002800a87d3 0x2a321bdc37b0015 0x1e0c00543fb85ca 0x10864bd800a8807) (w 0x2a1e9c3d30015 0x2cfc005442392fe 0x11fe539800a884f 0x2a251cb810015)) (q (w 0xb9457542f985f2 0x8ae115800a8973 0x2a261c76f0015 0xb9401d44c592f2) (w 0x7060e0800a8077 0x2a02fc05f0015 0x8f400544c98d1e 0x336066800a847b))))) (q (q (q (q (w 0x27ba277c2e50b55 0x161c00544ff85ca 0x1496523800a8a23 0x1192088c2e50221) (w 0x16ec00542e585ca 0x11960db82fc8017 0x2f2030c06111dd 0x23b22a2c5090a2e)) (q (w 0x16542cd88ef14ae 0x1ec46845578be6 0x160e1af83048ad3 0x2cf42c3c50d1255) (w 0x1c446e88e48b13 0x16ee5bf8b248b57 0x142c2c48671170d 0x24c01b84368b83))) (q (q (w 0x174e4f1887c806f 0x121448b8167085d 0x243c49380370ad2 0xdc0c287ec806f) (w 0x1f343aa87890ba6 0x142c516861b0fa6 0x249c48785b50c82 0x2314406818106be)) (q (w 0x59e3a78184806f 0x2314406835f0ac2 0x105428087c48ad3 0x15a42c78435122e) (w 0x28b22b4c50b0fda 0x1f3c30d45e391a2 0x16d43208a0b0f16 0xa1c267460986be)))) (q (q (q (w 0xfcc21785530906 0x178c48b8a2d0c12 0x277449380370ad2 0x20342e0890f0a16) (w 0x1d3a01bc589118a 0x1e942e98a4d0ac2 0x28e48780a300f6 0x28c3f682f30309)) (q (w 0x6041af890f0b6a 0x28b2051c8c5101a 0x170405180370932 0x2b5201bc589124e) (w 0x143c01b40a38e9e 0x1ce41788172806f 0x37c1c48b4d0732 0x1194220417386ca))) (q (q (w 0x15ac34a89170c62 0x6dc28283ca8883 0x110408183d104d2 0xda443e8a4d053a) (w 0x238c48f817305f2 0x1ab448785b50c82 0x6743f68a6308de 0xd3c1b2838682e7)) (q (w 0x282c3c587cf0cf6 0x1ae42b58661122e 0x2440b988af0752 0x20342da83f30802) (w 0x23dc24c8555033a 0x243c3208a2d04e2 0x1ab428589dd0a1e 0x1a44241842c8123))))))) (q (q (q (q (q (q (w 0x173c0d9809105c2 0x28b424c89270ce2 0x277435689c51056 0x17042c480370a16) (w 0x19b416c8638806f 0x278c1b6874e8123 0xde59e803682e7 0xbf2134c4990501)) (q (w 0x23a140c1b7069e 0x108c23f408f837e 0xa7c2038ad485b3 0x2c92170c3590316) (w 0x16421080cd0c66 0x166261842d086e 0x133c003c0071645 0x23940ed80ef0086))) (q (q (w 0x70c26a40438986 0x139c47b40cd86c6 0xd8e4d38b4c85f3 0x15ec23a81270a91) (w 0x18943dd848f0bae 0x193c47186770c36 0x150c3fb43878c86 0x5ec0c1882b101a)) (q (w 0xc240f783870252 0x265c37e877f0fa6 0x1cc439c86d91272 0x17cc32782cd169a) (w 0x4a40328436870f 0x1bf42a1882b01f6 0x23dc16689450e72 0x15451944078306)))) (q (q (q (w 0x239420d842f0847 0x24ac20380e70806 0x35c47b851508c2 0x101e47b82b7099a) (w 0x12ec2038095056d 0x1f12220c80d11ee 0x104c232c4f308c2 0x24ec233446f8866)) (q (w 0x482233c6431316 0x284a090c3570c4e 0x17cc05e44758802 0xdb43dc444f889e) (w 0x37c1b284998caa 0x154e3ef88c28a0b 0x14042858271089d 0x113e3548b4284e3))) (q (q (w 0xb12124c24f0491 0x23a40538aad005a 0x1a42127c5b51276 0x136a162c66b0a72) (w 0x9c44504315862a 0x142c2808a9c8ac3 0xb341ab8b368ad3 0x15c61ac85708af7)) (q (w 0x1f8c2578b3310a1 0x1d3c4f18b7311ea 0x6dc0ee82e71316 0x1bcc47a45c190e2) (w 0x15dc33f88f902e6 0x17022e7c57107fe 0x5c06b85cf007e 0xffc2b8865710e2))))) (q (q (q (q (w 0x2401a89e68b83 0x5c2e082e50e26 0x105c2e545c187fe 0x11a400a8b870936) (w 0x195c2b787730cfe 0x1c4c31984bd03b6 0x76e1ff84c3164a 0x23e412882f31361)) (q (w 0x15dc32b85b30cfe 0x1ffc0c0865d05ea 0xffc1de81db01da 0x1ffc28788ea83b7) (w 0x173c179c181031e 0x294c3d645cb8cae 0x172c3e988710db2 0x2db445b857112ae))) (q (q (w 0x195c2d9867f11f2 0xb222b8c3ff0aee 0x10dc21984ef08c2 0x197400b822513ce) (w 0xb2417985c08593 0xffc5b688b70593 0x1c4a179c0d70ae2 0x2db445b82f30592)) (q (w 0x76c43842c987fe 0x2db445b82c901a6 0xab41ec41db8cba 0x2cc421b42c98d56) (w 0x15c65b688f685e7 0x16645a9806111e9 0x18643886530b42 0x8ac1ec81cd1411)))) (q (q (q (w 0xafc355833106d2 0x25d422b85668457 0x15642c8863d0aca 0x2a40bf808888af) (w 0x10e423884790156 0x1b9c3b282a100a2 0x1b2c36386cd0e5e 0x1cc3f187730182)) (q (w 0x8b4032807900f6 0x115c0db81c3038e 0x78c0f781f10456 0x1e1c4cb81a70756) (w 0x1ee43db86d90dde 0x16442ac86550f82 0x1c8446488470c7a 0x22dc15f820b1142))) (q (q (w 0x177c47785e70baa 0x129c475405191ea 0x14447684eb07fe 0x23d445b86ab0bbe) (w 0x13ac52c88ea80a3 0x22dc35582bf00a2 0x1aac30b405191ea 0x13ac25588ea8113)) (q (w 0x23e41b588ea8153 0x8ec31d84eb11da 0x111c4fd87bf0caa 0xab4469806111de) (w 0x228439086ab108e 0xdac47c40ab90e2 0x195411d863b11da 0x23b43cf84d68183)))))) (q (q (q (q (q (w 0x265c20687630622 0x3043e087b70e8a 0x17542f388ef00c2 0x2a44758089093e) (w 0x1c84355884709d6 0x14405588711142 0x149a028c8f5116e 0x15c402888b70412)) (q (w 0x189c33a4051916e 0x1fe41b288b080c3 0x2ae0c481728113 0x2aa060c4610a35) (w 0x176400140ab86ca 0xbac0dc81bd0c52 0xd941b6400385ce 0x7ac08387ca8313))) (q (q (w 0x82624e8a8e820f 0x146c4b785bf0ae5 0x76e0ed88f68457 0x76c27386f31209) (w 0x12e4270867d0956 0x12f42798b250066 0x1184255849b0456 0xa861ff8433085a)) (q (w 0x227428a85070455 0xfc15f81dc855b 0xae641d879f0572 0x207a188c50d07f9) (w 0xf0c1c585b102da 0x129a0b6c8c911e2 0x5b445b836b8d7a 0x4a40a3808100fe)))) (q (q (q (w 0x2d7c06480c702fe 0x11d403d83ed0fc6 0x1ee432a859910e2 0x23bc37e82f10e9e) (w 0x1214506836d0a5a 0x2bb41b2855f0902 0x2ca41a287ff11f2 0x1404255863f07fe)) (q (w 0x1f2064c7b500ca 0x4440ce8b250066 0xffc0a7836b0aaa 0x5b635e87b50956) (w 0x2c62aa80b10c2d 0x13ac18884e90191 0x326150867d0a16 0x1e401981111649))) (q (q (w 0x1a2c309411187fe 0x88c0ee43118f3e 0x20ec234831104ae 0x12e44d984f30a36) (w 0xab45a8842b0222 0x95e06482710542 0xc465a880c71365 0x15dc303860b0589)) (q (w 0xc44225803f06d7 0x95c21b80c109e6 0x3245a88271055a 0x10da064c3ff1652) (w 0xcc01f82f306d6 0x137201fcb5107fe 0x12ec5a8803f0972 0x95e35582b8807f))))) (q (q (q (q (w 0x96415cc1550251 0x1c1446286fd028a 0x1da44aa82570e72 0x60c37985431056) (w 0x20ec0db8b5101ae 0x30421b80650a36 0xffc13882ad09e6 0x24ac406890506ca)) (q (w 0x9c4156803f0de6 0x16cc4ab403f8192 0x88c36c86130fa6 0x214446281dd0ed2) (w 0x44421e848302da 0xffc4f384250856 0x6dc406803f0542 0x2a920b6c0c91256))) (q (q (w 0xa840b68415145a 0x29d401f80c911ee 0x32601f80c911ee 0x2c403e860d06f1) (w 0x10f424186a90c2e 0x53c212842b0222 0x1a0c2d7857713ce 0xa841ff8b290192)) (q (w 0x1abc30740b1807e 0x120c5a0843d0b7e 0x5c4f384250856 0xffc150803f0162) (w 0x47c3da851a807f 0x237c172863300e6 0x2427f84ef164a 0x10c201fc3ff007e)))) (q (q (q (w 0x2741fd83ef0936 0x2c61ff8b29097e 0x32600a849b1069 0x1f4112865f0ae9) (w 0x26ec2b784af0c16 0xfc43c08433085a 0x2c459280e507da 0x1424064850f1652)) (q (w 0x1f61ff803f0a2e 0x142403e811105e5 0x111201fc3ff007e 0x18cc04e80c9084e) (w 0x3b428b8b250a12 0xffc01f84c31652 0x10b4255822a80fb 0x2ca41f6843f088a))) (q (q (w 0x1f41ff803f0986 0x3242528b2c80fb 0x109c31983c4813b 0xffc04e807c8163) (w 0x76a03ec03f0162 0x13a4054409d954a 0x2bc45968501013a 0x130c59480b10896)) (q (w 0x12f41ff803f09e6 0x1224450409d80fa 0xbd42bb40a99406 0x27432b865d0c16) (w 0x2ca4058844b165a 0x1f425e8b250986 0x241201fc3ff007e 0x23140c78181147a))))))))) (q (q (q (q (q (q (q (q (w 0x276287890480fb 0xaf4592803b000d 0xc40218039016e 0x5bc1ff800900ee) (w 0x1404134807d1486 0x2414516809b007e 0x5c4415817f0fda 0x2d7a003c09d101a)) (q (w 0x24c03880971422 0x28b4295809b000e 0x5fc41587ed0a16 0x9a404e880d02e2) (w 0x5bc01f89050a02 0x260728b5e800f 0x10ba018c0710411 0x2bbc09c84810b56))) (q (q (w 0x242a2849d0136 0x5bc01f83ff1652 0x20ac0c687ed00fa 0x1c0c1880d02f6) (w 0x139c5ad88f6800f 0x151428789050073 0xd640b9403b807e 0x26cc597825a80fb)) (q (w 0x12ec01f8b2b08d2 0x12ec20384dc8127 0x2404457409b91ee 0x24c10e809b044a) (w 0x203443e87db018e 0x23dc5a880330076 0xea4191409389ce 0x1c5c0db821503c6)))) (q (q (q (w 0x2ac0c48577118a 0x2a543e2892b08d2 0x165c56f8b2f09e6 0x258c04d8917115e) (w 0xffc26180c70196 0x2034032803f124e 0xcc06b84bb0076 0x24c27388f716a2)) (q (w 0x20dc22088ae8127 0xcc049809715e6 0x139c47b8b510976 0x4a2049c03b007e) (w 0x26e08081eb15ba 0x140413483ff00b1 0x241401f809d9652 0xec01980f10126))) (q (q (w 0x142c28685ba8163 0x241401f83ff0162 0x59c46240b18126 0x18b434886ad06da) (w 0x2ccc2168747029e 0xfc2808269124e 0x37c285801104e2 0x2034286892b06ca)) (q (w 0xffc05884c30076 0x462bc8093120a 0x6744ee86ad0aa9 0x1fb43d28173118a) (w 0x9a400389270022 0x37c285803f0a02 0x2034286892b06ca 0xffc05884c30076))))) (q (q (q (q (w 0x245a008c093120a 0x142c286801110ca 0xfc1ff8093120a 0xee22084da8023) (w 0x2d4420180e7012d 0x105c0214093807e 0x9a4217850d145a 0x441ff803f0a02)) (q (w 0x22ba058caa50087 0x106c57980ed0076 0x23dc5a884bb0126 0xee02189050162) (w 0x24142808269086d 0x10e008803f07fe 0xea436c801304fd 0xe1c03388af0006))) (q (q (w 0x238c4d980f30252 0xe2cb8643123e 0x186c33b85f51489 0xd840de80868027) (w 0x4c3e986d90ed2 0x20ac09789930dd6 0x150c0c3854908a2 0x190c001851d056e)) (q (w 0xbc40a381450f22 0x23dc05588c5141a 0x6243bd86f709ce 0x165c471891f01be) (w 0x232c060400390fa 0xc48b4013885e 0x23dc00984090832 0xfac0a0854709ce)))) (q (q (q (w 0x27f408b40039256 0x276c1958283079e 0x31c35f89e903ae 0x12cc27b82b30972) (w 0x11bc23080c11366 0x2d4420d8419086e 0xec008803f07fe 0x4c0218547087a)) (q (w 0xffc00184e711ee 0x44003803f124e 0x50402185470076 0x203401c85448007) (w 0x10c01f8003000f 0xc1b280068007 0xec4958043007e 0x2a5420984328007))) (q (q (w 0xbe4001801107fe 0x1aa459040078086 0x4e174830e8023 0x21ca01cc63f169d) (w 0x21f410f81a304e2 0x2cf443e40438026 0x10c16740138026 0x2992009c01310e6)) (q (w 0x16e414a83b30cc2 0x2872021c24713c2 0x230c4818929031e 0x2ae0d58012810f) (w 0x1d3a058c63b10a5 0x8cc00940b784f6 0x187431389c8818f 0x3261e18b370e9e)))))) (q (q (q (q (q (w 0x16d4065c007121d 0x4461b2861a81e3 0x4a08bc22f0025 0x18b454d411f933a) (w 0x1b7c09cc53f0cf2 0x234c30882ab08c6 0x177c35582c51096 0x138c52d858c82cf)) (q (w 0xa1c1d683a90c5a 0x14fc20f8a671536 0x1b7a0b6c6ab0bbe 0x59c162816d07ba) (w 0x59e42586ab0bbe 0x23ac00b84e91209 0x14544b6416782ce 0xc6c0fb836e82db))) (q (q (w 0x61e19382d704c2 0xc4c04680cf0cb5 0x26402d408d8472 0x14dc1db816b07a6) (w 0xc040b287ef0776 0x6040bc816f05ae 0x145c36f405b8a1e 0x4ec0b5c2a5019f)) (q (w 0x20043f28821076e 0x63c0c5816f00b6 0x2d202dc18102f2 0x2c2c103809900ee) (w 0x2661d2808b021e 0xca405ac3fd1209 0xedc16b80990636 0x61c1a440998226)))) (q (q (q (w 0xe941db8099064e 0x26640087e51042 0x5e40c0805b0a1e 0x43e0b7818b031e) (w 0x140400d813d1605 0x2b3a00dc2390a16 0x1fbc08987ff0992 0x60402d8099021e)) (q (w 0x5bc0c5818f02f2 0x9ac00d824480b7 0x11cc2ea84430f92 0x1e9c02185a3090e) (w 0xa6c3dc87bf1276 0x192451180ab0b6a 0x203c3ff880b0c76 0x594403880d1006))) (q (q (w 0x17c2bc816f0302 0xe0429b83c10366 0xedc23f8013002e 0x44c084850f00b6) (w 0x20ac274881e8037 0x6c02d801702f2 0x17e0c082028087 0x1aa41ba854f017d)) (q (w 0xb5c26f828506de 0x1a6204cc08b05b2 0x101409f85eb0cda 0x2f2045c08b02a2) (w 0x19ac0ec86a9083e 0xdbc2f686990d2e 0x202404c83170116 0x18040748513011a))))) (q (q (q (q (w 0x17c0bc8813103a 0x10c297810d022a 0x16c0b783bd0036 0x63c0bc88208037) (w 0x2d202fc1130087 0x6c02f8017031e 0x63c584401b80b6 0x203427487fe80bf)) (q (w 0x2c5c0c0805b002e 0x143c02dc01b00be 0x63c0b587e48117 0x10c1db813b0316) (w 0x6c0b7805b0116 0x10e0c787e48037 0x203202dc1791055 0x294c009408b8302))) (q (q (w 0x14e429f80bc811b 0x2ae27387808133 0x269205ac4ab04d1 0x11f423240bf802e) (w 0x10e0c5804281d3 0xb22084c58f0815 0xfc5c3410f875a 0x4f616b85108277)) (q (w 0xcca061c3e50185 0xd64233413f8c96 0x596229894c82a3 0x7a20b5c653006d) (w 0xac400941878c86 0x63615a80128317 0x4a0d1c1cf0025 0xa9c00941bd839a)))) (q (q (q (w 0x73e15f8012839b 0x4a0ecc32f0025 0xcac00941db866e 0x7a6198801283bb) (w 0x4a101c2c10025 0x1ec00942078552 0x1d603a801280f7 0x4a039c0730025)) (q (w 0xc9c00941d383a6 0x7de0fb80128413 0x4a0ffc1ff0025 0x74400941fd83fa) (w 0x75e0eb801283a3 0x4a03cc0790025 0x7ec0094215844a 0x34e069801283f7))) (q (q (w 0x4a10ec2290025 0x8b4009421f8462 0x77e10581de8027 0xce2111c20b0675) (w 0x1904127420b8416 0x6cc1f68584844b 0x8a61f880970bbe 0x1e0427586f311c9)) (q (w 0x2392115c09704e2 0x1dcc04b84e91682 0x7741ef422d8456 0x1dcc11680aa845f) (w 0x34c32e40ab8456 0x47e0ee811e8457 0x45c18d81a3073d 0x7a41ec422d83ba))))))) (q (q (q (q (q (q (w 0x63410382448463 0x8ce2478520840f 0x279a11cc9af1631 0x77452742479636) (w 0x68c10e424f83fa 0x95e28080bc8347 0x96e0fd81150641 0x129424d84f30dbd)) (q (w 0x232c36f4261885a 0x9841fc8b5b04d3 0x12ec2ee87ab0832 0x13ac01f84e911d6) (w 0x8be1d4822e84d7 0x9ee20184c30f01 0x33a13fc6470a09 0x23ac067cb5b0a12))) (q (q (w 0x90c593428389d2 0xa162cf863d06b2 0x240a150c20b0cb9 0x65428f42a58de6) (w 0x72c09181270e1a 0x7ac0c982170046 0x1382091c29b0b2e 0x212c46b86df0a7e)) (q (w 0x28c3f241278ffa 0x64e0ed8a888147 0x13e20e5c0eb145d 0x1b2445141db8a32) (w 0x23f458980211172 0x412010c5b5002e 0x71c3be87010266 0x198c1c889130e72)))) (q (q (q (w 0x7d426a873f0686 0x2afc16680ad0712 0x228c066835902a2 0x19745b681d91172) (w 0x23fc46685b50042 0x1bcc481801711fa 0xc405141058c86 0x22e41ac854506da)) (q (w 0x23ec32b83ff0d4e 0x3ac07280ab020a 0x240c0a080d701da 0xc12051c9050de6) (w 0x1cc1638b130502 0xc4219848d0086 0x16d43208417165a 0x10c34682fc81cb))) (q (q (w 0x1e403b80351626 0x12fc07280ab048e 0xd62da84cf0c6e 0x12340f586b70869) (w 0xca414d890b1146 0x10e00b88fd01a6 0xf0c36589131145 0x36c070812503b2)) (q (w 0x41401080cd06b2 0x233402284170086 0x1d542c7814111fe 0x1e1c3d1878d0e3a) (w 0x22e401a83f31416 0x1b7c2ae865d16da 0x16d400b88fd0a12 0x23ec32086f31206))))) (q (q (q (q (w 0x28c33885170276 0x33c475890503b6 0x8d453b40438506 0x2ac263811d0ce6) (w 0x282c3c587cf0086 0x22e401a83f30802 0x142436f88fd16da 0x16d432080170aba)) (q (w 0x19c428b813b11f6 0x76c37989030146 0xa0c48280cf11d6 0x1a7c1108168806b) (w 0x12ec1b28357120e 0x1de31f84988087 0x28e0ba883f0289 0x33620e81ff0b15))) (q (q (w 0x156c067c1d7140d 0x36c25c896281b7 0x165451a88fd16a2 0xe82070c5f30976) (w 0x12411340e58832 0x742be857f0bae 0x3cc43781e30252 0x18a4168831d149e)) (q (w 0x1b644cb82eb0596 0x19543e087b70dfe 0x5c407288fd0c8e 0x77455b83a91042) (w 0x18fc070834b1146 0x212c46680df0086 0x64c48284d11002 0x30421740498be6)))) (q (q (q (w 0x232c36f851507f2 0x157455040eb96b6 0x5a411a8ae50832 0x106c4be84210126) (w 0x12ec42583c501d6 0x12445c40eb96b6 0x4fc410404981d6 0x241c451838b075e)) (q (w 0x19ac28386b90d2a 0x24844e986df0a72 0x200407580491206 0x2d6c45c8193120a) (w 0x3cc23481268093 0xeac3cc86ff0252 0x10ac30c86170baa 0x1f940bf80650812))) (q (q (w 0x191c01f88fb00f6 0x41601a880101be 0x232c26d8aff04c1 0x9ea092cb5b0976) (w 0x17740928429020a 0x59c0e7803f11fa 0x241403989031242 0x10a413441058326)) (q (w 0x260a092cb5b07f2 0x228c0ee83a910de 0x37c02180e10696 0x4142f9812504f6) (w 0x12403c80730156 0xd44008193120a 0x9fc48340499172 0x49c4b1851511fa)))))) (q (q (q (q (q (w 0x41631f85a10976 0x2c944c58a2b11f5 0x21bc09480330dee 0x20840b8810501e6) (w 0x16841a588a3156e 0x10c06f80650976 0x150417341058be6 0x1e3c47d8647037e)) (q (w 0x240c0b3803f11fa 0x37c021863f020a 0x10e45c8b6d120a 0x9ec082c41b0845) (w 0x10e09280430267 0x1664323863f0a09 0x2db4482841911fa 0x212c0b689071172))) (q (q (w 0x232c4c486de827f 0x2d6c02180eb027e 0x10e01a80491002 0x190c45182cd0471) (w 0x1d5c481890703b2 0x13b437989510cba 0x60426888ff0ca6 0x2004021835701be)) (q (w 0x3844814049806a 0x124482803504d6 0x187c4d3803881c3 0x37c07085050c46) (w 0xd4400804306ae 0xe602489050c7e 0x2d6c01c8169120d 0x1cc092827a8073)))) (q (q (q (w 0xe601a803901d6 0x12607581250265 0x241447d86470509 0x240a070c6f3007e) (w 0x23f448380e102e6 0x12ec09389630a2a 0x2d4401984b881d7 0x1bdc4c584b111f6)) (q (w 0x19407580f30252 0x1241ab80df0302 0x5cc48340339002 0x19601f81691206) (w 0x12bc09880e111f9 0x5a2070c9e31206 0x2dcc3f240eb96b6 0x1d3c075890701c2))) (q (q (w 0x19447d84b11316 0x12406f83570066 0x10c0c08b5b0072 0x61a019c0351002) (w 0x278c3a7898b1276 0xffc5b688b90302 0x1bcc481802111f6 0x252201cc36501be)) (q (w 0x7c40378023003e 0x1d3c1848129030a 0x262c37189390dfa 0x7d411c87310e72) (w 0x6044518101059a 0x2db432e88b903b2 0x23fc1b286430072 0x240c00b88fd0c9a))))) (q (q (q (q (w 0x241a011c0df0de6 0x8e475802312a2 0x147c1c5898502d1 0x40445c81810536) (w 0x1a6c45181b501a6 0x23f447584a3160a 0xe63798903002e 0x123409185b91215)) (q (w 0xffc1f380591146 0x1c643d3868511f6 0xd7c4f187510ea6 0x241c47f884b0302) (w 0xd440080230072 0x23f437989030b2e 0x23ac2748905002e 0x173445c822b0066))) (q (q (w 0x23ac27489050046 0x8e01a88010066 0x78412282dd0459 0x87c08b818b039a) (w 0x634063403383fa 0xe636e839a806b 0x190c2de81c30ac9 0x12623d8b4a8087)) (q (w 0x124250894f09c5 0xda40fb813c8093 0x11841a94065866a 0x19a42e2896506e2) (w 0x3860db821c81a7 0x3ae1d481dd04b5 0x45e03981fb023d 0x17c2087c383021d)))) (q (q (q (w 0x97413b411f846e 0x4962ef81238f8e 0x95a005c19d0015 0x2f204ac421012a) (w 0x2d7205ec56b09fa 0x20bc51c811909fe 0x864190863105be 0x6cc0ee81fd049e)) (q (w 0x2aa08cc3a9017a 0x3e00c8015001e 0x2d200ac5010a6a 0x3a00cc5550a02) (w 0x142c00c85330a52 0x4c6285800e824f 0x4ce00886970a52 0x8240fd81150a49))) (q (q (w 0x4f60ee8218822b 0x87201ac1bd0069 0x229a09fc31904f2 0x2daa0a0c6470c96) (w 0x59e0cd83df039a 0x7442e18315018d 0x3c29c84c110f2 0x1aac0e781a50f3e)) (q (w 0x9f42e4800e818f 0x1aac0d283af0482 0x2e4133861882d3 0x2840d084af00f6) (w 0x73c0d28169018e 0x10c3be40a18d56 0x12bc29e81a08087 0x261c30b8a59001e)))))))) (q (q (q (q (q (q (w 0xda40a485e7162a 0xddc35581a5000a 0x12a400740b98362 0x2c7431681250cf2) (w 0x31e45586a90a5e 0x1aac1628139001d 0xb1400741258bbe 0x34e3de869d01a6)) (q (w 0x4e603980790451 0x1aac2ef89870249 0x81c4eb4125839e 0x14dc3e487d5026e) (w 0x4de35488ab0bbe 0x1c8a0a4c17b1581 0x5b618183970732 0x25720b8c61f068d))) (q (q (w 0x12ac35485df0246 0x145404c89b88247 0x141c00740998366 0x28da0bac5150f7a) (w 0x34417141858d42 0xe8c241863909c6 0x1a8455189bf0aba 0x6cc25d866901c6)) (q (w 0x38e5ad854481a3 0x9c40c3c4eb0045 0x696350830a831b 0x17845a2874b0129) (w 0x8ba04ac1b30976 0x6cc06341c38d56 0x3460688184818f 0x61643789830155)))) (q (q (q (w 0x28a0a4c18f0291 0xe543bd82f10466 0xd6412c836d141a 0x7461ac8a188147) (w 0x32a0ecc1f7104d 0xf8a065c9170b1e 0xa41e341db81f6 0x271c0fa838d052a)) (q (w 0x1b6411f83c90ef2 0x190c1ac87550e8a 0x193c0ed4029859a 0x169c3f941e1859a) (w 0x1e43ed4207837e 0x6cc0fe80331202 0x3ac1d481848067 0x6cc09e40eb83ba))) (q (q (w 0xc0429f80d0827b 0x3a403c84f481a3 0x235c59784db067e 0x9d428a80d1115e) (w 0x6940d984bb0a0e 0x8cc09786f081a3 0xfdc55b87591056 0x51410d88af08b2)) (q (w 0x1e243bf8b4d028e 0x1f343e886d90e12 0xbbc08881c70fa6 0x245c003890f0b6a) (w 0x37c0c188e3123e 0x3c4088418586ca 0x37c5a686d90fa6 0x36c01940f186ca))))) (q (q (q (q (w 0x3c445781dd01d6 0x2034068892b030a 0xce5588927120a 0x7c3be80810d81) (w 0x7c41cb812b0252 0x5140a380fb03de 0xbc44158ae1154e 0x1ce40b489390dfa)) (q (w 0x24ac1b289450e62 0x247c166864f02ea 0x37c0c181cf11c6 0xf6200fc1b3101a) (w 0xe9c068c32103b2 0x36e0d981dd0226 0x3460d981dd01a1 0xe7c2e380491529))) (q (q (w 0xef45a481cf01a2 0x752024c1b30976 0x3460d98a950d02 0xf641cf83190345) (w 0x12419f807501a2 0xef45a481dd039e 0x2d2406d81a10366 0x77423581cf077a)) (q (w 0x43c05040498366 0x77402481170386 0x73c48b801f115e 0x4940d989050066) (w 0x190c1b1401f8066 0x145c284800e8067 0x7c03acb5b0093 0xa40268916803f)))) (q (q (q (w 0x2d6c28487d3001e 0x146449585b512ae 0x238c48f8007121e 0x7c4628927031e) (w 0x1ef454a404d920a 0x39451881388143 0x3c40c288af0832 0x6cc49380991256)) (q (w 0x245c50b811c81a3 0x1d5456a87a501ca 0x2bcc4ab871f0fa6 0x24ac45783590b6a) (w 0x3444068519009a 0x12ec00f88c5124e 0x6cc4828007121e 0x3dc07a839c809b))) (q (q (w 0xa8c052807f0252 0x93439186d70e5a 0x5140a3826f0682 0x1d3c37b82f10b02) (w 0x24ac12c8189141a 0x247c1ab80df0142 0x7c462818f11c6 0x2acc02685f3120a)) (q (w 0x2dec04c892a803f 0x7c4068007121e 0x284026c075124e 0x1dac24885488143) (w 0x1fc09480f502ae 0x1862068c18300da 0x3443f684af0586 0x231435589591056)))))) (q (q (q (q (q (w 0x4d2068c8e3123e 0x94c000806b0572 0x160442286e90e02 0x198c06882590ee2) (w 0x19dc22d85b30cc2 0x5140a38aad0222 0x1dec36c82f10fa6 0x1da4506874f0dee)) (q (w 0x28449583650312 0x1c4878645037e 0x247c406818301be 0x1d4026801f120a) (w 0x37c3cb8b4c8003 0x6cc081401f86ca 0x2860d98244809b 0x2022068c1b306d1))) (q (q (w 0x6cc1eb40db8366 0x3ae0d983e881cb 0xdea002c1b30009 0x6cc51740f18366) (w 0x40e0d9898081ef 0x127a087c1b3055d 0x6cc02c41138366 0x45e0d9897c80b3)) (q (w 0x72a092c1b302cd 0x6cc05c41358366 0x4e60d9813e8173 0x192005c1b30015) (w 0x6cc06940658366 0x4de0d9813681a7 0x5da091c1b30245 0xfcc08e413f80da)))) (q (q (q (w 0x61388000823b 0x3cc07d8ac11365 0x42c53d8b8482af 0x52440d8135168e) (w 0x226a09ac17b13ee 0x1ec5544149811a 0x8cc01c407b87e6 0x4443bb8273136e)) (q (w 0x1dec3e983070612 0x1b6433186650e7e 0x1fec4a289a30312 0x2d4409a80d70a8a) (w 0x22fc1808153059a 0x5c45e864f02ae 0x2bc2a287fa8073 0x231c01c88bb0b6a))) (q (q (w 0x2cf45ad81931172 0xe6166800112a2 0x118c34c811f0ba1 0x15dc21b862d0716) (w 0x10403c80cf0af6 0x13c4d980f701e6 0x2464407864f03c2 0x1ecc1ff8b51002e)) (q (w 0x1064a88b5b0a8a 0x15dc28e81d701ed 0x255c2fd85b30a92 0x1d3c3bd87d30792) (w 0x1040fa836d0db2 0xffc06b85450f66 0x63c5ad895116a2 0x30446c89fe8083))))) (q (q (q (q (w 0xbac21b838b0e62 0x102403c84010af6 0x25c07987b3101e 0x42c4d987f7168a) (w 0xb3459e854312d2 0x5c4a889190c9e 0x163c06f882d0c8a 0x24644f6880f03c2)) (q (w 0x38c3d98657002e 0x117c484404f92a2 0x16d44db85f70a92 0x1ca44ab85f91326) (w 0x19941c887d30792 0x187c2d486250cc6 0x1b643a7877b0f22 0x7d41b6803313aa))) (q (q (w 0x1d6c1808153059a 0x2012019c643031e 0x37c27d8803023a 0x104027803301ae) (w 0x38c3d98017031e 0xe459e802312a2 0x64c0a440338002 0x254404688b08073)) (q (w 0x56424985488083 0xa3c1a0839d0146 0x1dec17883c9028a 0x9640c48a0d0e9e) (w 0x38c0a987f901be 0xd6426880ff011a 0x104321818f0eb6 0xcc01c8b3d065a)))) (w 0x338002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136353871233077),(1,138555109974136),(2,1085473625417711668),(3,16644874360),(4,15369216147),(5,9445746381770670088244),(6,105015642783865),(7,14631420108),(8,132506252337342),(9,792724804889280552),(10,123710025072799),(11,2040039),(12,140752589668512),(13,100609676443681),(15,37780961243513644143263752),(16,616561844022212776850608267305),(17,1835104),(18,37783101291044110716018729),(20,589389830986674317663465021281771559755808),(21,93997782959210404992401449),(23,130868728892618215167950853),(24,113812608000135),(25,8855405495278750834728),(26,8892159400976323084328),(27,131956496040056),(29,136354810757172),(30,1135025313664696350),(31,1974501),(33,17879086130397728914892760066733145400447713238592423639269380),(35,309517654655852330344134361124),(36,1687709),(37,1135037413527748797),(38,12953575596),(40,117655261069376),(41,15503966423),(43,1040451373978804359),(44,1080989818610548788),(45,1116979577060073505),(46,11806479219254303727645),(47,123155771826209),(48,14020088509751603200051),(50,869298644212678696),(57,9195020328),(58,1761437),(59,37783396506504934082387988),(60,9195003944),(61,123704789475368),(62,37783101119880935657177108),(67,792357796324725164831194652720),(68,9297978754047796494389),(69,1116978477548445729),(70,16711606312),(71,279807093713003197148680060945),(72,124258908332084),(73,125908510883892),(74,8855477610604465414196),(75,131951194325124),(76,16980508887),(77,2109625640724032447088760203673608),(78,131956765106228),(80,12483674284),(83,15385147569556574478404),(84,117659959279639),(85,9798992004),(86,37783433354932895636430868),(87,563009330606391325),(88,309521584181288422752305537053),(89,57730487923069800329682964),(90,15101280465),(91,11843345687452890603540),(92,8892199942172284682292),(93,1396151622304055327),(94,9445813956658553520318),(95,141303955112000),(97,3911115110478942609412),(98,129660504112334830194294803),(99,132506655138007),(100,2535593386949125638319018499899414),(101,1117019159479066729),(102,130857386958888),(104,106115557081140),(105,1139543212849553460),(106,131956495745110),(109,12819292332),(112,6789194543928124440613),(113,16107888797),(114,1085489568940482612),(115,10000425012),(116,136354408833144),(117,828760199649271860),(118,10537312308),(119,10000310324),(120,1139543209829457972),(122,1787965338030366724),(124,14352044306644888551455),(127,7181353014),(129,1153054010657661100),(130,14429528199),(131,2089303610390289922561633939619871),(132,13208377720165559361615),(133,122060220391571),(135,132503634845841),(137,132506655137985),(138,968374534258720808),(139,118210855846020),(140,633897844186700756583958618152),(141,117659959279767),(144,4612240020559544885277),(145,132506655137982),(146,77379554359468630515884072),(147,17181712544),(152,15101280462),(153,1153054011731747006),(154,8449577165238485647393),(155,1085494518890094632),(156,472950223541218124266982146088),(157,138553834700948),(158,8855450571411897425960),(159,10330361345905977884689),(160,126456051998839),(165,7424248316578778321412755483377702),(166,9298240002969432629444),(167,1035950524204638342),(168,15385147566805177770004),(169,1491011),(178,96723548317088701649068064),(181,136905305628820),(182,65803073630516355561479434714822656004),(184,37783322710517592034361373),(185,309519164374096156698660306964),(190,123709756547255),(195,1835129),(196,1878069767647240212),(197,106114751766568),(198,1761401),(200,69520355904320177488322694),(201,16711688232),(202,14352044306644888641580),(211,13208413752811003355174),(212,11437373174605322534943),(213,13872514559911377379369),(214,9261130317296189997108),(215,896314743211597958),(216,106115556941876),(218,136902151184436),(222,95118829191208),(224,106115154108468),(228,10773132750418941878276),(230,106114751782952),(231,132504104607784),(232,864776898751209525),(233,90718635196456),(237,35665710025607360463241247),(239,1026915284114505769),(240,31132238202052501259419679),(242,2150098843603716459575852614696964),(244,106115287646248),(249,10846928735012546469897),(251,100617059360808),(252,1135039612551176399),(253,100616522227752),(254,127005875298344),(255,127004801294376),(256,123158187925568),(257,132503030603816),(258,279807698323392388059114111008),(259,31133566403657354145243156),(260,101717106917416),(261,864792845494951977),(262,7646760605861822893731833157378080),(264,279805884750276584673319968799),(266,101715899654184),(269,13134644792563942072388),(273,1116998273120780329),(274,567611759503734256304188012201544482357277),(277,16710533160),(280,77378373754336014173110312),(281,12987016787981033013279),(282,12013690932),(285,1693419988264484965),(286,828762946817654836),(287,11806479210458210877493),(289,15385147562956551528489),(292,107598678058756990325628973),(293,136354877857879),(296,7896071240446439505981),(297,1207024624592855044),(298,130870204740245898366582796),(300,37782510824075525559132180),(303,623979815286658157105034461236),(310,7261894955399589720474234959290400),(312,1843415),(322,37783396506503285150490665),(323,140753462083795),(336,1121501872545767465),(338,136904230961248),(347,1117015317564457080),(361,262463237633895815541051154436),(362,131956429471856),(363,12282388532),(365,140752186695839),(368,309520072839564478126647050257),(371,1387141674136010772),(374,3800484172986658922518),(376,3514653),(378,101715899752500),(379,846777896962129972),(380,136353804124257),(381,828760198978109492),(382,846774597487591476),(383,846777896022474804),(402,106115288719412),(414,4612194984563271082013),(418,963856087936049173),(421,4464580473187998277652),(422,106115154231348),(429,11806208965891655467037),(438,1878069768117198868),(441,846777897297674292),(443,139101174472756),(446,828760199582089268),(447,299617156655956188533887336477),(450,11806353092076122742801),(452,35062058781549237465686036),(476,279808000370424893023302664236),(482,14093951028),(485,10920981455571303825425),(493,15504023589),(513,14429495348),(520,118211594215559),(541,15053020595190753755202),(548,10920981455571303841809),(550,4169419059958408093725),(551,1085491219214360721),(554,9887819639268466335748),(558,15495751454661412421644),(566,127007552839815),(571,14020088509751603200059),(581,72846562295392469364818062),(587,136904298455185),(609,13154541620),(610,103366442246196),(612,136904298651700),(613,1080969473349263401),(618,37783101291044111051563044),(620,130857387548838),(632,15827855906080488570906),(636,138555176222816),(639,85771907293237),(641,138555176222807),(662,126458199482487),(664,15938549891767659405365),(669,16980582625),(674,16107815069),(677,299616552193046385068060434461),(681,16107044928),(683,76170222760986037715804246),(686,15436906723),(688,123707272642614),(689,1026874047126208553),(692,123708884123712),(694,623986464415239727803475075113),(704,1441220604597764125),(705,37783101313542316703875101),(707,136354542354552),(708,15100510328),(722,77682670870709529645228064),(726,14610330271413866733609),(742,16711688244),(749,1648379043718479918),(756,77380144848943670346776751),(766,4612140917726900461600),(770,126035128889807458127020068),(781,208915598770236),(784,37783396461468940560269372),(789,9298240002969432760516),(794,84672462872628),(812,1153053461439013079),(819,127006881996966),(834,4612194980714980384797),(835,138555176960124),(857,208915598770227),(860,1153058958460068023),(866,1022563257273840241868556894227),(867,1787965337157812228),(868,16711688375),(870,1842008532686258180),(874,262470492037476332793191841836),(875,1751958533056086060),(876,3547445),(878,1769972931565568044),(880,3252489),(889,2040049),(892,3449113),(894,3514649),(895,3547417),(897,3416349),(899,126035128867289459990233148),(900,3547421),(901,3514655),(904,3252519),(909,4612194980714644938793),(910,3547433),(911,131951932645510),(913,1783483730447679532),(914,136353804632183),(921,137454121574547),(922,114861087508177387602190381),(930,3547447),(938,3547457),(944,2535593389366977268538327271989277),(945,13208364209366676987945),(948,1387177408263913501),(950,1711436585126109275),(952,11806479192864413949969),(955,1711436585461194781),(959,3514721),(962,1130507972356915350),(963,3416421),(964,3449189),(965,3481957),(970,3481959),(976,1126036810470269087),(978,1116968032187777040),(979,3481969),(980,299617157098853693286259228704),(983,131949516423254),(985,1134992872366907445),(993,13208332683068297371689),(994,1117012568181407864),(1019,1080985970789310621),(1032,1823994134915096582),(1035,136355549814896),(1056,132506655137968),(1058,14905446628855839596585),(1066,8377402724799867251619418779992086),(1072,15369691157),(1075,131955825025136),(1109,132506655138011),(1114,138553766912117),(1125,14698602694),(1127,287221736372624968617094840352),(1133,11474167580812160262173),(1174,11806208974138932191261),(1180,3383607),(1181,3416445),(1186,1387177408264028189),(1187,9150310206077084893214),(1190,141303955292224),(1192,2072825),(1199,287221736446443471758726299680),(1201,127008023134358),(1204,14429708423),(1205,4612172442924493283345),(1221,3416373),(1227,3383655),(1229,11437445230550092947487),(1233,563017027187785757),(1236,37783433390961692521037844),(1241,14899929238),(1243,309519165997544756919495245870),(1249,108203030288100962167349295),(1262,1117016417612955768),(1267,1035945575193837702),(1269,1657456611449176112),(1274,14430118095),(1277,3481897),(1286,1927609364018274324),(1290,126456051982423),(1298,136904298733752),(1300,117658348609669),(1302,136354543026296),(1305,14430027926),(1310,136354542321692),(1311,11438134369258574372886),(1313,139104864895072),(1318,1117018059497611305),(1338,2072663),(1343,15385147574504980783164),(1345,139104864895063),(1349,886400735277397602011667947561),(1351,936862535100989575),(1352,1117025213168541816),(1355,139104865673336),(1360,124259512238227),(1366,1711436585662636061),(1371,14429905055),(1374,1711436585662554157),(1381,1004420926617862174),(1382,507587455961990950708201242668),(1385,11806479192865621934111),(1388,10920940921525859852293),(1392,11437512780695877238815),(1394,9298167939327006572692),(1400,122060220809351),(1403,62871780292670594393186440),(1405,1711436586065731685),(1416,107598678099293235598630948),(1417,4612194980714980483113),(1426,15369650324),(1429,15839568036),(1430,13960249479),(1438,2040033),(1448,15369691284),(1453,1761487),(1462,2040001),(1463,963857191810539654),(1469,4612194980714175078429),(1470,1261090910939283464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7437280a504a5 0x3cc04b8195003e 0x26cc0858147157a 0x25a417880870fa6) (w 0x28343a786d90a86 0x6244a280af1052 0xb340f080df04b2 0x23407188ad1016)) (q (w 0x24a40c7864306b2 0x230c48a891b1206 0x2cf44a881930066 0x203a00ec001002e) (w 0x27d459640338a8a 0xffc5a885450e3e 0x3d403381288073 0x16b436a80850d8e))) (q (q (w 0xee2020c28d0526 0x16cc30185ff0926 0x165c0db81b90aee 0x79c4db80ae809f) (w 0x13c4d482130c4e 0x4b4097812b0082 0xbc41198147028a 0x1bdc38b877b0f46)) (q (w 0x74440d8189141a 0xe455b80d70ff6 0x22cc09a8b5107fe 0x1974353820b117e) (w 0x2fc2cb894d0c86 0xf2020c5530cae 0xbb40158ae101e6 0x244416681eb0c9e)))) (q (q (q (w 0xae00b88b11232 0x2dec2a187f71009 0x200a01ec909104a 0x1e843fb86611346) (w 0x229441182cd0a86 0x1fdc04440679176 0x9438d88191596 0xac00b803d00ce)) (q (w 0x145c401403d8aa6 0x3c39f898b128a 0x7ac327865915c2 0x22ec45286a7059a) (w 0x19e5ad80171212 0x222042c5451009 0x2dec04280250a8a 0xac01e80670e36))) (q (q (w 0x2642a9801716b6 0x15140e840258082 0x22ec463871b16b6 0x26402080250d92) (w 0x2db445c40258aa6 0x9401ec2710057 0x4b4097804e804b 0x262c3d3814505ce)) (q (w 0xa6c3a787530e06 0x239c407882d02ca 0x1ecc00b89191252 0x1b9403584548083) (w 0x56407c81290a92 0x5141ad877102aa 0x1dfc3a78259028e 0x202c41486fd05e2))))) (q (q (q (q (w 0x1040b98a0d06da 0xe455b80d70f66 0x169434d8b5107fe 0x1974105818f0cae) (w 0x200a020c025077a 0x2c4c0b980df0a8a 0xef4150404f86b2 0x11340194067804a)) (q (w 0x94a019c9291222 0x189c0a38047004e 0x283410389a905e2 0x6fc321818f01be) (w 0x90c3a783850b26 0x219c405402786b2 0x8fc07c86e5004e 0x20a42fe82430e9e))) (q (q (w 0xd640278915121a 0x2d6c04c8ab70066 0xc0407f818f002e 0x94020806709a2) (w 0x240c01088fa804f 0xe402f402184e2 0x240c27c835902e6 0x195c59e88610d36)) (q (w 0x13e2012c027004a 0x9401380990042 0x200ec001003a 0x24aa000c01d0de6) (w 0x7600088f71506 0x8a010c00105f1 0xb406140258a1a 0x2f41b280b2804f)))) (q (q (q (w 0x143c28580d7101a 0x29d44958643006e 0x2314356800111ee 0x245c4578021120a) (w 0x1fb42da808e8067 0x6744878a4d01ae 0x49c00180370232 0x245c53a892b124e)) (q (w 0x1ab4019800111ee 0xce4628021120a 0x24e43c580c50085 0x1cc439b8739072e) (w 0x7c4a2838900d2 0x84440687ed06ca 0x251c0cd819d01ae 0x1ab4093803702de))) (q (q (w 0x243c2ac84e7120a 0x247c47180030196 0xb342bc88c5124e 0x7432186710202) (w 0xe00088f70066 0x27740a783f90859 0x17bc0c8831c803b 0x1a5c3e286310f0a)) (q (w 0x1ab41d4850b0d72 0x13fc5b7801d02fa 0xdc05a81990336 0x2414356817d024e) (w 0xcc2bc80010042 0xe00188af118a 0x16d405681211479 0x1c01b890f01ae)))))) (q (q (q (q (q (w 0x22bc286892b06b2 0x844828003124e 0x7e0108a42803b 0xce0cb8af71459) (w 0x4c5b781af0645 0x4e0fe846d086a 0x15fc0e3840f00dd 0x92c065855909aa)) (q (w 0x1c440f98013122e 0xa2414a87230dc2 0xf24094838b072a 0x16c07e8ad30786) (w 0x1e4425680331056 0x1fb43d2874f0dee 0x2c4c2da82e102a2 0x1c01b890f01ae))) (q (q (w 0x7c495864306b2 0x23dc48f801d0602 0x24140008003124e 0x7c0fc40038042) (w 0x844828003007e 0xe0108905145a 0x49a003c18b0141 0x62c02640138d5a)) (q (w 0x7e2f584d8803b 0x18cc4f384ff1649 0x82c2bb856f042a 0x23b432e83ff16da) (w 0xb3405785b30b6a 0x254447c80171142 0x232010c0030002 0x44a888f902e6)))) (q (q (q (w 0x1b2445b40398006 0x60c1b280210072 0x23d41a2895111f2 0x8627380030002) (w 0x8400084e70ffd 0x2cf400140218046 0x2db445b40218042 0x23e201cc0030002)) (q (w 0x1464010404192a2 0x400180410a06 0x11e27380228087 0x1cc05540398072) (w 0x105c2a2404f80f2 0x24027843313ce 0x14c2004c01707fe 0x23bc45088ed0052))) (q (q (w 0xc00b800111e2 0x242738153031e 0x840018001011a 0xb5401180430072) (w 0x2db400140098002 0x35c0c7807c8053 0x15b447685170276 0x840008029116e)) (q (w 0x2427380430ce2 0x143c00082d50046 0x600186f30042 0x23e2001c1f70635) (w 0x1ab408c40098a1a 0x1e0e680068043 0x431f806105d5 0xe60c688a08053))))) (q (q (q (q (w 0x23e2021c18d11dd 0x63440f405f831a 0x19e0c688b680c3 0x23c2037c18d11d5) (w 0x6344644079831a 0x2600488ea80fb 0x22042c18d11d9 0x21e275802304e2)) (q (w 0x13ac01240898002 0x2362758000804b 0x22600084e90111 0x52047c4e90011) (w 0x1ffa00ac0190a16 0x66400a4019831a 0x63447586ad002b 0x2860338061012f))) (q (q (w 0x155a051c50f0689 0xd141b2834b0a16 0x634009819b0ffe 0x296000806f0ce2) (w 0xe2056c08d0112 0x1bc2f980ad0042 0x142010c001011a 0x1bc033802104e2)) (q (w 0x212010c001011a 0x6dc2d985b51656 0xd141b287690052 0x2240c6813d0ffe) (w 0x17cc000808d00de 0x1b6449d80ad0072 0x165432a87c10f72 0xa600086470c7e)))) (q (q (q (w 0x10c014818d00a1 0x13a400080670042 0xe2c09140218002 0x2b627480008053) (w 0x2b4051c2710145 0x2ce2878018815f 0x2be04680af0045 0xfc0fc85010261)) (q (w 0x188403d87e2816b 0x18fc2da859b05c2 0x1ee13883590002 0x2142ad83ff0c55) (w 0x84044867100f6 0x1bc13888f5015e 0x1ee0568001011a 0x10c296859500ed))) (q (q (w 0x9c405a88f500f6 0x2bc04483590ce2 0x404680ad00de 0x4400740218042) (w 0x1aa416d83b70a16 0x9c422787e280f7 0xa14042408d8956 0x2840c68725007e)) (q (w 0x1842a3865300f6 0x1ebc01080890002 0xa44af40618002 0x6fc14286230a5a) (w 0xfc1ac8179010a 0x1ebc31f818d00a2 0x8404480610002 0x60405b837e8053))))))) (q (q (q (q (q (q (w 0xd6414d87ff0b02 0x18fc050818d0a1e 0x28c00085a10a8e 0x18601080290112) (w 0x188c29683db119d 0xa6c58987a9010a 0x168431f835902f2 0x168403b40a38002)) (q (w 0x66c1a287ff06ca 0x18405180670026 0x63404480210052 0x142c05e40778002) (w 0xe41d480770a5a 0x28c03380a50d5a 0x40108089031a 0x18401485f30a8e))) (q (q (w 0x42748001030e 0x80c28b819e8003 0x21040fc800f024e 0x22ac35481370226) (w 0x13a402f400f807e 0x41154021804a 0x106c0828432804b 0xa600083ff0126)) (q (w 0x18600080210075 0x1de03080290d0d 0x14ec01480470081 0x272020c07700c2) (w 0x39c17d40618002 0xfc06a4077846a 0x182044c4e9030e 0x2260c380890be6)))) (q (q (q (w 0x1da049c8db0175 0x22401d40778002 0x1ab4005403b8002 0x9401d400b8002) (w 0x15dc2d985828113 0x2c9407682f50ffe 0x197402c814d0c66 0xec020867107fe)) (q (w 0x1060c7800111ea 0xfc0208b3d11d5 0x10601d80290112 0x22dc00085cd0075) (w 0x11a014c0410052 0x24e442a403b80c2 0xa401f803a8083 0xee00082f68053))) (q (q (w 0x6d201fc00105f5 0x419240598002 0x22600082fc80c3 0x3b204ec00105fd) (w 0x407340a38002 0x2b600080ee814b 0x722057c0010469 0x416b40b78002)) (q (w 0x2f600083768177 0x34205fc00106e5 0x41a640c18002 0x316000837c8187) (w 0x6b2067c00104bd 0x407240d18002 0x38e00083c481bf 0x3aa072c0010ac5))))) (q (q (q (q (w 0x400240e78002 0x3ae00080f0800b 0x100a076c0010c69 0x426140ef8002) (w 0x3d600084c481e3 0x132207bc0010381 0x411e40f98002 0x42e00081b0820b)) (q (w 0x242088c0010449 0x40f440918002 0x47600081d28233 0x82200dc0010035) (w 0x40de411f8002 0x4c600082308243 0xd205cc0010171 0x408a40358002))) (q (q (w 0x1960008064822b 0x252069c00101a5 0x13e449540018002 0x4d60378904812b) (w 0x66c092801d07c1 0x231200ec6ad0216 0x2b4055406780ce 0x47401f410b814a)) (q (w 0x4340824125815a 0x45409280ab014a 0x4c2052c0bb023e 0x2f605e81cf0d6a) (w 0x2ac056811d0139 0xa407240ad81ea 0x41620b80aa81eb 0x23a062c0c503bd)))) (q (q (q (w 0x252047c4d10a8e 0x31401f40958a1a 0x12c2f440c58052 0x12e01480c107aa) (w 0x23e2a3808f0129 0xb436b870d016d 0x19603280ac812b 0xa448784e90109)) (q (w 0x3060a581a6816f 0x8447b8a971255 0x844958a4309ce 0x2d408887ae821b) (w 0x6042c0820d0492 0x9c4287801904a2 0x19043388559077a 0x1e1c3e0875500f2))) (q (q (w 0x4342c8823b0f72 0x1bc05b85790282 0x2bc550411589d6 0x2be08580ab15ca) (w 0x16d407983930191 0x25a44938a331056 0xd7c0578a910836 0x4d40c78049101a)) (q (w 0x9c407784bb16b6 0x322024c8f70ce2 0xf0a079c5bd06ba 0x12208ec351071a) (w 0x2dc08685790aba 0xa408a88af0c9e 0xd7c0c787608093 0x4de2748048822b)))))) (q (q (q (q (q (w 0x32649385b50191 0x4ee05180b5006d 0x16c1c980b50191 0x4ec406835f1056) (w 0xa7c4b5405b8ce2 0x12b401940c98b6a 0x42c03980c90fda 0x16c05a8927006e)) (q (w 0x2dc023813b101a 0x15e4125810d0ce2 0x12409b88af0202 0x2ac06887328067) (w 0x2ec1da80028093 0x42c0244003823e 0x48409c80be8093 0xc7c18d805501b6))) (q (q (w 0x494073804903f6 0xe001811f0176 0xef42bc855d0066 0x143400740338052) (w 0x181404a8706801f 0x16d41af8735051e 0x1e1c0c08581023a 0x1ee43aa80871276)) (q (w 0x1ebc2cd86550f82 0x1bc2878019001e 0x634450872509d6 0x18f4019804300f2) (w 0x10e2748029010a 0x126021807511ed 0x2a44465810b15c9 0x12ec2ef80d30832)))) (q (q (q (w 0xe4c0b8811480b7 0x31c024805a80df 0xcc021891711ee 0x21e51f8afa80b7) (w 0x10c02d809911ed 0x14a04ac0431256 0x1904037882b0a86 0x14e014880d121e)) (q (w 0x14c09a852f0001 0x23dc02d8049012a 0xcc0218917115e 0x3c48b400189ce) (w 0x10c00089050066 0x16d41af8204801f 0x14343f6892b053e 0x10d42ea848d095a))) (q (q (w 0x42c20e8073019a 0x143c01b880d0116 0x24140198917121e 0x10c00789270002) (w 0x157400140018052 0x154085400f8052 0x48401d803f0272 0x7f418f831b001a)) (q (w 0x47c05d83bd001e 0x15409c400d8002 0x2ec03b803b0156 0x4840528a29023e) (w 0xc7c18d80db076e 0x3448b800f83fa 0xcc00080bb023e 0x9c5884001804a))))) (q (q (q (q (w 0x362da821b0212 0x40c684e500a1 0x1cc01a804c804f 0x73c05c80ad0262) (w 0x9c46281190d56 0x10ba013c0010aa6 0x13c08b8af101d2 0xfcc1a780f1015a)) (q (w 0x46449d80a70c36 0x3bc25d8001118a 0x243c54b892b0b6a 0x104407040338052) (w 0x2bc588800700e6 0x4642ae89170122 0x1d425d8001118a 0x24ac2da864101de))) (q (q (w 0x1e014890f152e 0x232c57280570215 0x1d425d89630832 0x1ddc1198acc806b) (w 0xadc4e1876d155a 0x1dec3c887cf1056 0xcc3c5896915e2 0x32c00380af0ab2)) (q (w 0x60c01a855d122e 0x24ac40686410b6a 0x12ec54b807501de 0xa4487891f0a8e) (w 0x9c27588af05f2 0x3ac05e400782a6 0xce2748050804f 0x2d201ac001031a)))) (q (q (q (w 0x241400088c5004e 0x9e0038035124e 0xd649d87770221 0x63400084e9116d) (w 0xfe00380228077 0xd2004c08f0011 0x21a021c5591386 0x1ee43a2893b0a9a)) (q (w 0x2a4009823b0f82 0x21401c80970b36 0x12601486ad031a 0x16dc041849508b9) (w 0x7bc1cc830c809f 0x1e643a280350d66 0xd649d85b50086 0x7c0318667013d))) (q (q (w 0x1f4200fc1ff083a 0x4bc2918afb09e2 0x122021c4b50cc6 0xec01f800909d2) (w 0x6343928027000e 0xee1aa84768013 0xfe2a88a8f1459 0x4ac0a1404987e6)) (q (w 0x10ec1b380810d9a 0x1f3c027803b0daa 0x1e343c587890e12 0x190448f80490436) (w 0x42402180450b6a 0x243c13888f70f22 0xfd400640498052 0x1b52006c6410436)))))))) (q (q (q (q (q (q (w 0x1fc017804f038a 0xd9c14b8254805f 0xbc1fa802d0daa 0x1e2c3c487cf0076) (w 0x1fc034800d0f1a 0x1e4408489c30092 0x247c0a98559006a 0x1fb40bf85b50c82)) (q (w 0x22bc08087250016 0xdc085807301ae 0x9c447b80430be6 0x744068013128e) (w 0x24142c388c50232 0x244878001000e 0x7a006c029004e 0x32c006401d80e6))) (q (q (w 0x46c085801d122e 0x17cc1388015006e 0x241400586ad004e 0x44628119000e) (w 0x12dc36240018012 0x47c05d800e800f 0xc07b80648013 0x408f80090aba)) (q (w 0x41a000c0250052 0x4ca001c0010726 0x2004c5d50716 0x36023800b81ea) (w 0x61c00682a51209 0x167c13680c0801f 0x3bc51440158002 0x140858161018a)))) (q (q (q (w 0x18406180f701be 0x2ec2a986f3118a 0x23440f40058002 0xd7c3d4854b0532) (w 0x1ffc2cf863d00be 0x158447b850d11da 0xa400082710e4a 0x49c0b784e9003b)) (q (w 0x7e379850f0d52 0x1be403580dd0251 0x76c079875105a6 0xd7c1c9892d0126) (w 0x4b436e40258002 0x134c2ed815b0f36 0x1c2c54587630f86 0x266c3a087430f2a))) (q (q (w 0xa2c42089170b26 0x243c48f82890522 0xa400083930202 0x11b408580ce804f) (w 0x266c16589170246 0xefc3a689390352 0x20ac0cf8393004e 0x1aa4093816f0956)) (q (w 0xef4286892b06be 0x9e00086f3101a 0x122c07680e30209 0x57c0b1815d050e) (w 0x14dc51680110bca 0x9c35481270de6 0x5bc00e801f115e 0x49c39282230a1e))))) (q (q (q (q (w 0x3c13886a90de6 0x26a00ec001077a 0x2cf4493401f80da 0x3c00e80d509d2) (w 0x1854131809c803b 0x12c02683cd07a2 0x142c51680110bca 0x1aa409384ab0de6)) (q (w 0x104004899a8023 0x35c09f86f51272 0x1fb42c981eb0022 0x19c4089819d122e) (w 0x251c2c388c50202 0x1c9427488af121e 0x14435486f3024e 0x9c42a3801d0aa6))) (q (q (w 0x260148001001e 0x83c191881116f9 0x1e6c00a81e303da 0x265c09186dd11de) (w 0xa4442287550dfe 0x1edc1c58395071e 0x195405887a90f82 0x3fc03e801b0176)) (q (w 0x4476859f0602 0xec408740118052 0x4429681231082 0x9443ff881f033e) (w 0xa445a805f077a 0x49c286827109d2 0x2403d850f0d52 0x9940444011801e)))) (q (q (q (w 0xaec2f2861504c6 0x142c4ee8103145a 0x12ac35480f90176 0x1c4266803e802b) (w 0x67c00880150216 0x1aa4093850f00f6 0xef4007800901f2 0x3c00480f9102e)) (q (w 0x4401980048023 0x1600782710012 0x3dc514810b0189 0x5c48440098186) (w 0x4526859d0b2e 0x34011400f8052 0x340108588801b 0x17427480b28023))) (q (q (w 0x140d587c10eaa 0xcf440640158002 0x243c01b85b50146 0x17cc3928015003b) (w 0x3413880050022 0x1ffa00ac0290002 0x23b40b586850146 0xa400082710be6)) (q (w 0x1fbc24b87d68047 0x1fe404d800300da 0x9e0008017100a 0x3f400180251211) (w 0x1a1445240038052 0x1f9a012c0290002 0x1a140148823092e 0x404001812900da)))))) (q (q (q (q (w 0x1be43d389eb004a 0x9c02e87510ea6 0x49c06b80a302de 0x8c50a86a502d6) (w 0x17cc0a98015002e 0x44006829b001e 0x29fa001c001000a 0x1743d4874f0c3e)) (q (w 0x18ec28787ff04a2 0xef400788f711da 0x400d82710536 0x13a400e40158052) (w 0x4400685f3002a 0xa40008003000a 0xe006800301f2 0x360148085121d))) (q (q (w 0x401480e50269 0x3640f24011808e 0x4fc2248ad90376 0x6743f1829d0796) (w 0x634050801301f6 0x342a38005001e 0x19c287801900f2 0xec00080110006)) (q (w 0x1ee437f871d1276 0x192c00c81ab0f82 0x3401c850f0b6a 0x18ec0a98011000a) (w 0x3627480010042 0x19c04b80610011 0x63400680bb0006 0x13a400080110a8e)))) (q (q (q (w 0x5b400386c68013 0x112456c81bb05a6 0x1bec49c89fb0796 0x4fc45787250dea) (w 0x3f402280f7053a 0x251c06b810b0fda 0x3c0098037033a 0x238c487891f0a8e)) (q (w 0x9c447b850f101a 0x17cc0088003118a 0xa40008009000a 0x22dc005803c800f) (w 0xaa004c0070006 0x4003800301ca 0x2402c8a250052 0xc1004009800e))) (q (q (w 0x7c3f0400b8012 0x1400785f30996 0x1c00b88bd0012 0x15a2000c0010006) (w 0x35c000810b0062 0x226c352812702de 0xc003816b01f2 0x133400285f30016)) (w 0x142f9800b02d6 0x38b6d000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3952,(R u1 Z5 1),(R u1 Z5 1)⟩,Z980,(R u106 (R u100 Z1753 100) 106),(R Z2883 u64 64)⟩,⟨⟨Z261,Z4034,Z261,Z261⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R u110 Z3204 110)⟩,⟨⟨(R u12 Z522 12),Z4136,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1341,(R u110 (R u106 Z2356 106) 110),Z3447⟩,⟨(R u12 Z789 12),Z1547,Z2636,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3972,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,Z1810,(R u57 Z2920 57)⟩,⟨⟨(R Z352 u69 69),Z4055,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1204,Z2047,(R u127 Z3294 127)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4157,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1392 u123 123),Z2391,Z3519⟩,⟨(R Z825 u76 76),Z1582,Z2665,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u101 Z1891 101),(R u57 Z2951 57)⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,Z1227,(R u121 Z2102 121),Z3317⟩,⟨Z671,(R u21 Z1461 21),Z2426,Z3577⟩,⟨Z899,(R (R Z1628 u28 28) u64 64),Z2791,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u110 (R u101 Z1933 101) 110),Z3105⟩,⟨⟨(R u12 Z473 12),Z4096,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u121 Z1280 121),(R (R Z2221 u108 108) u123 123),Z3353⟩,⟨Z757,Z1517,Z2560,Z3641⟩,⟨Z934,Z1658,Z2838,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3956,(R u65 Z19 65),(R u65 Z19 65)⟩,Z988,Z1765,Z2893⟩,⟨⟨(R Z272 u5 5),Z4040,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1182,(R u101 Z2000 101),(R u127 Z3241 127)⟩,⟨⟨Z550,Z4141,Z550,Z550⟩,(R Z1365 u28 28),(R u110 (R u106 Z2362 106) 110),Z3458⟩,⟨Z793,Z1552,(R (R Z2644 u116 116) u123 123),Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3977,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,(R u100 Z1848 100),(R u57 Z2927 57)⟩,⟨⟨Z376,Z4059,Z376,Z376⟩,Z1215,Z2051,(R u127 Z3298 127)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4163,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1424,(R u127 Z2411 127),Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 Z1586 127),(R u37 (R u21 Z2720 21) 37),Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3999,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u101 Z1896 101),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,(R u110 (R u106 Z2150 106) 110),Z3322⟩,⟨Z703,(R u85 Z1484 85),(R (R Z2459 u46 46) u64 64),Z3610⟩,⟨Z904,(R (R Z1632 u28 28) u64 64),Z2795,Z3874⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4018,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1128,(R u110 (R u101 Z1939 101) 110),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z502,Z4100,Z502,Z502⟩,(R Z1310 u28 28),(R u44 (R u12 Z2233 12) 44),Z3378⟩,⟨Z774,Z1527,Z2566,Z3663⟩,⟨Z944,(R u37 (R u1 Z1678 1) 37),Z2842,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R Z1787 u36 36),(R Z2907 u116 116)⟩,⟨⟨(R Z295 u69 69),Z4044,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1193,Z2020,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z556,Z4146,Z556,Z556⟩,Z1370,(R u110 Z2369 110),Z3501⟩,⟨Z797,Z1558,Z2649,Z3786⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u116 116),(R (R u100 Z1867 100) u116 116),(R u121 Z2941 121)⟩,⟨⟨Z396,Z4063,Z396,Z396⟩,Z1219,Z2057,Z3302⟩,⟨Z631,Z1431,Z2415,Z3563⟩,⟨(R u85 (R u65 Z868 65) 85),(R u127 Z1592 127),(R u101 (R u85 Z2746 85) 101),Z3840⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),Z1905,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1245 57),Z2170,Z3331⟩,⟨Z718,Z1504,(R u110 Z2476 110),Z3616⟩,⟨Z922,Z1640,Z2803,Z3878⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4024,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1133 21),(R u37 Z1959 37),Z3158⟩,⟨⟨(R Z506 u76 76),Z4127,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1314 u28 28),(R Z2299 u46 46),Z3401⟩,⟨(R u12 Z778 12),Z1533,(R (R Z2589 u116 116) u122 122),Z3674⟩,⟨Z956,(R u101 (R u65 Z1704 65) 101),Z2855,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3965,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1015 u28 28),(R u100 Z1799 100),(R Z2911 u116 116)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,Z1199,(R u100 Z2042 100),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R Z560 u76 76),Z4152,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1384,(R u110 (R u106 Z2374 106) 110),Z3510⟩,⟨Z813,Z1570,Z2656,Z3792⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1062 85),(R u37 Z1873 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z402,Z4070,Z402,Z402⟩,Z1223,(R u57 Z2083 57),Z3308⟩,⟨Z647,(R Z1441 u76 76),(R u127 Z2420 127),Z3569⟩,⟨Z894,(R u127 Z1599 127),Z2768,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),(R u37 Z1912 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u12 Z460 12),Z4092,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u121 Z1268 121),Z2214,Z3339⟩,⟨Z740,Z1513,(R u57 Z2490 57),Z3632⟩,⟨Z927,Z1654,Z2813,Z3897⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4029,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1157 85),(R u37 Z1971 37),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u12 Z517 12),Z4131,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1337 u122 122),(R u110 (R u101 Z2311 101) 110),Z3434⟩,⟨(R u12 Z783 12),Z1540,Z2594,Z3757⟩,⟨Z969,(R u106 (R u100 Z1749 100) 106),Z2872,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3953,(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,(R u100 Z1754 100),(R Z2885 u64 64)⟩,⟨⟨Z262,Z4035,Z262,Z262⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R Z3206 u122 122)⟩,⟨⟨Z525,Z4137,Z525,Z525⟩,(R Z1362 u28 28),(R u110 Z2358 110),Z3452⟩,⟨(R u12 Z790 12),Z1549,Z2639,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3973,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1027,Z1811,(R u57 Z2922 57)⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,Z1205,(R u100 Z2048 100),(R u127 Z3295 127)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4158,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1393 u123 123),Z2395,Z3521⟩,⟨(R Z829 u76 76),(R u127 Z1583 127),Z2700,Z3827⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,(R u85 Z1073 85),(R u101 Z1892 101),(R u57 Z2953 57)⟩,⟨⟨(R u1 Z408 1),Z4075,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1228,(R u121 Z2106 121),Z3318⟩,⟨Z692,(R u21 Z1462 21),(R u127 Z2427 127),Z3578⟩,⟨Z901,(R (R Z1629 u28 28) u64 64),Z2792,Z3866⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u57 Z3111 57)⟩,⟨⟨Z491,Z4097,Z491,Z491⟩,Z1282,(R Z2222 u123 123),Z3357⟩,⟨Z758,Z1518,Z2562,Z3644⟩,⟨Z936,Z1659,Z2839,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3957,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,Z1782,Z2899⟩,⟨⟨Z284,Z4041,Z284,Z284⟩,Z1187,Z2009,(R u127 Z3245 127)⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,(R Z1366 u28 28),(R u110 (R u106 Z2366 106) 110),Z3465⟩,⟨(R u12 Z794 12),Z1553,(R (R Z2645 u116 116) u123 123),Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u116 116),(R u100 Z1851 100),(R u57 Z2929 57)⟩,⟨⟨Z378,Z4060,Z378,Z378⟩,Z1216,(R u100 Z2054 100),(R u127 Z3299 127)⟩,⟨⟨Z619,Z4165,Z619,Z619⟩,Z1425,Z2412,Z3534⟩,⟨(R u21 (R u1 Z847 1) 21),Z1587,(R u101 (R u85 Z2736 85) 101),Z3831⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4000,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u57 Z3003 57)⟩,⟨⟨(R u65 Z440 65),Z4084,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u106 Z2152 106),Z3325⟩,⟨(R u110 Z706 110),(R u85 Z1487 85),(R u110 Z2463 110),Z3613⟩,⟨Z908,Z1637,Z2797,Z3875⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4019,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1129,(R u110 (R u101 Z1940 101) 110),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u106 Z503 106),Z4124,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1311 u28 28),(R u44 (R u12 Z2242 12) 44),Z3380⟩,⟨Z775,Z1529,Z2567,Z3665⟩,⟨Z945,(R u101 (R u65 Z1692 65) 101),(R u127 Z2849 127),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1011 u28 28),(R u100 Z1796 100),(R Z2908 u116 116)⟩,⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1195,Z2025,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z557,Z4149,Z557,Z557⟩,Z1372,(R u110 Z2370 110),Z3505⟩,⟨Z805,Z1559,Z2651,Z3787⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3983,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2942 121)⟩,⟨⟨Z399,Z4065,Z399,Z399⟩,Z1220,Z2061,Z3303⟩,⟨(R Z642 u5 5),Z1433,(R u127 Z2416 127),Z3564⟩,⟨(R u85 (R u65 Z873 65) 85),(R u127 Z1595 127),Z2753,Z3841⟩⟩,⟨⟨⟨Z113,Z4004,Z113,Z113⟩,(R u21 Z1086 21),(R u37 Z1906 37),Z3052⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1248 57),(R u44 Z2175 44),Z3333⟩,⟨Z724,Z1507,(R u110 Z2477 110),Z3617⟩,⟨Z923,Z1641,Z2804,Z3879⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4025,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,Z1317,(R u110 (R u101 Z2304 101) 110),Z3408⟩,⟨Z779,Z1537,(R (R Z2591 u116 116) u122 122),Z3730⟩,⟨Z957,Z1712,Z2859,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3966,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1017,(R u100 Z1800 100),(R u57 Z2915 57)⟩,⟨⟨Z335,Z4050,Z335,Z335⟩,Z1200,(R u100 Z2043 100),(R u127 Z3291 127)⟩,⟨⟨(R Z561 u76 76),Z4154,(R Z561 u76 76),(R Z561 u76 76)⟩,(R Z1389 u123 123),(R u110 Z2379 110),Z3512⟩,⟨Z819,(R Z1577 u63 63),Z2658,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2947 57)⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,Z1224,(R u121 (R u106 Z2093 106) 121),Z3309⟩,⟨Z648,(R Z1445 u76 76),Z2421,Z3570⟩,⟨Z896,Z1600,Z2770,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),(R u37 Z1915 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u12 Z462 12),Z4093,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u121 Z1271 121),(R (R Z2217 u108 108) u123 123),Z3341⟩,⟨Z747,Z1514,(R u121 Z2516 121),Z3633⟩,⟨Z929,Z1655,(R Z2830 u63 63),Z3898⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4030,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1158 85),(R u101 Z1985 101),(R Z3183 u46 46)⟩,⟨⟨(R u12 Z518 12),Z4133,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1338 u122 122),(R u101 Z2313 101),Z3436⟩,⟨(R u12 Z784 12),Z1541,Z2615,Z3759⟩,⟨Z970,(R u100 Z1750 100),Z2875,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3954,(R u1 Z10 1),(R u1 Z10 1)⟩,Z983,(R u106 Z1755 106),Z2887⟩,⟨⟨Z265,Z4036,Z265,Z265⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u127 Z3239 127)⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,(R Z1363 u28 28),(R u110 Z2359 110),Z3454⟩,⟨Z791,Z1550,(R (R Z2641 u116 116) u123 123),Z3775⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3974,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1029,Z1817,(R u57 Z2923 57)⟩,⟨⟨Z365,Z4057,Z365,Z365⟩,Z1206,(R u100 Z2049 100),(R u127 Z3296 127)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4159,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1421,(R Z2408 u63 63),Z3522⟩,⟨Z830,Z1584,(R u37 (R u21 Z2710 21) 37),Z3828⟩⟩,⟨⟨⟨Z88,Z3997,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),(R u57 Z2955 57)⟩,⟨⟨Z429,Z4076,Z429,Z429⟩,Z1229,(R u121 Z2109 121),Z3319⟩,⟨(R Z694 u46 46),(R u85 Z1475 85),(R u127 Z2428 127),Z3579⟩,⟨Z902,(R Z1630 u64 64),Z2793,Z3868⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,(R u85 Z1111 85),(R u110 (R u101 Z1936 101) 110),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z492 106),Z4098,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1288,(R u44 Z2229 44),Z3372⟩,⟨Z772,Z1519,Z2563,Z3651⟩,⟨Z941,(R u37 (R u1 Z1666 1) 37),(R u127 Z2840 127),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,Z1784,Z2900⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,Z1189,Z2011,(R u127 Z3246 127)⟩,⟨⟨Z554,Z4144,Z554,Z554⟩,Z1367,(R u110 (R u106 Z2367 106) 110),Z3488⟩,⟨(R u12 Z795 12),Z1554,(R Z2646 u123 123),Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3979,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1038 u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2939 121)⟩,⟨⟨Z383,Z4061,Z383,Z383⟩,Z1217,(R u100 Z2055 100),(R u127 Z3300 127)⟩,⟨Z621,Z1427,Z2413,Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),(R u127 Z1588 127),(R u101 (R u85 Z2742 85) 101),Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4001,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1079 21),(R u101 Z1901 101),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z441 65),Z4085,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),(R u110 (R u106 Z2161 106) 110),Z3327⟩,⟨Z709,(R u85 Z1490 85),(R u110 Z2465 110),Z3614⟩,⟨Z920,Z1638,Z2798,Z3876⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4020,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u106 Z504 106),Z4125,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1312 u28 28),(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3395⟩,⟨Z776,Z1530,Z2586,Z3668⟩,⟨Z946,(R u101 (R u65 Z1698 65) 101),(R u127 Z2850 127),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3963,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1013 u28 28),(R u100 Z1797 100),Z2909⟩,⟨⟨Z318,Z4046,Z318,Z318⟩,Z1197,Z2027,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z558,Z4150,Z558,Z558⟩,Z1373,(R u110 (R u106 Z2372 106) 110),Z3508⟩,⟨Z811,Z1561,Z2652,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3984,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2943 121)⟩,⟨⟨Z400,Z4066,Z400,Z400⟩,Z1221,(R u57 Z2076 57),Z3305⟩,⟨(R Z644 u5 5),Z1435,Z2417,Z3566⟩,⟨(R u85 (R u65 Z875 65) 85),(R u127 Z1597 127),Z2764,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1102,(R u37 Z1909 37),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,(R u57 Z1251 57),Z2185,Z3337⟩,⟨Z736,Z1510,(R Z2486 u108 108),Z3619⟩,⟨Z924,Z1646,Z2806,Z3881⟩⟩,⟨⟨⟨Z179,Z4026,Z179,Z179⟩,(R u21 Z1144 21),(R u37 Z1969 37),(R Z3180 u64 64)⟩,⟨⟨(R u12 Z513 12),Z4129,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1328,(R u110 (R u101 Z2307 101) 110),Z3432⟩,⟨Z780,Z1538,(R Z2592 u122 122),Z3739⟩,⟨Z959,Z1731,Z2862,Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3968,Z35,Z35⟩,Z1018,(R u100 Z1801 100),(R u57 Z2918 57)⟩,⟨⟨(R Z349 u69 69),Z4051,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1201,(R u100 Z2044 100),(R u127 Z3292 127)⟩,⟨⟨(R Z562 u76 76),Z4155,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1390 u123 123),Z2382,Z3515⟩,⟨Z823,(R Z1579 u63 63),Z2660,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),(R u101 Z1889 101),(R u57 Z2948 57)⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,Z1225,(R u121 (R u106 Z2096 106) 121),Z3310⟩,⟨(R Z669 u69 69),(R u21 Z1449 21),(R u127 Z2424 127),Z3572⟩,⟨Z897,Z1606,Z2771,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R Z1931 u46 46),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u12 Z470 12),Z4094,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u121 Z1274 121),(R (R Z2219 u108 108) u123 123),Z3347⟩,⟨Z753,Z1515,Z2537,Z3635⟩,⟨Z930,Z1656,(R Z2832 u63 63),Z3900⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4031,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u12 Z519 12),Z4134,(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1339 u122 122),(R u101 Z2316 101),Z3437⟩,⟨Z787,Z1543,Z2616,Z3761⟩,⟨Z971,(R u100 Z1751 100),(R Z2880 u64 64),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,(R u106 Z1758 106),Z2888⟩,⟨⟨(R Z270 u5 5),Z4037,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u127 Z3240 127)⟩,⟨⟨Z531,Z4139,Z531,Z531⟩,(R Z1364 u28 28),(R u110 (R u106 Z2361 106) 110),Z3456⟩,⟨Z792,Z1551,(R (R Z2642 u116 116) u123 123),Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3976,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1032,(R u100 Z1845 100),(R u57 Z2925 57)⟩,⟨⟨Z374,Z4058,Z374,Z374⟩,Z1213,(R u100 Z2050 100),(R u127 Z3297 127)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4162,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1422,Z2409,Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),Z1585,(R u37 (R u21 Z2716 21) 37),Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u101 Z1895 101),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z434 65),Z4077,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1230,(R u110 (R u106 Z2148 106) 110),Z3321⟩,⟨(R Z697 u46 46),(R u85 Z1482 85),Z2435,Z3608⟩,⟨Z903,(R (R Z1631 u28 28) u64 64),Z2794,Z3873⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4017,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R u57 Z3124 57)⟩,⟨⟨(R u106 Z495 106),Z4099,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1309 u28 28),(R u44 (R u12 Z2230 12) 44),Z3375⟩,⟨Z773,Z1520,Z2565,Z3661⟩,⟨Z943,(R u37 (R u1 Z1672 1) 37),(R u127 Z2841 127),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,Z1785,(R Z2906 u116 116)⟩,⟨⟨Z292,Z4043,Z292,Z292⟩,Z1191,Z2019,(R u127 Z3252 127)⟩,⟨⟨Z555,Z4145,Z555,Z555⟩,Z1369,(R u110 (R u106 Z2368 106) 110),Z3491⟩,⟨(R u12 Z796 12),Z1556,Z2648,Z3784⟩⟩,⟨⟨⟨Z61,Z3981,Z61,Z61⟩,(R Z1039 u116 116),(R (R u100 Z1866 100) u108 108),(R u121 Z2940 121)⟩,⟨⟨Z394,Z4062,Z394,Z394⟩,Z1218,(R u100 Z2056 100),Z3301⟩,⟨Z622,Z1429,(R u127 Z2414 127),Z3550⟩,⟨(R u85 (R u65 Z862 65) 85),(R u127 Z1589 127),(R u101 (R u85 Z2745 85) 101),Z3833⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3328⟩,⟨(R u110 Z715 110),Z1500,(R u110 Z2475 110),Z3615⟩,⟨Z921,Z1639,Z2800,Z3877⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4021,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1131 21),Z1958,(R u121 Z3150 121)⟩,⟨⟨(R u106 Z505 106),Z4126,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1313,Z2276,Z3399⟩,⟨Z777,Z1532,(R (R Z2588 u116 116) u122 122),Z3670⟩,⟨Z954,(R u101 (R u65 Z1703 65) 101),(R u127 Z2852 127),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3964,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1014 u28 28),(R u100 Z1798 100),(R Z2910 u116 116)⟩,⟨⟨Z331,Z4047,Z331,Z331⟩,Z1198,Z2031,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R Z559 u76 76),Z4151,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1375,(R u110 (R u106 Z2373 106) 110),Z3509⟩,⟨Z812,Z1565,Z2654,Z3791⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3985,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2944 121)⟩,⟨⟨Z401,Z4069,Z401,Z401⟩,Z1222,(R u57 Z2080 57),Z3307⟩,⟨Z645,Z1438,(R u127 Z2418 127),Z3568⟩,⟨Z883,(R u127 Z1598 127),Z2767,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,(R u121 Z1265 121),Z2207,Z3338⟩,⟨Z737,Z1512,Z2488,Z3620⟩,⟨Z925,Z1649,Z2812,Z3896⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4028,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u12 Z515 12),Z4130,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1336 u122 122),(R u110 (R u101 Z2310 101) 110),Z3433⟩,⟨(R u12 Z782 12),Z1539,(R (R Z2593 u116 116) u122 122),Z3756⟩,⟨Z967,(R (R Z1734 u36 36) u42 42),Z2863,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3971,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1020,Z1808,(R u57 Z2919 57)⟩,⟨⟨(R Z350 u69 69),Z4052,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1202,Z2045,(R u127 Z3293 127)⟩,⟨⟨(R Z563 u76 76),Z4156,(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1391 u123 123),Z2386,Z3517⟩,⟨(R Z824 u76 76),Z1580,Z2662,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),(R u101 Z1890 101),(R u57 Z2950 57)⟩,⟨⟨Z405,Z4073,Z405,Z405⟩,Z1226,(R u121 (R u106 Z2100 106) 121),Z3316⟩,⟨(R Z670 u69 69),(R u21 Z1456 21),(R u127 Z2425 127),Z3574⟩,⟨Z898,(R Z1627 u28 28),Z2790,Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u12 Z471 12),Z4095,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u121 Z1277 121),(R (R Z2220 u108 108) u123 123),Z3351⟩,⟨Z756,Z1516,Z2541,Z3639⟩,⟨Z932,Z1657,(R u127 Z2837 127),Z3901⟩⟩,⟨⟨⟨Z258,Z4032,Z258,Z258⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u110 Z3198 110)⟩,⟨⟨(R u12 Z520 12),Z4135,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1340 u122 122),(R u101 Z2317 101),Z3439⟩,⟨(R u12 Z788 12),Z1544,Z2618,Z3762⟩,⟨Z972,(R u106 (R u100 Z1752 100) 106),(R Z2881 u64 64),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
