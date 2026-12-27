import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4228358203) (lf 9445818464106941382832) (lf 16912449571)) (node (lf 12282224791) (lf 35738356260913) (lf 9482770506747171700960) (lf 14362116182)) (node (lf 811043) (lf 1761367) (lf 3342667) (lf 811043)) (node (lf 11879686285) (lf 62129454243941) (lf 10939924496) (lf 11879686285))) (node (node (lf 7305658333200028598407) (lf 33538661785629) (lf 2040023) (lf 138549740404776)) (node (lf 87421711769747) (lf 1153027620096835744) (lf 3244303) (lf 15435874404)) (node (lf 1368103) (lf 2072795) (lf 3375461) (lf 1368103)) (node (lf 1450033) (lf 16712016041) (lf 92369446043676) (lf 1450033))) (node (node (lf 11544002701) (lf 139100905971869) (lf 1711436586065756268) (lf 12214362166)) (node (lf 8191210140627843104910) (lf 12175328519692063703106) (lf 3457321) (lf 2031851)) (node (lf 1384489) (lf 69825364451415) (lf 3285391) (lf 1384489)) (node (lf 132504104607919) (lf 1957999) (lf 98966650126366) (lf 132504104607919))) (node (node (lf 1543675923) (lf 106115691405495) (lf 141304359002353) (lf 12885778496)) (node (lf 10805829777) (lf 1712209) (lf 3424567) (lf 10805829777)) (node (lf 385069) (lf 17248821457) (lf 3391869) (lf 385069)) (node (lf 1482805) (lf 140203773452495) (lf 12080930868) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 1548349) (lf 1007715) (lf 98967321215016)) (node (lf 14429905047) (lf 11806208975238779502624) (lf 3187075) (lf 131955757547606)) (node (lf 29140078370853) (lf 6376054807) (lf 3178841) (lf 29140078370853)) (node (lf 15906349229) (lf 1621357445551800420) (lf 105562780467216) (lf 15906349229))) (node (node (lf 1188959098322862084) (lf 106115557187765) (lf 2089143) (lf 12080144436)) (node (lf 33537051025429) (lf 1630279) (lf 3359007) (lf 2031716)) (node (lf 56628540153895) (lf 16980385949) (lf 3506533) (lf 56628540153895)) (node (lf 35737416605713) (lf 1958123) (lf 117658213859356) (lf 35737416605713))) (node (node (lf 9961593105863934074886) (lf 35738356244535) (lf 1711436585663037500) (lf 126456051843126)) (node (lf 35736342749213) (lf 15705260238) (lf 3244331) (lf 17047576702)) (node (lf 10920940892388331929608) (lf 123710025162959) (lf 3441009) (lf 10920940892388331929608)) (node (lf 132503030833321) (lf 69826572574799) (lf 117658348077086) (lf 132503030833321))) (node (node (lf 29139004465157) (lf 106115691307167) (lf 141304358969537) (lf 138551351017536)) (node (lf 123708011454623) (lf 53331750395921) (lf 3375425) (lf 123708011454623)) (node (lf 1532077) (lf 6913040483) (lf 3506557) (lf 1532077)) (node (lf 12617949348) (lf 62129856946225) (lf 12886237248) (lf 12617949348)))) (node (node (node (lf 4764852231) (lf 68723570860085) (lf 811059) (lf 117659019165736)) (node (lf 10738647176) (lf 106115557105825) (lf 3293443) (lf 15033204832)) (node (lf 55528088969221) (lf 12617996332616565440534) (lf 3490139) (lf 55528088969221)) (node (lf 4228243495) (lf 16175145191) (lf 126453501706256) (lf 4228243495))) (node (node (lf 11342585993) (lf 139100906021045) (lf 17249018089) (lf 126455917625396)) (node (lf 10805813403) (lf 14430101703) (lf 3178789) (lf 15772467302)) (node (lf 100617059377319) (lf 53332690034775) (lf 3424615) (lf 100617059377319)) (node (lf 62125695639569) (lf 62129722662957) (lf 15771861020) (lf 62125695639569))) (node (node (lf 113811198828687) (lf 69823350956079) (lf 2089087) (lf 16644489270)) (node (lf 53330676293663) (lf 7449747535) (lf 3375413) (lf 16913465468)) (node (lf 97318121808009) (lf 122609976598687) (lf 3359091) (lf 97318121808009)) (node (lf 106114751733905) (lf 110620845065368920025317422) (lf 15771877406) (lf 106114751733905))) (node (node (lf 47830836371463) (lf 140200551866527) (lf 141304224751857) (lf 819267)) (node (lf 106113677893777) (lf 14027448465) (lf 3506497) (lf 106113677893777)) (node (lf 1925295) (lf 1892455) (lf 3408255) (lf 1925295)) (node (lf 34638307680295) (lf 13577312605488510795824) (lf 819235) (lf 34638307680295)))) (node (node (node (lf 13355786375) (lf 68723839311925) (lf 8389566517) (lf 11275165736)) (node (lf 1310856) (lf 1153027620231151792) (lf 3547567) (lf 131956428636256)) (node (lf 99517413531813) (lf 12765696389844703002650) (lf 3473761) (lf 99517413531813)) (node (lf 11879702695) (lf 15638257833) (lf 138548129792016) (lf 11879702695))) (node (node (lf 24740957921293) (lf 106115557073053) (lf 8389615675) (lf 16644472884)) (node (lf 34636696870935) (lf 1035945575865442438) (lf 3309863) (lf 139653412798566)) (node (lf 6715398561535624495238) (lf 53332690001951) (lf 3260777) (lf 6715398561535624495238)) (node (lf 106114751783081) (lf 68726792429613) (lf 139648446742556) (lf 106114751783081))) (node (node (lf 7674566190327676371080) (lf 69823216705567) (lf 1720444884026638398) (lf 117660629778496)) (node (lf 53330676293649) (lf 14027448463) (lf 3506485) (lf 53330676293649)) (node (lf 1044931881915957412) (lf 6510338081) (lf 3449251) (lf 1044931881915957412)) (node (lf 8855301943827497320592) (lf 132507192058063) (lf 139648580960286) (lf 8855301943827497320592))) (node (node (lf 10671546515) (lf 9371810785588751548574) (lf 141303956250849) (lf 2031683)) (node (lf 8265006124671624773776) (lf 16174948497) (lf 3162443) (lf 8265006124671624773776)) (node (lf 4094042157) (lf 13208364209916567142438) (lf 3539327) (lf 4094042157)) (node (lf 1396146124410372118) (lf 9445818464107210014928) (lf 16107044899) (lf 1396146124410372118))))) (node (node (node (node (lf 1335431) (lf 12819341499) (lf 9445818463007429755056) (lf 16912769148)) (node (lf 14429708439) (lf 11806208975238779502624) (lf 9482770506747171569856) (lf 126458199326806)) (node (lf 1351843) (lf 5839151175) (lf 3359063) (lf 1351843)) (node (lf 15906250925) (lf 57731273498665) (lf 92368640737296) (lf 15906250925))) (node (node (lf 1122313) (lf 68723570810925) (lf 2039991) (lf 139649252048936)) (node (lf 102815008792731) (lf 581699) (lf 3211543) (lf 876644)) (node (lf 30239724216359) (lf 1794205) (lf 3391845) (lf 30239724216359)) (node (lf 35737416622121) (lf 893035) (lf 98966515908636) (lf 35737416622121))) (node (node (lf 1171471) (lf 9298023808194401632412) (lf 14020088513050675347516) (lf 117659958689846)) (node (lf 8191210140627843072142) (lf 1794255) (lf 3522857) (lf 16912449643)) (node (lf 26940786663461) (lf 69825364418591) (lf 3342703) (lf 26940786663461)) (node (lf 132503030849681) (lf 69826572574823) (lf 100066161770526) (lf 132503030849681))) (node (node (lf 1812111379) (lf 106115691405471) (lf 141304359002305) (lf 15772155968)) (node (lf 12953329823) (lf 62128917192783) (lf 3473719) (lf 12953329823)) (node (lf 10994736881380318609442) (lf 17248821409) (lf 3416479) (lf 10994736881380318609442)) (node (lf 11363716799950764785700) (lf 131407143362735) (lf 12214255651) (lf 11363716799950764785700)))) (node (node (node (lf 2483101701) (lf 35738222026781) (lf 1007699) (lf 100066832859176)) (node (lf 100615985488019) (lf 1441187619047604256) (lf 3195139) (lf 16644751446)) (node (lf 55528357437477) (lf 5839052823) (lf 3211609) (lf 55528357437477)) (node (lf 8707709976289488437388) (lf 1621357445551800360) (lf 117657408552976) (lf 8707709976289488437388))) (node (node (lf 9731907719) (lf 106115557187741) (lf 1892567) (lf 117659824472116)) (node (lf 10478020867438799962132) (lf 56630687948871) (lf 3408159) (lf 16912449636)) (node (lf 56628540203047) (lf 2072733) (lf 3539301) (lf 56628540203047)) (node (lf 62126769446957) (lf 1941613) (lf 123155772080156) (lf 62126769446957))) (node (node (lf 113809185431687) (lf 35738356211759) (lf 17249050813) (lf 12214689846)) (node (lf 53328528793629) (lf 7315529805) (lf 3309867) (lf 16644964464)) (node (lf 10920940892388331913224) (lf 140202833862863) (lf 3457393) (lf 10920940892388331913224)) (node (lf 106114751766673) (lf 69826572574767) (lf 123155906297886) (lf 106114751766673))) (node (node (lf 1237015) (lf 140200686117039) (lf 141304358904033) (lf 139650862661696)) (node (lf 10805813393) (lf 62128917192721) (lf 3408193) (lf 10805813393)) (node (lf 1925293) (lf 13134604257418583777378) (lf 3539325) (lf 1925293)) (node (lf 1540277) (lf 62129856716849) (lf 14362001443) (lf 1540277)))) (node (node (node (lf 2617434119) (lf 68723570860061) (lf 679987) (lf 123156577386536)) (node (lf 1310870) (lf 141300197728417) (lf 3326211) (lf 126458870415456)) (node (lf 55528894341157) (lf 122060220711062) (lf 3318163) (lf 55528894341157)) (node (lf 7449468967) (lf 132506789404841) (lf 15771762704) (lf 7449468967))) (node (node (lf 1187977) (lf 106115557138605) (lf 17181909224) (lf 12080472116)) (node (lf 12684894365) (lf 15503843527) (lf 3195173) (lf 131956831289446)) (node (lf 127005338443943) (lf 69825498701915) (lf 3457383) (lf 127005338443943)) (node (lf 62126769446929) (lf 68727060930637) (lf 131951865233436) (lf 62126769446929))) (node (node (lf 26939175854089) (lf 69823350956063) (lf 1720444884832075870) (lf 138550679928886)) (node (lf 35736342732817) (lf 6375989319) (lf 3391797) (lf 17047683198)) (node (lf 128104984289445) (lf 140202699514015) (lf 3391859) (lf 128104984289445)) (node (lf 132504104607913) (lf 110621361578709332567638062) (lf 131951999451166) (lf 132504104607913))) (node (node (lf 47832447049751) (lf 105015642808479) (lf 141304224751841) (lf 15435874371)) (node (lf 12953329809) (lf 132506252353743) (lf 3522881) (lf 12953329809)) (node (lf 1925307) (lf 13208364209916567371846) (lf 3441023) (lf 1925307)) (node (lf 34638307581975) (lf 13577312605488242360368) (lf 1335396) (lf 34638307581975)))) (node (node (node (lf 11208417415) (lf 35738221912093) (lf 7852564533) (lf 15771959336)) (node (lf 32437673631771) (lf 1153027620231151776) (lf 3383707) (lf 16644833376)) (node (lf 94569275629730) (lf 1827035) (lf 3490145) (lf 94569275629730)) (node (lf 11879702671) (lf 16712081641) (lf 139647641436176) (lf 11879702671))) (node (node (lf 42333143965709) (lf 139101174472877) (lf 8523833435) (lf 138550545711156)) (node (lf 86441664369572614550798358) (lf 1908935) (lf 3375401) (lf 16107044971)) (node (lf 8486322024707362447522) (lf 69825498701903) (lf 3162479) (lf 8486322024707362447522)) (node (lf 97318524493969) (lf 139104396091565) (lf 10603487262) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 69823216672815) (lf 14093884496544365527102) (lf 123158187999296)) (node (lf 10805829789) (lf 16040714439) (lf 3522869) (lf 10805829789)) (node (lf 1044928033423917192) (lf 6510223393) (lf 3187075) (lf 1044928033423917192)) (node (lf 3691421747) (lf 140203907735759) (lf 11274616867) (lf 3691421747))) (node (node (lf 12282159251) (lf 9371810785588483047582) (lf 141303956250817) (lf 16912449603)) (node (lf 303139) (lf 132506252353681) (lf 3195211) (lf 303139)) (node (lf 7315267629) (lf 13208364209366475784230) (lf 85771570872336) (lf 7315267629)) (node (lf 1396149973036613654) (lf 9445818464107210014896) (lf 16107462768) (lf 1396149973036613654))))) (node (node (node (node (lf 1335443) (lf 12685107355) (lf 1007733) (lf 17046683683)) (node (lf 12282159239) (lf 1441187619047702576) (lf 9482770506746634698944) (lf 14362173526)) (node (lf 1368227) (lf 5839151127) (lf 3424599) (lf 1368227)) (node (lf 12684992677) (lf 62129454243881) (lf 98965710602256) (lf 12684992677))) (node (node (lf 22541129293831) (lf 68723570810909) (lf 2089191) (lf 100067638165556)) (node (lf 981886983952629915) (lf 680003) (lf 3293467) (lf 1925220)) (node (lf 56628003282983) (lf 2072801) (lf 3424613) (lf 56628003282983)) (node (lf 62126769446959) (lf 909419) (lf 100066027552796) (lf 62126769446959))) (node (node (lf 25840603766799) (lf 9298010295745849426076) (lf 1711436586065756220) (lf 123157516910646)) (node (lf 1318945) (lf 1925327) (lf 3162411) (lf 16913358972)) (node (lf 10920940892388331929636) (lf 140202833862875) (lf 3375473) (lf 10920940892388331929636)) (node (lf 106114751766697) (lf 62129856897103) (lf 105563719991326) (lf 106114751766697))) (node (node (lf 10335994003) (lf 106115691372719) (lf 141304358969585) (lf 131954281152576)) (node (lf 15100813471) (lf 53331750412305) (lf 3506487) (lf 15100813471)) (node (lf 1433773) (lf 141302345375905) (lf 3441021) (lf 1433773)) (node (lf 11363716799950764785684) (lf 9372022478413690945710) (lf 12215148598) (lf 11363716799950764785684)))) (node (node (node (lf 2483200005) (lf 68723839311931) (lf 1007667) (lf 105564391079976)) (node (lf 118208171532435) (lf 1441187618913386528) (lf 3227907) (lf 138552827412566)) (node (lf 29139809902597) (lf 52232641470535) (lf 3227993) (lf 29139809902597)) (node (lf 4228259887) (lf 1621357445551783976) (lf 123154966773776) (lf 4228259887))) (node (node (lf 11342520455) (lf 139101174472891) (lf 1892535) (lf 123157382692916)) (node (lf 10478020867438799962124) (lf 56630687883271) (lf 3490079) (lf 17046683748)) (node (lf 56628540137479) (lf 138553499271324) (lf 3359079) (lf 56628540137479)) (node (lf 35737416572945) (lf 68727060930661) (lf 10469802012) (lf 35737416572945))) (node (node (lf 113810124972175) (lf 35738356211743) (lf 16980484285) (lf 15772074038)) (node (lf 35736342749201) (lf 1695823) (lf 3326251) (lf 138554572243056)) (node (lf 97318121824421) (lf 123710025097375) (lf 3482023) (lf 97318121824421)) (node (lf 132504104607917) (lf 69826438291535) (lf 10604019742) (lf 132504104607917))) (node (node (lf 47832446984211) (lf 140200686117023) (lf 141304358904001) (lf 14362001475)) (node (lf 12953329821) (lf 15101206735) (lf 3440961) (lf 12953329821)) (node (lf 1433763) (lf 107598678076773038304280612) (lf 3359103) (lf 1433763)) (node (lf 1482916) (lf 13577312605488510992464) (lf 14362632278) (lf 1482916)))) (node (node (node (lf 4764917767) (lf 35738221977645) (lf 13651140117477859147826) (lf 11275108392)) (node (lf 1228936) (lf 141300197630113) (lf 3350935) (lf 15033262176)) (node (lf 55528894275589) (lf 2818134) (lf 3375457) (lf 55528894275589)) (node (lf 7449600047) (lf 16712016103) (lf 131951059927056) (lf 7449600047))) (node (node (lf 11342585993) (lf 106115557138589) (lf 8523849851) (lf 15772057652)) (node (lf 846764701413228684) (lf 14430036103) (lf 3227941) (lf 16644882534)) (node (lf 100616656707719) (lf 53332690001999) (lf 3539303) (lf 100616656707719)) (node (lf 91880723694654925561987088) (lf 68727060930605) (lf 16644276252) (lf 91880723694654925561987088))) (node (node (lf 44533509398543) (lf 34638576148511) (lf 1720444884832075838) (lf 139650191573046)) (node (lf 53328528777233) (lf 7449731087) (lf 3424565) (lf 139654889193596)) (node (lf 128104447385737) (lf 1843297) (lf 3424627) (lf 128104447385737)) (node (lf 132503030800529) (lf 110621361574202983892762670) (lf 16644292638) (lf 132503030800529))) (node (node (lf 47832446984199) (lf 140200551768223) (lf 141304224751809) (lf 1925187)) (node (lf 15100813457) (lf 123709085573265) (lf 3547567) (lf 15100813457)) (node (lf 1053944579064430754) (lf 13208364209916567371814) (lf 3473791) (lf 1053944579064430754)) (node (lf 1396149973036711974) (lf 13577312604388730732592) (lf 15435874339) (lf 1396149973036711974)))) (node (node (node (lf 13355901063) (lf 68723839311917) (lf 2089209) (lf 131952670539816)) (node (lf 50029859676187) (lf 9445602264933595480224) (lf 3178761) (lf 138553498501216)) (node (lf 98967322140834) (lf 1794203) (lf 3514795) (lf 98967322140834)) (node (lf 12819226791) (lf 136905372803241) (lf 86871887822876) (lf 12819226791))) (node (node (lf 95118293082253) (lf 103915996946589) (lf 8523833403) (lf 139650057355316)) (node (lf 86441664369572614550765582) (lf 1908873) (lf 3408169) (lf 16108052592)) (node (lf 8486285992611741450374) (lf 53332689936415) (lf 3211631) (lf 8486285992611741450374)) (node (lf 132503030849705) (lf 131957302050988) (lf 10940039198) (lf 132503030849705))) (node (node (lf 7674638256168252850312) (lf 69823216672799) (lf 1153061708313116862) (lf 12885721152)) (node (lf 88521357631633) (lf 14966972559) (lf 3359031) (lf 88521357631633)) (node (lf 1044931881915957384) (lf 1585320401457250336) (lf 3219847) (lf 1044931881915957384)) (node (lf 3959873587) (lf 140203907735727) (lf 11275624488) (lf 3959873587))) (node (node (lf 14429642899) (lf 9371806279240076607646) (lf 141303956119745) (lf 17046683715)) (node (lf 319523) (lf 1080987069898670224) (lf 3244363) (lf 319523)) (node (lf 7315234853) (lf 1071984270166769830) (lf 86871082516496) (lf 7315234853)) (node (lf 11437260579116744491030) (lf 8892402629997261095088) (lf 2031651) (lf 11437260579116744491030))))) (node (node (node (node (lf 10872832134) (lf 104466222637210) (lf 958515) (lf 17046986878)) (node (lf 14429642887) (lf 1441187619047702560) (lf 3162371) (lf 15772336214)) (node (lf 1351717) (lf 6376054855) (lf 3473751) (lf 1351717)) (node (lf 15906218149) (lf 62129454227497) (lf 100065222246416) (lf 15906218149))) (node (node (lf 22541129293829) (lf 68723570745373) (lf 2089175) (lf 105565196386356)) (node (lf 1286173) (lf 811075) (lf 3522845) (lf 16107044964)) (node (lf 30239321546759) (lf 1843357) (lf 3457381) (lf 30239321546759)) (node (lf 35737416605737) (lf 1941739) (lf 105563585773596) (lf 35737416605737))) (node (node (lf 43432789811215) (lf 1564735) (lf 1711436586065690684) (lf 12214632502)) (node (lf 18144022470673) (lf 1925339) (lf 3195179) (lf 17046683755)) (node (lf 10920940888539839889416) (lf 123710025195679) (lf 3408241) (lf 10920940888539839889416)) (node (lf 97318390276241) (lf 62129856897071) (lf 10603749406) (lf 97318390276241))) (node (node (lf 29139004465171) (lf 140200686117047) (lf 141304358969569) (lf 16644571200)) (node (lf 106113677910161) (lf 62128917192781) (lf 3522871) (lf 106113677910161)) (node (lf 1417379) (lf 1153045214564843680) (lf 3473789) (lf 1417379)) (node (lf 11363716796102272647188) (lf 1974385) (lf 12885426211) (lf 11363716796102272647188)))) (node (node (node (lf 1543577607) (lf 33539064504349) (lf 811091) (lf 11274838056)) (node (lf 10805764233) (lf 106115691421857) (lf 3252619) (lf 139652339056726)) (node (lf 55528894308389) (lf 52232641372183) (lf 3277145) (lf 55528894308389)) (node (lf 7449485359) (lf 136905372803303) (lf 9664495632) (lf 7449485359))) (node (node (lf 1122439) (lf 103916399665309) (lf 1761463) (lf 12080414772)) (node (lf 10478020867438799912972) (lf 12027664488512300269574) (lf 3522847) (lf 15435915366)) (node (lf 88858040197222780681601030) (lf 1826911) (lf 3408231) (lf 88858040197222780681601030)) (node (lf 62126769446953) (lf 62129722662989) (lf 126454307012636) (lf 62126769446953))) (node (node (lf 113811198713999) (lf 69823350956087) (lf 140754468831420) (lf 131953610063926)) (node (lf 53328528793617) (lf 5436465223) (lf 3178801) (lf 139654083887216)) (node (lf 92919941079177) (lf 140202833862815) (lf 3539313) (lf 92919941079177)) (node (lf 132503030833297) (lf 69826438291503) (lf 126454441230366) (lf 132503030833297))) (node (node (lf 30238650327047) (lf 105015911309471) (lf 141304358772929) (lf 15033172035)) (node (lf 15100813469) (lf 16174948559) (lf 3473729) (lf 15100813469)) (node (lf 1532079) (lf 13134604255219359170596) (lf 3383707) (lf 1532079)) (node (lf 1499191) (lf 13577312605488510992432) (lf 15033172003) (lf 1499191)))) (node (node (node (lf 10134560903) (lf 35738221977629) (lf 8389566565) (lf 126455112319016)) (node (lf 10738647176) (lf 869299194305052832) (lf 3416479) (lf 15772418144)) (node (lf 88255274378863047984037892) (lf 1794139) (lf 3408225) (lf 88255274378863047984037892)) (node (lf 7449468943) (lf 136904835915945) (lf 16644177936) (lf 7449468943))) (node (node (lf 1384585) (lf 139101174472885) (lf 8389615707) (lf 131953475846196)) (node (lf 1302559) (lf 118211393151111) (lf 3309861) (lf 138553901154406)) (node (lf 127005875314855) (lf 69825498701911) (lf 3178857) (lf 127005875314855)) (node (lf 91882494649641645491191824) (lf 68726792429645) (lf 138548935098396) (lf 91882494649641645491191824))) (node (node (lf 97316511015053) (lf 69823216705591) (lf 1720444884831944766) (lf 12885450816)) (node (lf 53330676293661) (lf 16040730831) (lf 3473717) (lf 53330676293661)) (node (lf 792726454291169416) (lf 6510338129) (lf 3252619) (lf 792726454291169416)) (node (lf 7084346957107568115856) (lf 140203907735783) (lf 138549069316126) (lf 7084346957107568115856))) (node (node (lf 10256777031044682629126) (lf 7084410014100092207262) (lf 141304224686273) (lf 16107044931)) (node (lf 15101075617) (lf 16175079633) (lf 3342663) (lf 15101075617)) (node (lf 3288703013) (lf 13208337187768711561254) (lf 3506559) (lf 3288703013)) (node (lf 1396149973036711958) (lf 141303419117745) (lf 15436374118) (lf 1396149973036711958)))) (node (node (node (lf 13356032135) (lf 68723839311901) (lf 2040039) (lf 16644374568)) (node (lf 10404369013426501148690) (lf 1153027620231053472) (lf 3211535) (lf 139653010145376)) (node (lf 98967590576290) (lf 1843419) (lf 3539297) (lf 98967590576290)) (node (lf 16040452263) (lf 16175145129) (lf 10469269532) (lf 16040452263))) (node (node (lf 10470162573) (lf 139100905971885) (lf 2072701) (lf 105565330604086)) (node (lf 105014166282391) (lf 127557309087880) (lf 3424553) (lf 2031723)) (node (lf 8486322024707295297670) (lf 69825498701855) (lf 3244399) (lf 8486322024707295297670)) (node (lf 106114751783057) (lf 138554371817644) (lf 92369580261406) (lf 106114751783057))) (node (node (lf 7674638256168252833928) (lf 69823216607263) (lf 141304359002361) (lf 126456722931776)) (node (lf 106113677910173) (lf 8781650092566125265038) (lf 3408183) (lf 106113677910173)) (node (lf 1044931881915941000) (lf 17248821471) (lf 3375485) (lf 1044931881915941000)) (node (lf 3691405331) (lf 132507191861423) (lf 12080021539) (lf 3691405331))) (node (node (lf 10671546503) (lf 1581121) (lf 141303419248833) (lf 123159664394326)) (node (lf 417827) (lf 6107619411) (lf 3293515) (lf 417827)) (node (lf 11879686309) (lf 1908841) (lf 9663963152) (lf 11879686309)) (node (lf 104465886920854) (lf 9445818464107209818288) (lf 2031779) (lf 104465886920854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5e064824d050d 0x97436cc43508ad 0x102e20584568db7 0x7aa291c5630a45) (w 0x15bc28146dd846a 0x1b7e2b784dc8a07 0x1582370c33f0db5 0x1b9628b86e38ac6)) (q (w 0x58c12d812303e9 0x123c25884c9022e 0x4243848d0912 0x1ba61e184548dcf) (w 0xb24020804b00b5 0x115c20681f68097 0xd341a382c88dd7 0x1cc0ed81f68ddb))) (q (q (w 0x1bc62b7856c8ddf 0x111422b86f38abe 0x1a37ac4350686 0xc4a37bc07900fe) (w 0x151a37cc3490562 0xfb422086fb8dc6 0x1bfe07280968dfb 0x98e131826902e9)) (q (w 0x199a134c36906e5 0x1c0634d85d501d2 0x1b3a381c56309d5 0x1c16219841d0736) (w 0x1c1e234845f0cd1 0x1c1c36a84750cd5 0x13ee2ae84fa8e0f 0x172a24fc2c1093e)))) (q (q (q (w 0x1452384c0f701c6 0x1052385c56d0ade 0x13522a8c49b0aa2 0xad401044d58ab2) (w 0x1b4c23186668043 0x10ca15ac7070da2 0x182c32887078742 0x146e28e851a8e1b)) (q (w 0xd72387c70309a5 0x93c22b47118a36 0x1c562b784e88e27 0x157a38bc0ed0b39) (w 0x1b7c27447198ade 0x1c761cd84328e37 0xa8203bc4a300ed 0x13740fa44a383a6))) (q (q (w 0x1074210868e8e3f 0x1c8e2b785448e43 0xb04265851309fd 0x9b414f472582c6) (w 0x1254266472781c6 0x10441b744cd82c6 0xd7438586da8e53 0x1cae06d85be8e17)) (q (w 0x1a396c56309a5 0x9040f5472f8bfe 0x1c5638a856c8483 0x1c3c14647318516) (w 0x18b407b86268e67 0x19fc07b86588e6b 0x3bc06d85ca8e6f 0x40c082815a8e73))))) (q (q (q (q (w 0x1cf62b7852c8e77 0x10ec22b473f8a42 0x132e26581628e83 0xd3e072834f06cd) (w 0x11542b6c7230ad9 0x1d0e07680988e47 0x21c03e85bd000d 0x1bdc2e445bd8106)) (q (w 0x1a2dec5bd0bda 0x57237bc08500f6 0xa1a3a2c39f03a6 0x13542b247478e36) (w 0x1d2e2ac85648e93 0x7923a4c7490889 0xcc048474d8e1e 0x1d4606a835c8e9f))) (q (q (w 0x11123a9c6f30885 0x7d426e856f0abe 0x7d226ec435049e 0x1d1c0fa4755849e) (w 0x1c0c2b04757849e 0x12f23acc2870e07 0x13b23adc4d30ac6 0x13723aec4bf0ab2)) (q (w 0x1d7e10c84dd8832 0x1d8622284990ad5 0x1064112874903c5 0xb0427d853c8e93) (w 0x156428244fb87a2 0x15cc2ac84e08a0b 0x1d8e22b81f509c3 0x426485570919)))) (q (q (q (w 0x1d9e11f81748ecb 0x1d9a25fc559097d 0x158422242318462 0x76c0f14767892e) (w 0x1dae0ed81f48ed3 0x124a3b6c10f06dd 0x43c0a24493892a 0x93c3b54495870e)) (q (w 0x1dc612787628edf 0x1d8a3b9c4350889 0x1dd621a833f04ba 0x11123bbc2610535) (w 0x1c3c14347798eb2 0xfe23bec1e50ef7 0xefc3bfc4010306 0xed4221478187f2))) (q (q (w 0xfa61f48442876b 0x1236247848d0001 0xfea247c49b0e3d 0xeac1fe449b877e) (w 0x130e24c84c28e3f 0x7d43c1c49909cd 0x136e24c84da8f0b 0x58a3b2c76502c5)) (q (w 0x10440fa44c98992 0x1e26204836a8f0f 0x5d227ec4fd0581 0x8bc0ba478b8452) (w 0x1c0c224423d847a 0x152e2a6854a8f1b 0x119436645198a32 0x11c4367446588be)))))) (q (q (q (q (q (w 0x1252232c4650daa 0x148c25e4495835e 0xfd424c854e8f1f 0x6140f5449989e6) (w 0x1e4e20684568f23 0x121e24484870001 0xa1a244c54d0981 0x9340fd44c1843e)) (q (w 0x1e5e0ed81f88f2b 0x1de23b0c76109e5 0x10d43ab824f080e 0x1e6e20684448f33) (w 0x125c269856103ca 0x184419b8622892f 0x1586050806489a7 0x1daa3cec56f0975))) (q (q (w 0x1dec0f1479f849a 0x1e861d684408ef7 0x2623d1c1db0ee9 0x6cc14447a5806e) (w 0x1ea60d6828c8f4f 0x90a3c5c2330f15 0x15b41f747ab830a 0x1c6c0fd47ad88a6)) (q (w 0x5123d8c28b0f5f 0x36c3d247b38986 0xd0c12984568f6b 0x1ee6208836c8f6f) (w 0x114a391c72307dd 0x27439247bb8786 0x15b41f9409b8136 0x1ef62ac85728adb)))) (q (q (q (w 0x110c3a5c74b0a49 0x8dc362878a8f7f 0x8ac11c81748f83 0x110c38c852c8457) (w 0x105c1b483ad06ea 0x1c6623e84328473 0xf361e683cf0e49 0x14c41f785590a91)) (q (w 0x8e22a4c3ad06ea 0x152211cc4350786 0x1b6a2a4c3690786 0x104c18847c38686) (w 0x104e271850703fa 0x138c22d840d03f9 0x14cc2ac854d0ae6 0x994115445b8a62))) (q (q (w 0x1dda283c29f0542 0x7340e081750456 0xd0c20947778a0e 0x7f2209c25d00e6) (w 0xdd427a841109ce 0xd0c3e1845b0af2 0x149222dc25d00e6 0xe6c35e44e78ab2)) (q (w 0x1f161d5844e8a4b 0x17023dec7bd0a61 0x98a376c6350dda 0x1f1e14d82a1039a) (w 0xd9a299c54d0a65 0x1e7429647c985e6 0x1e76022809a8a5b 0x175a3e5c3ad0885))))) (q (q (q (q (w 0x1f3634686d50686 0x1eaa293c54d0a4d 0x80e0f681eb0406 0xa7a2a6c20903d5) (w 0x7340ba47ab8332 0xa6c150826104ca 0x1f4613081748f9f 0x23e9c0a3040d)) (q (w 0xe404d44938926 0xe606380ab015e 0x2ae10482470535 0x116a3eac1b10b2d) (w 0x1cc2e9445b8786 0x94c37a47d78c9e 0x1f660b782428deb 0x11623edc2e106cd))) (q (q (w 0xf0c14487dd8e2a 0x1f861b483748fbf 0x1f7a3c8c79103d9 0x7fa3f1c34304a6) (w 0x16523f2c121048e 0x2623f3c1af035a 0x13d427947e986c6 0x1fae2bc828909e7)) (q (w 0xb7a3f6c2530511 0x46c0f647ef809a 0x14c62ac85308fe3 0x5d23f9c10303d9) (w 0x9123fac23b045a 0xa22122c16502de 0x1992144c3ad0f1a 0x1eda3c6c5890362)))) (q (q (q (w 0x1fae12984350fd6 0x1b62257c4f5095d 0x20404947538ea6 0x1ede21a87b68fef) (w 0x1fe6329821f0b49 0x1fee35b821f0b5d 0x1cc63db82530e61 0x1ff62eb80730ca5)) (q (w 0x4ea3ffc23703d5 0xea41f2413b820a 0x4e608281388753 0x4f209fc105027d) (w 0xe9c1de413d820a 0xefe1d383be877b 0x47208dc1030235 0x40c08f411d8206))) (q (q (w 0xf9623c871c823f 0xaba097c0fd025d 0xe941e942af8546 0xf561d283d487a7) (w 0x45a1e8c3a507a1 0x1cc3ca411781f6 0x15261c085488f2b 0xa2211cc3810471)) (q (w 0xe941e64289882e 0x1b9e07d86e6879b 0x2248c4910001 0x13140b140018916) (w 0x58e26381628917 0xb02262c4f90581 0x140416044c789fe 0xc6628883188583))))))) (q (q (q (q (q (q (w 0x105227cc5530829 0x15bc25444158aaa 0x13e62b184f88953 0x12b220ac5590829) (w 0x147418c44ad8a3a 0x129e27a84a68633 0x122a27ac55b0a75 0x156c262448b8ab6)) (q (w 0x12ce2ae84b2898b 0x58a000c55d0001 0x155c25a41638aba 0x13fe2ab850c896b) (w 0x1292280c5410a71 0x144c24844a58a26 0x131e28984c68923 0x1a286c5dd000d))) (q (q (w 0x17a400345118be6 0x147630180068a27 0x1a29cc607000d 0x1794003453b8bda) (w 0x154e2f080068a83 0xa0a2aac581000d 0xa0e12686ef0e36 0x155e087872903c5)) (q (w 0x156610b82190b6d 0x156e0f687910235 0x106c39685230aad 0x157636082c88aaf) (w 0x158e042807b0e5d 0x136c27387b903c5 0xeb4221856b0aca 0x15be20c810f070e)))) (q (q (q (w 0x1606126807303ed 0x7da2eec4170f95 0x9743e185790f06 0x11022f2c07303b6) (w 0x1f0c2f4c5710dc6 0x18c2394c3ad086a 0x19523dcc6370786 0x168a3e5c253049a)) (q (w 0x1ca2400c219043e 0x1e7405e4729882e 0x11e05e80470176 0x154a141c2170505) (w 0xdb23cec08500f6 0x78c20484d70a4e 0x43c20d83870ade 0x9ac14f4803875a))) (q (q (w 0x1cce39981e2900b 0xa6c0df81cb0fa1 0x99414f47d18542 0x15bc2068802900f) (w 0xdb420484408adf 0x200e20b85230dc6 0x113c0f481870779 0x72c0df81749013)) (q (w 0x203612382969017 0xda41e1812906e9 0x1d061998740901f 0xb0617182e70581) (w 0x1f82408c3af07d9 0x6bc14648138252 0x3f407d8144902b 0x2360468064902f))))) (q (q (q (q (w 0xdda40cc3870d51 0x20761b4881b8252 0x207e12e833f08b1 0x7e2410c40d03e9) (w 0xf0c1b94127824e 0xdb42f8482386d2 0x1baa412c0fb0202 0x147c28a87830de2)) (q (w 0x20a61d6836a904f 0x20ae15386710cf6 0xc4a416c4350bb9 0x10e4222435186a2) (w 0x118c22742138426 0x6dc24584ce905f 0x20c60c681f4836f 0x20ce07e80fb028d))) (q (q (w 0x56009801506ed 0x110a41ac36906d5 0x340a348378f12 0x8dc30187c09073) (w 0x20ee21e84548f83 0x118411f83bb089d 0xa2c3ae8148907b 0x1fc63c887f08ebb)) (q (w 0xa1a41fc4f3050d 0x1f74145484189da 0x21163de84589087 0x12b405e48479026) (w 0x7dc20687129093 0x522425c6df0de2 0x1bc422b452d8a5a 0x11043a5836a909b)))) (q (q (q (w 0x1572427c417076e 0x1d643b9485185de 0x1e0c29a4759849e 0x1de610f877890a7) (w 0xcce19d8333098d 0xdda42ac57908b1 0xe0c1b481290a5a 0x215e1d683f48a5b)) (q (w 0x21660e681c102e9 0x216e27486df03ed 0x212a28cc51906b9 0x212a42ec24d067e) (w 0xbf415f484b849e 0x212c274828a85fb 0x4a43d8485f849e 0x218e094875c90c3))) (q (q (w 0xfba3e2c2090f89 0x152c1b687e10286 0x219e170835c90cb 0x1e02434c43508a5) (w 0x8f40f5486b87b6 0x92c09581f4847b 0x21be09681f890db 0xb3e16882cf06e5)) (q (w 0xe6c438c47b0865 0x21d6020805e90e7 0xd3443bc2ed06cd 0xf0c21a86fc90f3) (w 0x21ee27c85708dfb 0x1eb61e184350f59 0x9ea43ec0330131 0x1c8a13cc27902de)))))) (q (q (q (q (q (w 0x143213dc3ad086a 0x201a391c07900fe 0x1f3c11687f510b2 0x201e04480928f9f) (w 0xd7243fc2090889 0x1d9c2b846e58dca 0x89436c8881886a 0x1f3e23b87ce9107)) (q (w 0x25a442c2eb07e9 0xae01580e100fe 0xcfc443c3c308b1 0x1ac04a488984a6) (w 0x223604380949117 0x2623a5c74b0891 0x20a200bc093002e 0xa5a414c369082e))) (q (q (w 0xa82073c0e71016 0x1ef422a488f81d2 0xda41c0836c9123 0x225617b83669127) (w 0x225e07e80ff03e9 0x115244cc2190add 0x15c42af828507d2 0x86427c855109d6)) (q (w 0x10d415382a503b6 0xf7422e43e9849e 0xf6c1a5845c87bb 0xd9c16c80c289f3) (w 0xb6607180928187 0x2522a8c0ed0125 0xa8c40d489b806e 0xd4c22e489d854e)))) (q (q (q (w 0xe54339445d87b6 0x1db6153876c913f 0x1d3a3d9c7b30a55 0x107433e48a181c2) (w 0x229642d82869147 0x1c4a453c1ad0515 0x10d443d88a9886a 0x22b63de83729157)) (q (w 0xa9c15183c30dd2 0x22c620f8672915f 0xa8c1e188ad0f75 0x19da456c435054e) (w 0x1cfc44e48b387ca 0xadc189482b9056 0x22d61c288ae856f 0xdca45bc4ad09c9))) (q (q (w 0x19f41e1824f108a 0x11d422f86770cae 0x22e615382a308e2 0x19c21f4c41907d1) (w 0x1d52457c8af0702 0x103445dc5350f06 0xa8c1e188b506f6 0x22d61278129054e)) (q (w 0x19dc30784171055 0xdfc1cd83a10ce2 0x1c1c307482b8cf6 0x22fe19b88a8917b) (w 0x93c33d84750cad 0xf0c3dd8459086a 0x210c32b48c1866e 0x57406280e30342))))) (q (q (q (q (w 0x4840f980970b8e 0xc441bd806b00e6 0x23042b985050a62 0xa9c15282a30786) (w 0x10640f241f3866e 0xbc048437b83b6 0x7da461c07f1183 0x26245bc0bb116e)) (q (w 0x1f403248c581ee 0x232633a82c8918f 0x56a15bc087056d 0x2322465c0970036) (w 0x2322466c34d068e 0x8741da48c985da 0x76c12781f6876b 0x23462198678919f))) (q (q (w 0x19e2469c8b50cad 0x23341b348d59146 0x195c20985c701d2 0x22f415188b50252) (w 0xdcc29984210cda 0xa9c15188d50786 0x23441bf86790c82 0x22cc33c88d1113e)) (q (w 0x22bc33b44138cf2 0x93c458867b086a 0x119c33e847d0cae 0x104c239864108f2) (w 0x20ac44f44138cf2 0x104c18f88c88b8f 0x1db620d876c8827 0x7ac33e823711a5)))) (q (q (q (w 0x148c3b68629083a 0x19c444e85c70a5e 0xe841ca860f0ce6 0x171e219837f0c82) (w 0xdfc1ca88ad0ce5 0x19f419b84750cf6 0x104c33785c708d2 0x183c01b81f28ce3)) (q (w 0x19cc45681f3870a 0x19ec19b8671083e 0x19bc23484750cfa 0x19c632085c70826) (w 0x107c33981f31171 0x19c42288485066e 0x171c209866f07ce 0x22e433941f38c82))) (q (q (w 0x12140f9837f072a 0x104c3378451066e 0x19c432085c707ce 0x1e0c42a41f39146) (w 0x19c603581f68b8f 0x7ce0f984210cd9 0xa9c15283371155 0x19040ed84130cde)) (q (w 0x108433688a30832 0x25401b855a854f 0x1414188806b0ce7 0x19f419b88a90ae6) (w 0xa8c1538629083a 0x19b4209866f054a 0x1c72151c6410842 0x7cc33b82a588e2)))))))) (q (q (q (q (q (q (q (w 0x195a151c2a30cf6 0x19dc1cd82a310e2 0xbbc20041f383e6 0xa9e15982be8547) (w 0x19e2200c0d7050d 0x39404941f383e6 0x108c33c44138102 0xdc04b450583e6)) (q (w 0x11ac179886a8c83 0x92403087648caf 0x19be0fa886d03f2 0x19de12b825b0e49) (w 0xdcc1bb8193025d 0x19ee17887ee825f 0x19f606c80d10af9 0xb22203c40703ed))) (q (q (w 0x89422242ed85da 0x49c08b476d886a 0x132424884b500ea 0x5f422444b58996) (w 0x1b8c396822303c6 0x1fbe21085ea82fb 0xa12415c41d0c09 0x107c2fa485589d2)) (q (w 0x21c61d0815c90d7 0x209244ec3ad06d9 0x105c1d688170f1e 0xe5c2ed85f1035e) (w 0xe6c2fc439786fe 0x209621185fc8f1f 0x1e3a44fc3c306e9 0x40407e83750786)))) (q (q (q (w 0x14c05e48a386fe 0x16ec2bf80730672 0x91c06280e301e6 0x178c11b82990542) (w 0x68419285ef104a 0x179c0d7878e80a7 0x12b40a3881700a6 0x3f427184e50912)) (q (w 0xdfc38385db01f6 0x1d5441540538866 0xa6a2bfc0ff01fa 0x15fc2f3823701c6) (w 0x225c03982470b76 0x3fc07e805303f2 0x17f43f788250bc6 0x17d41c085f080a7))) (q (q (w 0x11c42fc878f883e 0xdd2455c0530bfa 0xf0c19b8845908a 0x107c21085f50bd6) (w 0x17bc455810101fa 0x93c23885f9064a 0x20942f184750bce 0x14c2fe845f0c0a)) (q (w 0xe3c1cb85f880a7 0xe5e2708454871f 0x10cc30288a30be9 0x22ae39e841d083e) (w 0x22ac290889310d5 0x17c407d8417075a 0x22ae23e80530c02 0x22ae45583e50bf1))))) (q (q (q (q (w 0x179c412857f0bc5 0x228c415457f9156 0x21aa1c7c38f0bea 0x10cc23c85f90786) (w 0x181421a824f08aa 0x14cc2bc838f083a 0x179c2bf84e30f06 0x180441285e31156)) (q (w 0xcdc3dd438f80a6 0x107c30285f5086a 0x1484378857f883a 0x3ec20b83ad06da) (w 0x180421085eb0202 0x17c41c785ef00a6 0x40407e889e9057 0x114a435c60510d6))) (q (q (w 0x20aa44fc435066e 0xcdc3b8478f8f1e 0x3f420e8605086a 0x17ac41285e301fe) (w 0x18041c785ef0842 0x21cc2f3405380a6 0x14e3c785f900a6 0x126a1c7c0f70f49)) (q (w 0x17f22f5c46d07ae 0x3ec1b7405380a6 0x14c2ef84190202 0x17d420f85fc8ee3) (w 0x1e942ed478f8706 0x167c07687710f1e 0x177c10c82250bce 0x17c40f1852300a6)))) (q (q (q (w 0x177c20c80fb01fe 0x17e23b8c72d00a6 0x15fe23d85ef0afe 0x21aa151c3db0545) (w 0x17f43b8852f083a 0x178c3b785e68f1f 0x228c219842308f6 0x1074302841f0bea)) (q (w 0x177c07e878f0bf2 0x1dc429784df00a6 0x1c642bf45f58bfa 0x178c302876f0bce) (w 0xdfc2198423083a 0x137c2b885fd0bea 0x14c2ef80fd0ee2 0x15fc19286008aff))) (q (q (w 0x167e195859e8beb 0x15fc30084750865 0x78c10b859e8bf3 0x137c3b1872d080a) (w 0x181419b8755049e 0x3f4211841d0bc6 0x14c2ef80fb01fe 0x17d42f7857f0c02)) (q (w 0xe842bfc5f90bce 0x24407185e68b3f 0x1cc01182810b76 0x20cc40b81e300d6) (w 0x130c26d889703f2 0x3ec07f80fd0f06 0x178c1bf80530bbe 0x167c2ed857f0846)))))) (q (q (q (q (q (w 0x3fe295836e81fb 0xdfc08080fb01fa 0x14c2ef841b0afe 0x17f43f785fd0be2) (w 0x100c16b83a880a7 0xbec1b340fb87f6 0x82415040fd81ea 0x1ef43dd41018342)) (q (w 0xbee1c2880e85af 0xa0a2bfc3811045 0x143f842838192 0x16ee16286568b3f) (w 0x1de22edc4190ed9 0x105c41b45df81ae 0x179e1c188468bc7 0x220a2f7c3831025))) (q (q (w 0x106c1b745f18832 0x1d922fac369021e 0x6341008061002a 0x7e40a281e703c6) (w 0x1e0c26184db0ed6 0x636029812903b6 0x6340a2817903c5 0x4a40ed84c309b6)) (q (w 0x12f4291836e82f3 0xe0c08783690836 0x5e400481e6831b 0x7bc0f981db09b6) (w 0x6340a380ff81fe 0xda409483830836 0x5e62f783a5021e 0x17bc1d2841b01fd)))) (q (q (q (w 0xda40948383028e 0x63608a81e681ff 0x8061dd81cf0805 0x7e2201c78706e9) (w 0x1a3a25ec06d03be 0x17622fcc33f0672 0x17e62fc85c9066e 0x224a2fec2930e0d)) (q (w 0x1b2c35a83ad0e96 0x1b4420b839f0732 0x55404c85fd0d52 0x7ac08382370412) (w 0xa440a8809882ab 0xa4401b815c8523 0xb0c15c82fc8bfb 0x67c099832d0936))) (q (q (w 0x1b04397817500fa 0x3cc149801b0866 0x17f40a78099012a 0x8cc08181550522) (w 0x7ac11a8229046e 0x3542ce413383da 0x33c2bd414f8afa 0x1d7a0a7c14f0196)) (q (w 0x164c164415583b6 0x8a642d8284833f 0x7ea119c56d08b1 0x114a11ac25d00e6) (w 0xa12148c43b0682 0x26a149c56b09e6 0x14c01c409b80a6 0xbf602983cc8073))))) (q (q (q (q (w 0x21a0c053090d 0x14c249400180a6 0x10ee029848c879b 0x132a229c0530921) (w 0x14c023448780a6 0x123602984cc808f 0x122a248c0530991 0x14c0b1448b80a6)) (q (w 0x124e029872482c7 0x19ba0dbc053036d 0x14c33b449b80a6 0x14e02984b48993) (w 0xff40af83bb023d 0xc8442844b5873e 0x12d63658037096a 0x1b4425a83eb06b9))) (q (q (w 0x68436c83c101a2 0xfae19f825308b2 0x12d6211841f0c91 0x1ad2265c32b0b5d) (w 0x1b2a266c7df0732 0x252266c4cd073e 0x3443be456d8dee 0xcfc22b84050f26)) (q (w 0x1cec2b6457b84a6 0x15b41f584cc8adb 0xa1c278851b03c2 0xfae129833f01a2) (w 0x56c0ab81a10999 0xfac328876f0242 0x13a436f8107067e 0xdc0688253050e)))) (q (q (q (w 0xfac26a81e287d7 0xcfc3c98457080a 0x94c068884104a6 0x187c08786a887d7) (w 0xa1c275872d03c6 0x10143c980d107d6 0xfae129833f08ae 0x64c266c453090d)) (q (w 0x212c3b7806100de 0x1be36f83a5067e 0x1bc26ac4230ca5 0x94c22c86ab0226) (w 0x143a037c00d067e 0x15b618a838d0a02 0xb9c18a84ff09f9 0x17f644484b48b27))) (q (q (w 0x1806238839d0865 0x17f62fe86150d4e 0x18e03080630175 0x122c08981090bf9) (w 0x65c22b843d074a 0x94c22c80d1017a 0xba402445fd867e 0x4421d84a109fa)) (q (w 0x17f428483150622 0x2f40cb82d506ba 0x341d2840b10ba 0x1bc06880630a06) (w 0x10f422c87410952 0x94c19f86d908ae 0x4241c6812e8023 0xe9424883d10226))))))) (q (q (q (q (q (q (w 0xe240a4406f8a7e 0x14dc258812f822e 0x43c1c5836a832f 0x63c0c9819705ab) (w 0xa40378161079e 0xb0427e82cb05d2 0x14dc24e83a505a2 0x114c1e684b906ba)) (q (w 0x160418580710876 0x10143a084590f26 0x18c22b843d0812 0x34129833f01a2) (w 0x4ba037c509062a 0x5841e7818f05aa 0x4242b68014825f 0x4bc24883d10226))) (q (q (w 0x143c27f84b30a02 0x131416583150a16 0x3c1ae82d10b26 0x13d41a080710026) (w 0x10141d2801100de 0x18c39e800d0812 0x1d0425486df01a2 0xcfc22b843d08b2)) (q (w 0x12fc28d850504a6 0x13ac27684f10a46 0x94c068828709d2 0x3443bd83eb0af6) (w 0xcfc22b84050f26 0x43c308400f84a6 0xdc0af40118d02 0x20fc2bc40638742)))) (q (q (q (w 0x344129800f00df 0x61c0bf83fc801f 0xf0c1c0884480e3 0xd0424e412f86d2) (w 0x45c22984b682c3 0x63e19b8458822f 0x65e20e841f0d71 0xdd2160c6970591)) (q (w 0xb2e39e81f90822 0xf3c12d83970ed5 0x43c0f342d18256 0x794006811685ab) (w 0x60c14e411783c6 0xcc427e41898312 0x1c6c36b429d866a 0x113a1a0c24d03ee))) (q (q (w 0x107c360436b874e 0xe2e03d80928713 0x1daa1c6c4230c99 0x10d437443978252) (w 0x9ee1e1827a874f 0xf4607b82bd0131 0x5e21f5c41d0d81 0xdb224ec4bb0e7a)) (q (w 0x152436244a18f66 0x12a623d84750d7a 0x5c436287c106d5 0x1524292843282e3) (w 0xfac36484a902e2 0x186c211864d0252 0x5c636086a50342 0x512254c4230d81))))) (q (q (q (q (w 0x193409484b1893a 0x5c431a810f0952 0x186c35283830342 0x12a623a870682e3) (w 0x12ce0b886c50d82 0x4ca25bc3810d49 0x1c1c360438f871e 0xeb435244b982e2)) (q (w 0x11f416082eb0dfa 0xb140e8819f0d82 0x1af41f586c9058e 0x12e4259817103a6) (w 0x18d423e8132833f 0x67a0e8c4190d82 0x7440e986bd096e 0x5c60b884b30972))) (q (q (w 0x76c0a5875b03c5 0x16c20a5c41b021e 0x1ac20cfc6c50656 0x2620b8c1710712) (w 0xb0601981d181e6 0x217a162c07d0129 0x12ce19b807301a2 0x12de378879303e9)) (q (w 0x67e10c8217033d 0xa1200ec01d0571 0xe0413d44b98e1e 0x112c059824284f7) (w 0x7b40a8809903d6 0x10cc0b8817302d6 0x10d420c844482a3 0x1a5c1e1818e82e7)))) (q (q (q (w 0x1b1423884730d7a 0x13ac37886e302e6 0x18d40cf828509d2 0x1a1c326824f02a2) (w 0x198c0d084210846 0x10cc0b883890d62 0x54636083eb0d92 0xe0c094810f0961)) (q (w 0x18d408d81ec82e3 0x1ac40d086a502e2 0xe3430d816b0712 0x13da0a8c15102d7) (w 0x1b020b9c2af079a 0x403b415182a2 0xa60b080288003 0x1b040a883a102d5))) (q (q (w 0x546246854280ef 0x58636f81af10a9 0x43c449873f02f1 0x1a940b5c419075a) (w 0xcb20c7c61b0c6a 0x63c32642af8dba 0x16c407687a50846 0x1b8c15786350bb6)) (q (w 0x1084343889f0ae2 0xf0c23a86c5058e 0x11f434b841f0d62 0x11a4364847b0d7a) (w 0x7ac31a418f8866 0x13cc1438209033e 0x11642d8857901ae 0x108c326824f0656)))))) (q (q (q (q (q (w 0x1ac41e1818f0cc6 0xcdc23886bd083e 0x117c36484210d0e 0x67e21984730d2e) (w 0xcb42ad80b30f49 0xd540cf82c703d6 0x78c0838158855f 0x48409484db0c36)) (q (w 0x22a40ed81550af2 0xe3410c841900ee 0x198c2108687066e 0x1ac40cf86c5031e) (w 0x18d420e86c9083e 0x18408b42af855e 0x76c1cb81e503ee 0x1dbc1da85dd025a))) (q (q (w 0x1e0c21a84190432 0x15c4371857909b6 0x1a92030c24f074e 0x153431a41178bba) (w 0x1ac4211864d00c2 0x1af423386c9083e 0x1b14157869708f2 0x10cc0c78663033e)) (q (w 0x15c437181170cea 0x1ac4326824f074e 0x63c331841f0846 0x1b2421a84790d7a) (w 0x10cc157869708ce 0x149208bc19f0d8a 0x78c268873d05f6 0x45c383861b021e)))) (q (q (q (w 0x1934352841b03b6 0x1ac420e84230d92 0x8dc1048635083e 0x21920c7c47506d6) (w 0x15942b3873d09ce 0x186a0cfc3690abe 0x149408b42af8742 0x14c42f782ae858f)) (q (w 0xb1c1e187bb0ae6 0x107c3588117066e 0x108434384230c9a 0x1b1420e86c9086a) (w 0x223c2e8436b831e 0x1dc11c845b0412 0x4a4383861a80ef 0xdac34b82c700ee))) (q (q (w 0x1b24358864d0d0e 0x107c21884230842 0x1b1408b837f083a 0x1d8a03bc6a5031e) (w 0xa5c24382470666 0x1ba20c7c2090422 0x15d42ee83ef0502 0x1cf429986e30a8a)) (q (w 0x10d41e183ad0a5e 0xabe15781168503 0xcce1d883af0925 0xa121b5c0830125) (w 0x1b1440484f30412 0xbec13d86350a6a 0x1ac4326824f02e2 0x45c20f84310846))))) (q (q (q (q (w 0x198c16381af07ce 0x107436482af00ee 0x106c0f140778d4a 0x93c4314117821e) (w 0xa4e14985dc855f 0xb1e1d387150509 0x10641b4810f1139 0x22e04585608713)) (q (w 0xdd21c6c4350f75 0xf0c3dd83b58812 0xfae03a843a879b 0x6460c8819506e9) (w 0xa143b5814303c5 0x10c6279878309b6 0xa5a21dc0d9114d 0x1dc360445b81c6))) (q (q (w 0x131c085848680ef 0x50e0a187e088bf 0x20e2234c02f0a39 0x42437340098012) (w 0x1672246c10f03b6 0x4a41bc44b181ca 0x12fe042851c86f3 0x12a0bac07702e9)) (q (w 0x1dc131404b80ee 0x131603b878a84c7 0x1e02115c0770455 0x1dc28344ed80ee) (w 0x13de03b87c689eb 0x8c2280c0770fe9 0x1dc3e8423180ee 0x142603b880a8a0f)))) (q (q (q (w 0x8f2164c0770591 0x1dc42c423d80ee 0x143e03b87ce8a17 0x39a292c0770eed) (w 0x1dc17640e780ee 0x1de03b85ea85db 0x121a29bc0790a39 0x38c38b453f8496)) (q (w 0x9d613a83dc8a87 0x16821eec36906d9 0x12c42d54567843e 0x1cac2d044b18e72) (w 0x7541cf815c8adb 0x6f40e481748af7 0x9cc13781748b03 0x9ce25f865284df))) (q (q (w 0x85610a811303c5 0x996132826102e9 0x24a25fc0e50b99 0x32c2ea459381de) (w 0x7ac11882028b63 0x174637d85dc8407 0x1cba01ac0350af5 0x15722bdc07900fe)) (q (w 0x15721a2c34b068a 0xf7c1ff45dd869a 0x17f628183108bd7 0x10ca302c0790a81) (w 0x18d61ce861b88f2 0x1472326c7890f41 0x13cc2a74657805a 0x198e0d987e28a9f))))))))) (q (q (q (q (q (q (q (q (w 0x20ea0bbc17707dd 0x19be21e81dd10f6 0xf1e1e3812b06e9 0xdba33ac0790aa5) (w 0x69414546778812 0x1a5e20e86ce8d0f 0xdf229bc07f0a6d 0x1fc30246a58782)) (q (w 0x1fc03c85388c0b 0x1af60cc813e8d63 0xfca360c15f02b6 0x22fa362c2e10342) (w 0xa82364c7730de6 0x1a9236ec0ed0456 0xbac1f946a58552 0x3640d9828a8dcf))) (q (q (w 0x14fe124853e8def 0x1b4a37dc253110d 0x1fc28947178852 0x1cf407f472580f2) (w 0x1236086848c8e57 0x14ac29084c30e55 0x14ae1b4810f06da 0x18da1bec3d906f9)) (q (w 0x1cae31683d987ca 0x1cba33bc67708ad 0xdc39d4739805e 0x1cf437883cc8e77) (w 0x2bc01d80388e7f 0x2be1a680c28073 0x5d2061c2b306f9 0xe0c1ee427184e2)))) (q (q (q (w 0xf761ef83f886fb 0x1d5c14387150f25 0x1bc438943f9849e 0x1d2e211864e8e2b) (w 0x221a3adc6df0ddd 0x78a3afc39709c2 0x20430247638212 0x30e1c880c28c0b)) (q (w 0x6322fac3830be9 0xe04140418d8836 0xa628280288503 0x8521c4c3810711) (w 0x105c3d042158836 0x5f620c817c8ecb 0x80a199c3a30665 0xe0c29542038fe6))) (q (q (w 0x19be12b866e8a57 0x67a07fc10f01fd 0x31c023419f870a 0x14ae20d852a808f) (w 0x262232c4650e09 0x10443c2476d81d6 0xf0c44388450af2 0x36c30280968ee3)) (q (w 0x1bee1a186fa8eef 0x3fa3bcc6ef09c2 0x19aa3c0c73d0912 0xde23c2c41d0e32) (w 0x137c29781f90616 0xc2c1bb47878252 0x137c29781fb06ef 0x1e2e27086ee8f13))))) (q (q (q (q (w 0x17723bcc24f0ef1 0xbc15f4347868e 0xd4c1f0867a8bbb 0x19ee1c2814487c3) (w 0x21da0a8c15107a9 0xc2c2bf43d58696 0x15cc3c18531119e 0x214c467478f8af2)) (q (w 0x221c183830906e6 0xda41e183810f1e 0x1b7c25b478f849e 0xd961b28098896f) (w 0x21b23c9c3b50dd1 0xf3e12783cf0b8e 0x15722e3c07f0ce9 0x86c24346758642))) (q (q (w 0x884243420b8416 0x106c16a420f841e 0x43c084805285ab 0x14e0f781f303b6) (w 0x1daa084c3210591 0x160a3d0c25b0246 0xd023d9c1af0366 0x1d40934341842e)) (q (w 0x19c0348452824f 0x12e408b420f841e 0x1f060ed81168973 0x137c054872d05a9) (w 0x1a40c640a9916e 0x122429980fe831b 0xdc3a240ff89c6 0x1f1e071850e8e8b)))) (q (q (q (w 0x9f60b2816904f9 0x1f3e31f82170b49 0x9de0b2816904ed 0x76c29587c5022d) (w 0x140428585ea8fa3 0xd4c13a422d845a 0xd4e136845c84eb 0x9c2285c1c10a01)) (q (w 0xa2a138c45d04ea 0x5d20d1c2510346 0x6241de41c38386 0x946094873e8313) (w 0x14fa13ac7f70b95 0x117614682870356 0xaae1e282ab04d1 0x1174105824b0d0d))) (q (q (w 0x2521e2c4c70417 0x1b41f545eb8e4a 0xa9e17882a687d7 0xc36207830d06e5) (w 0x124422983eb10dd 0x221a207c2490a7e 0x1cf4378857f060e 0x11c423b86668d0f)) (q (w 0xb5410781168fbf 0x85c06b877a85ab 0x122e24584ce8fdf 0x45a267c44b03d5) (w 0x35c10b828d0e1e 0x188c127860a8e1f 0x10f412b84568fe3 0xcf619e835c88af)))))) (q (q (q (q (q (w 0x1fd634e84790d99 0x136c405c56b0ee5 0x6760ce87aa901f 0x20d21f8c54f07e1) (w 0x1014224454f8a46 0x73c02f4447888e 0x14fc114405f85f2 0x14c40a1836c8453)) (q (w 0x1eb42b885730a46 0x105c1b4838d0786 0xcc2c24143875a 0x15f403c85548893) (w 0x26404980170066 0x15f611d82628aab 0xa4a3b1c2230ec5 0x2042149c24f086a))) (q (q (w 0x213427447ab85ce 0x204e10b800e9023 0xb1a40bc219001d 0x203c08b4823835e) (w 0x203e0ed841b0432 0x564360803103b1 0x414081800302ce 0x108c2a0410582da)) (q (w 0x180a0acc003000a 0x1cec238850d101e 0xe6c00180050e3a 0x154c289860702b2) (w 0x107400280030fe6 0x4120b3c5f30bfe 0x5640f783710742 0x1e4a082c1670bfe)))) (q (q (q (w 0x138c3c185330af2 0x14340948397070a 0xf0c0ac824f020a 0xc3f985530a26) (w 0x17fc0b385fb000a 0x59e10c8284820b 0x17fc082841d0a71 0x1cea082c003000a)) (q (w 0x107c2fb416d8742 0x4162ff810503b3 0x124a289c1ed0bc1 0x5ac2f942d385a6) (w 0x14001816d0a1a 0x14e608288730bf6 0x14443c3872d0fa1 0x180c23a84210bda))) (q (q (w 0x17ec1e183850a72 0x181c0b6850d10e6 0x4140ed8003000a 0x50a082c5ff083a) (w 0x148c2fa416d8706 0x140ac872e8a1b 0x40c28981050006 0x416112856e8207)) (q (w 0x7620acc48b0369 0x1e0426b41b58206 0x11f438341d989a2 0x144612e875e8917) (w 0xf0c21a85d107dd 0x1cba289c3ad0702 0xe0018005036a 0x8644524005800e))))) (q (q (q (q (w 0xe1412841b583b6 0x14cc2bc83cc8a73 0x1cc22a0c4e30f06 0x21429d45d1819a) (w 0x1b8c223453b80f6 0x1c0c40a45f389d6 0x1e6c08b45f7888e 0x1ea22fdc72d0dc6)) (q (w 0x33414645ff81b2 0x133c3834603835a 0x6c09f44cf8ab6 0x90c07c803502de) (w 0xd8c05986b1090a 0x7ac3d2889b071e 0xe8420f84330846 0x18f4267855b0232))) (q (q (w 0x5fc0c380fa806b 0xda425040fb82ca 0xd4369417f8252 0x90e0948796806b) (w 0x4720dfc1bf0455 0x6bc33d411d83c2 0x106410c877a8457 0x3943588092871f)) (q (w 0x133e21186548943 0x164a0b3c1af02cd 0x13442dc86df0ce2 0x1f2c1c787690192) (w 0x19540ed84190432 0xa840c2811e8c0f 0x1e1423e80f702a6 0x108c30341538cd6)))) (q (q (q (w 0x12842ec83250daa 0x54e0f0810702a6 0x19543e581db071d 0x1a7c2ec80d10846) (w 0x1cc1a085b88943 0x19540ed87210656 0x128436a84230bb2 0x2620a9c153020e)) (q (w 0x47a1a0c15d052a 0xd0400d813f02ca 0x108c20f83a10866 0x54c33581e1012a) (w 0x47401b86d3023a 0xdc358809482a7 0xd601a811d02a6 0x54e10f80d30519))) (q (q (w 0x226c0ad801b0d81 0x41c0f78371006e 0x188c1ce84190ed2 0x1ab40ed8219022e) (w 0x7c15f411789b6 0xdc1fb815b0d82 0x108c1ce843300c6 0xd060cb8371006a)) (q (w 0x45c1fbc53502f1 0x195435681ed0c7a 0x119423d84230cd6 0x65c01a83e70e0a) (w 0x45e36983410c46 0x65e10f84190eb1 0x107434f83250da9 0xf0c0d988428683))))))) (q (q (q (q (q (q (w 0x107c1f286b70d9a 0x19a43e68599049e 0x31407b80e501ea 0xd541a08325083a) (w 0x1c721f2c0930602 0xc941aa86cd0fea 0x6bc25c86aa88cb 0x195c04c44a183b6)) (q (w 0x1de42eb807901ca 0xd541a0846507ca 0xf96192841f0d6e 0xc941f284210d19) (w 0x18842ac84a087cb 0x93c1f2832708ca 0x135419283550682 0xd8c3834341864a))) (q (q (w 0x156c31d43638f4a 0xd0619283630682 0xd0433483d10e31 0x3344534341864a) (w 0xb0e161832c87a3 0xb1a196c2f10b09 0x2ac13d42c7849e 0x1bcc1d340ab8a26)) (q (w 0xa7c10482470886 0xeb405581a10542 0x22a2055c435082e 0x17ba1f2c8011102) (w 0x17cc0a944439122 0x1b6c379876488cb 0x108431544a1886a 0x156620688a48973)))) (q (q (q (w 0x1caa303c41d0c79 0x18da0a1c3550286 0x50c30486350e52 0x1bb4312841f0c62) (w 0xdfc19284230c76 0x10cc303832f0c5e 0xd24164414386be 0x50e0a1862b0636)) (q (w 0xc6e312879d0b25 0x18c21afc4230c49 0x6b42e84593883e 0x20040d984648ba3) (w 0x3d407785850b46 0x18bc1d683550e6a 0x195c3ed86fc8caf 0xd041d684170286))) (q (q (w 0x10cc1bf86370c5e 0x107c318841d0c7a 0x154e03e85528caf 0xf6632b83e707b1) (w 0x15fa2a9c0870aa5 0xaa431886578502 0xc4e2a983130856 0x17042c288010cc5)) (q (w 0x1bfc06280f501de 0xc6c4004553812e 0x18243d982fb0a26 0x18c41408033006e) (w 0x11f431384730c76 0x11e431b84670c7a 0x21c218dc62f07b2 0x4a413d86090342))))) (q (q (q (q (w 0x154c3ce8625049e 0xa043f081210636 0x18ac31887b90702 0x189c239863b0626) (w 0x50c23c863708fa 0xf64233863d0c5e 0x209c1ae4143883e 0xa06224809884f7)) (q (w 0x5740ad81c7023d 0x4bc2e3812101f2 0x1894313832b049e 0x1e9421183a108ea) (w 0x18c40a18707006e 0x18ec20e863d083e 0xc4e04d80ba838f 0x12bc09282e705c6))) (q (q (w 0x15e409782330436 0x170437d82530fc6 0x31407580e10b46 0x18cc31480330132) (w 0x6bc1e183370702 0x170404086248637 0xbac1198253049e 0xe04035831b0b0a)) (q (w 0x8ce0d783c3066e 0x31401182af06bd 0x6bc1198093012a 0x50c31684750c4e) (w 0x8ce20e863d0702 0x2642e080e30c4d 0x179c15e825d049e 0x8cc21184330c4a)))) (q (q (q (w 0xf0c0a1862d066e 0x226a119c41d0c7a 0xcdc1198609038e 0x18b431d841d0c7a) (w 0x110a0e3c5930286 0x14d43c181291042 0x42c1b742338bde 0x1eec14884050992)) (q (w 0x14cc16687ab0aea 0x4bc08485210a8a 0x18bc128836905f6 0x18dc3dc8129066e) (w 0x1c74312862b06fe 0x11d421184210866 0x107431e86330c52 0x18ec192862d0c12))) (q (q (w 0x1dc2085c41f0c62 0x9461c2824f0252 0xd7a0e3c1c70c5d 0x107c318833704a2) (w 0x189c31d83250c5a 0x107431e86090216 0x18ec15286370972 0x42c300863a8217)) (q (w 0x42c0e386368217 0x100a085c4210c56 0x47a0e3c7830a62 0x1d943174291838a) (w 0xd74157c5170dc6 0x314079858505d6 0xaba18dc10b086a 0x1702157c10b086a)))))) (q (q (q (q (q (w 0xbac1ae80cf0b8e 0xc6c04982af0502 0x18dc210862b066e 0xe0441a428190e6) (w 0xc6e20e8638855f 0xdbe07688050db9 0x11542bc81c70ae5 0x18f41408638838f)) (q (w 0x6fc28342818636 0x50c31641bf89ea 0xbb2140c6390502 0xcfc38543d9863e) (w 0xf661ec862c8807 0xd7a221c24f08a9 0x1454378810b117e 0x18ac19b835d06bf))) (q (q (w 0xc8c2d144c98842 0xc6c31e84c901ae 0x189c31c83d905c2 0xd7c303431b8502) (w 0x18e41ec82810c4e 0xd7419b860686bf 0x189c17080d906be 0xcb431c83d90502)) (q (w 0x18e425c831b0592 0x18f445f86248637 0xcb6085841d0846 0x21ba1afc2eb0ea1) (w 0xaa41b94015802a 0x574148815a86e7 0xf6621086388523 0x121a25cc54f0a8d)))) (q (q (q (w 0x1f941e641938326 0x93c21d43cd910e 0x17407580408877 0x1b8c2f1405b80b6) (w 0x12e41f744c98a46 0x230225cc3c30702 0x1f9c3c644f5810e 0x163406685ca8a0f)) (q (w 0x153e18f82c88a27 0x21a22a9c1ad02a5 0x15720cac6d9032a 0x28c060455d863e) (w 0xd4e23683528183 0x182044c0890a75 0x10643b1406187d2 0x8b623b822c87d3))) (q (q (w 0x5fa29dc4170bf5 0x87c232417f8706 0xe6063803888cb 0x11fc063c0f71129) (w 0x17060b287d88b27 0x1ab21a7c46b069d 0x171e35c86230bea 0x1e922f1c0e30131)) (q (w 0x10d43b245e781da 0x181e41881448bf7 0x18a608781d90ed1 0x8ca05fc0bf04f1) (w 0xf402f46318786 0x5140d88028807b 0x21b42074029828e 0x9ce03d827280bf))))) (q (q (q (q (w 0x3e417c81d507f9 0xefc16185370752 0x170408c86730f4a 0xe7420e81eb03da) (w 0xea620f83410266 0x1c1c207c41d0909 0xd0409983a90b83 0x9ce13986528753)) (q (w 0x156c319c3a90da1 0x167c00b851c8c6f 0x13a42a686d68a3b 0x18ee12681fb0dbe) (w 0x4a435b841f0da1 0x14dc2eb806b0c76 0x9cc05386330c42 0x1a741a086d08c67))) (q (q (w 0x14763d2851c8c77 0x25444d859f08d1 0x1ec2139c27308d3 0x3ac0948599035a) (w 0x18cc20f85b70d6e 0x314334824d0da2 0x1474234806b0bae 0x18da139c62104e6)) (q (w 0x11a404782730e86 0x2cc0f542738a3a 0x147413986d10752 0x1baa139c4690a6e) (w 0x17cc14643a984ba 0x69e0d3821d0772 0x6521a7c2f7069d 0x6cc0a94469866e)))) (q (q (q (w 0x14de079874e8a3b 0x77610681dd1149 0x13b20e1c1cf0385 0x13cc21d41cf85b6) (w 0x1db42d144ed8af2 0x13b627688be8b3f 0x13b42c284490b3d 0x189c08584230c4a)) (q (w 0x18f40a1862d0502 0x11261ec862b083a 0x110416d85810e3d 0x10d415f82c9040e) (w 0xc8c05980b10dc6 0x18f405f84170636 0x1e9444d862f0ae2 0x1704211832d083a))) (q (q (w 0x112430480370742 0x50c316843f0bc2 0x18ac14086270216 0x100205fc5a307b2) (w 0x18f427982db849e 0x108c20e85790c4a 0x87c1ec862b065a 0x42c05f82810c4e)) (q (w 0x56205fc1430c5a 0x42e1f683f302f6 0x39a05fc0bf0c71 0x4ca051c0b50146) (w 0x39e25180b581ee 0x131405a819d0e89 0x4ca05ac5ed01ce 0x181a05ac0b508fe)))))))) (q (q (q (q (q (q (q (w 0x39e09187830986 0x2fa0a1c22d089d 0x3842c54159898a 0x1ac37b85f90c82) (w 0x103423981f70cfe 0xe9c37488870d1a 0x114427784e30aea 0x1b1415f419d849e)) (q (w 0x15fc09082a902ba 0x674299854b06ea 0x184401b87070742 0xe041e1824f0466) (w 0x98c060419d86d2 0x1b3a060c5090396 0x21cc2e941cb90e6 0x8ce2ad80be845b))) (q (q (w 0xa6412380ff0ed5 0x18a40b882090342 0x1874359841b0252 0x10cc38383950d4e) (w 0xedc0c7426390e6 0x18a416881a102f6 0x76c0b881290a56 0x1aca0c7c419086a)) (q (w 0x16cc076818f083e 0x1aec282810f0e92 0x10d423e869903b6 0x193c13184750d9a) (w 0x9742f8428190e6 0x3b411685b3067e 0x1b3423e869901c6 0x10740e5826308ea)))) (q (q (q (w 0x1e9430e426390e6 0x98c20e81cb0502 0x21cc35388730c9e 0xa0603c800484c7) (w 0x1e942ad42d19186 0x11d4404431b817e 0x98c18d4237846e 0x89c2038444865b)) (q (w 0xcfc21a8505008e 0x1e0c20182e904ba 0x15c43718579095e 0x108434440478dc2) (w 0x8b42d980470fae 0x38c07686990b2a 0xcb406280f701e6 0x98c05f82370d9a))) (q (q (w 0x72c43986bb0c9e 0x1ec0024047883a 0x11a042c08500f7 0x10d43a940478846) (w 0x236050808c8397 0x24a050c0470d95 0x70414c40898112 0x89e1f8828c8383)) (q (w 0x200a116c3410d39 0x107432a4237821e 0x5c03d4263866e 0x1ee0758093002f) (w 0x105c29186e30c99 0x8641bd432d875a 0x77612481dc86eb 0x21bdc2810125))))) (q (q (q (q (w 0x1fbc3be800d00ce 0x1d400684528003 0x78c0f282150a7e 0x136c3b581f9097a) (w 0x76c0f781f30f06 0x93c1258150801b 0x202c0ed843082a3 0xb521cac4190432)) (q (w 0x1e0c26d80e7024e 0x43c0ed81ef03e6 0xb56041835081cf 0x13221a8c2b307c1) (w 0x93c1ca43d9875a 0x384015837a872b 0xdb4173845e8057 0xccc202840907ea))) (q (q (w 0x152c3a0871308ae 0xf2c1e486f10a46 0x13a427584ef074a 0x7bc0f9828b1086) (w 0x1882145c24f035e 0x16a2199c60d0ace 0x1021bdc659043e 0x10602e80590302)) (q (w 0x20b202cc24d0369 0x6d61c681818de6 0xf2623e80f70155 0x1df21e5c1b30fd9) (w 0xaba1f0c1db049e 0xeb41c685710a46 0x41c0d0806287db 0x148c2a5889307de)))) (q (q (q (w 0xfbe1c085710aea 0x56c0d081210a91 0xfc601b83a100c6 0x188a115c1290455) (w 0xf542a743f5883a 0x153a203c46707ab 0x11f4074840990f2 0x1874394861481d3)) (q (w 0x182c07485bf10e6 0x188c19286210846 0x108430880f7080e 0x7ae0f580be81d3) (w 0x17ea203c3811051 0x188c1e1889f0de6 0x18542108611083a 0x3a4309841f0c2e))) (q (q (w 0xd7a218c8730c3a 0x16fc2c1825d104e 0x25407180f300d6 0x10cc19b82bd0132) (w 0x21cc30e832b0b42 0x108c30584210c22 0x188423a80e90c26 0x153a074c3f50862)) (q (w 0x153a1b3c3670696 0xb52179c36705e6 0x142c14d42d58562 0xc8c164429f853e) (w 0xec40bb836c86cf 0x10c620c849682ef 0xfd2220c2190d91 0x18342df8233102e)))))) (q (q (q (q (q (w 0x1c8c049444981d2 0x29c05b856d08bf 0x182a053c6210892 0x188c26983e50846) (w 0x8cc0f08419083a 0x176a1f2c0e90c1a 0xf92224c38d0de6 0x29e3108421014e)) (q (w 0x2fa1f2c5bd0125 0x7a405f41198232 0x7b60f680be83d3 0x47a117c22f017d) (w 0x8fc05f411f83c2 0x11ce3c880be847f 0x912118c231017d 0x1ffc05f424583c2))) (q (q (w 0x128e41e80be892f 0x2fa11ec23d017d 0x4cc05f44c58ce6 0x90612080be8267) (w 0x2fa101c203017d 0x78414844c98a9a 0x9ce13980be83c3 0x16205ac0b5017d)) (q (w 0x95c246405980e6 0x9fc39b8088817f 0xa4628e85968113 0x7a20a9c4eb02a5) (w 0xc74052422f845e 0xc7619b873e814b 0x1e62246c6e50bb5 0x1f437c44ed8252)))) (q (q (q (w 0x1992277c31f0592 0x108435a40a18142 0x40c00345098856 0x13bc1a48509056e) (w 0x24a003c31f0592 0x974097410385a2 0x85c4524349867e 0x11c434444ef83b6)) (q (w 0x443da85a88a13 0x22943bd812d0002 0x107c341866d0eae 0x3c2e4824f03b6) (w 0x2282000c6810836 0x406c858b0b7a 0x1074347800f0b92 0x3e12786308003))) (q (q (w 0x190a008c12902a9 0x11b40e041558846 0xa7c2be84f68383 0xca4346450b88ee) (w 0xca610b82190b52 0xca40ecc1d90f81 0x107c341861102aa 0xca634583630d02)) (q (w 0x1a2c19483630465 0x6060c083a68653 0x2ac34480b50465 0x1a0c34084970d1a) (w 0x5c2055c47d083e 0x106c30886290202 0x1a241e483408203 0x1a0c05581010c6a))))) (q (q (q (q (w 0x11f439b8681083e 0xca432c80890c86 0x1a2c390868b06aa 0x103445d83b48113) (w 0xed2055c24f038e 0x40627181c70a66 0xca6127876f0786 0x157c2de86f10dc1)) (q (w 0x19fc2648773098a 0xed60448681082e 0x19fc1da82190001 0x1c8432c868b0112) (w 0x112c0f540018d16 0x1a3c0ce8680876b 0x1a34300841d0d12 0x1a2c20f86830002))) (q (q (w 0x634581550cb2 0x1a220cec68b0952 0x17c420180b505d6 0x67434640b584ba) (w 0x162c2e485f9016a 0x3b407980e30b52 0x107432187a5018a 0x1a2c00084230e42)) (q (w 0x1a02000c0890cfe 0x1a0c24b839701fe 0x1a2c0008611083e 0x10ec25b84e8816b) (w 0x22433f80b50cb2 0x1a0c00086110252 0x8ca0cec68b083e 0x3ac32c85a91026)))) (q (q (q (w 0x9740ce858b01e6 0x22433f833f0002 0x1a34390868b02aa 0x107434541558d16) (w 0x100e211868a8793 0x16a42c5835f008d 0x17e434580ed01e6 0x1b842bb851b016e)) (q (w 0x1a3c0aa84030c86 0x125e044867f0792 0xfe42c580eb06f5 0x13cc24b86590876) (w 0x190c09486e10af2 0xf2434785f90806 0x107c34180b702aa 0x1844044867f0d16))) (q (q (w 0x1c820aac0c50002 0x31420f868309da 0x100c321868b06f6 0x1964000861101b6) (w 0xdee0aa85c901c6 0xdfc1c285090865 0x1844345841f0d06 0xf261bd868d0002)) (q (w 0x10440ef81731035 0x1d743aa8025004e 0xcec36f873d0792 0x93c21d819d09d2) (w 0x19b420186430252 0x22433f841f0d06 0x3842c581ad018a 0x38c32c80010c22))))))) (q (q (q (q (q (q (w 0x107434781550b92 0x556345837b0d1a 0x1a020b9c7210d15 0x1dbc26f85230bea) (w 0x100c321812902e6 0x1844345841f0d06 0x411941738002 0x1a020b9c173033b)) (q (w 0x1a142118643031e 0x19fc20f86830cda 0x55400086110112 0x196420e868f033a) (w 0xa7a044c68b02e6 0x5542f680b5048e 0x1a34211864308ea 0x1a2c0b986590112))) (q (q (w 0x4a40808396816b 0x40412e83e48203 0xdfc05a86890786 0x11d421184330c86) (w 0x107434780890d1a 0x4308841f0d06 0x1a2c0b9865902aa 0x14641f94001833a)) (q (w 0x1ec2044c3c3066e 0x8c205ac12900e6 0xff20aac44b07ba 0x107430f417387be) (w 0x67623584f8831f 0x77e2298457090d 0x117a14fc4210c3d 0xfd430f433b81ca)))) (q (q (q (w 0x93403984ee86f7 0x1edc129806e8793 0xa7c308837b00df 0x187c074860d0192) (w 0xc9c2d083330c42 0x3a419d85bf064a 0x108c30f43338c3e 0x1a408981de8677)) (q (w 0x13a41f087ef0de2 0x1b403a83cf0836 0x13bc0ed86150802 0x182c3f88233042e) (w 0x63c31184d30676 0x1834307861901ae 0x185c14f861101d2 0x187c1998613083e))) (q (q (w 0x3a419585a081d3 0x187c1998613014e 0x3a606483c8814f 0x63e27484050e29) (w 0x1eda0efc3bd089d 0xb7a14fc82d0de6 0x57c053405180a2 0x1f4043872e82bf)) (q (w 0xc6e07b831a8667 0x4ce18d81330465 0xde2016c02d014d 0xf0c1c2838d0f7a) (w 0xc6e19f848c8467 0x91c0d0820908b5 0x1d7c0b886290bae 0x4cc20d80a70a22))))) (q (q (q (q (w 0xd242f185d68677 0xe8401b81e10242 0x1aac19b81330676 0x1adc000847b0d9a) (w 0x107436a822d083e 0x1aaa1bdc4d50842 0x1adc38380470676 0x107436a8337083e)) (q (w 0x108c329822d0002 0x161a19dc42106f6 0x14a4079851b06be 0x4cc15e85f50132) (w 0x192413185a50c8e 0xd04000841f0c8a 0x11c219832b0846 0x108423a8707014e))) (q (q (w 0x148c2e342638676 0x7e42fc84df0a82 0x25404c806b01c6 0xdfc20e841f057a) (w 0x76c21080470866 0x29c13181290266 0xaf619d84750e0e 0x16ac17d80e70a69)) (q (w 0xaf434f86910d2a 0xd0421080010266 0x10cc1bf832b083a 0x11d438380a7008e) (w 0x164215ec2630676 0x39c28f835f0582 0x1a4c35085af066e 0x98c15e86af0d72)))) (q (q (q (w 0xdfc3838047014e 0xd04219841d0656 0x1084000841f0266 0x79a073c33b08ea) (w 0x12f405f80290012 0x150425d84d1055a 0x141419b831d0466 0x10d40e381db0832)) (q (w 0x29c1c283c30252 0x824384880c8013 0x53419b8343074e 0xfc41f683ef0472) (w 0x41e180e70832 0xe840f081210842 0x227a014c133006e 0x106401486910bd2))) (q (q (w 0xf0c07384350266 0xa621080010916 0x1b8c2ed85e70b59 0xeb4348889f0ae2) (w 0x122c21080010052 0xa61e180e70266 0x2ba05fc2750c89 0x170c18f82c90c0a)) (q (w 0x1c2405f847d0846 0x91c21080010686 0x2be07383a7071a 0xe2405fc4230c8d) (w 0x15c401480a70a46 0x2be09980e7015e 0xe320a6c4190ecd 0x15c40fc8379061e)))))) (q (q (q (q (q (w 0xe141e184df0a5e 0x8240a681c78252 0x4348847d0536 0x91c12e87090842) (w 0x2bc0ed816b0202 0xf0c07384350266 0x2be01480a7070a 0xcdc00483a30f59)) (q (w 0x2004c0a7070a 0x68400481e18842 0x10d40a68209052e 0xe141e18101048e) (w 0x1e8c37185db0a86 0x39c01480a70252 0x782004c133015e 0x4cc0ed8009038e))) (q (q (w 0x2601480a701ce 0x16b407680170aa1 0x5b437185db0c8e 0x444f83370ae2) (w 0x29c05780090842 0x39c09983c30052 0xcdc21780008013 0x173c0718554802f)) (q (w 0x15bc0534029883e 0xd7c34980af86c6 0x1bc428d86db0052 0x894416855f0ad2) (w 0x108c32480e70266 0xa620f80090d42 0x154416884a10b9d 0x39c01485af01da)))) (q (q (q (w 0x2435084230c92 0xcfc3494029883e 0x154416883270b9e 0xa4004841f01da) (w 0x1a4c19b81e08203 0x4042d78225015e 0x107c09986a10052 0x26023800901ce)) (q (w 0x1ac03982d90bb1 0x4cc0ed812903f2 0x107420f80090d72 0x111a014c0a709c6) (w 0x232c3604101844a 0xe843838037052a 0xd420f81ef00c6 0x133c031c41d0012))) (q (q (w 0x133a0a6c009083a 0x2420e814d0052 0x29c1c486ac8053 0x2435c813301ce) (w 0x149c023841d083e 0x133a014c0630052 0xa6014841d0012 0x2601480090e41)) (q (w 0x12014c15b014d 0x1392031c2c5111a 0xce437780731092 0x5360e6818a81cf) (w 0x56e06b80d10b39 0x29a0b6c67d0a25 0xe04155418b873e 0x70613581c0838f))))) (q (q (q (q (w 0x1322078c0f1037d 0xe9427d41bf8432 0x30606f80c0839b 0xf2a06fc3a502a1) (w 0x106c00640cd819a 0x50e23b8142801b 0x14a0a8c44d02a9 0x3740514053821a)) (q (w 0x3760ed82288147 0x29a0aac39d014d 0x72405341c5838a 0x46608c80a68393) (w 0x29a0dcc1b9014d 0xe8405341d383a6 0x8a61c980a683c3 0x29a119c399014d))) (q (q (w 0x6f405341d583aa 0x6ee0dd80a6837b 0x29a018c031014d 0x4c40534037806e) (w 0x4de09b80a68263 0x29a09ac135014d 0x574053415782ae 0x4ee0a0813a814f)) (q (w 0x4f209cc1410271 0x50408d413d8282 0x4760a0811c8237 0x29a0a0c14103ad) (w 0x55430d415d83a6 0x98e10f86c883af 0x12135c037014d 0x2432f4275826a)))) (q (q (w 0x6f40ba4295883e 0xb8c19e41c98392 0xab63a6845c8557 0xaf601b818b057d) (w 0x201a016c02d0009 0xeb411b42c181da 0x1fe03f8280846f 0x9343cf871b02cd)) (w 0x2cf 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1753174),(1,163),(2,1196166),(3,1843415),(4,2040001),(6,8782545832198088765692615363829798),(7,38387564200851425974476841),(8,38388006922689403123310633),(10,886458763716739102561779728391),(11,100613837561951),(14,1035945575865442455),(16,7932847631706153353351),(20,1044926384022028328),(21,1302673),(22,9799016488),(24,9731907624),(26,17047003262),(27,1122344),(28,47189743978921096183509524786616369169),(30,8892109854235006476424),(32,7674566196375191666824),(35,16711688304),(37,539804727765074379426411643015),(40,71939277558301698171461791),(41,51509734987502575441508606129801043986),(44,37782141889190203077427231),(45,7674638262765322616968),(47,3456759802611396243640586916833859183545827332),(48,38388006967746290789048373),(49,1761416),(55,38388006850631809420754975),(56,8892402627796626940069),(59,631425591254555267484660138156),(61,12282208401),(63,1302679),(66,1499287),(68,2576145825548512415939968805240864),(69,100615985537171),(70,118208171581587),(77,2150128559605231334346751075393563),(80,16107044928),(81,477902286077293923272997609612),(82,102265185861787),(83,1044931881714384936),(84,28409064391208423985656142097124633493288001970198),(85,38387453524891682856165414),(87,75263933868855918030454837),(90,2089303610390289922561633939619871),(95,16710926390),(96,549703714644382320567417708686),(97,132506654990502),(99,1153054010859307201),(102,96718751551107552250159121),(110,8194355942810861777646657154154518),(111,274853519207739438184538759212),(115,240186664045584383773675610126),(116,3210026233041367851037),(120,9445602261083559796881),(125,77380624486820780614983845),(126,1153054010859307153),(127,11474338740137988890665),(128,1711436585125715997),(129,1310879),(130,4612194980714175078429),(132,2072782),(133,500914421684389411279827512961182669799440),(139,17047625854),(140,95118829191208),(141,11544076329),(142,11073396777),(143,11544076341),(147,11437373169107428777991),(151,38387564200851427920691238),(152,100617059360808),(153,1581108),(154,100616522227752),(155,127005875298344),(156,819750800901324841),(157,1035927981531652137),(158,1035923583015108649),(159,1035927981531652230),(160,7084346957107567919145),(161,76473450484232698465886370),(165,257522055762161382530610438152),(166,72846488364282292471103628),(167,711654512695975969),(168,626470506219260313242596294708),(169,15348254055017117622289),(170,136905372803112),(171,792724804889280552),(172,869298643609600052),(173,711654509541597217),(174,8892375584755567099944),(175,1044931881580167208),(176,11474383756343523115049),(177,1769972931565568044),(179,309519164374073638700523503647),(181,37783101291044110716018729),(182,1008893187613794337),(184,3800484172986658979881),(185,72846488539933675336630447),(186,102266259734690),(187,7464808182514804135206361469042733),(188,13208332683066686742569),(190,1878069767647412269),(191,287234733911821991750637264932),(192,38388006967746293205024828),(196,9445813959954940805280),(197,16175145000),(198,11363649242107862032389),(199,11843381716801947181111),(200,13208337187768711503919),(201,14905469169393964777511),(202,1720444885033271343),(203,38388006751547119590703133),(206,1148550411231813822),(207,943345372953688209717109497897),(209,11806488200064071442464),(211,4612140917726900461600),(218,38388006967746293205286972),(219,277330607695589446404865884176),(220,106114751782952),(221,97318524297256),(222,132503030849576),(223,8389140541),(224,1148550409084174511),(225,1085469776657268881),(226,106114751766568),(227,13208377720165559361615),(228,1085469776657268776),(229,38388006981259840396443708),(230,277332120254960645426268094510),(231,77380550699844484300660935),(232,12953198728),(233,132504104607784),(234,132503030603816),(235,136905372737576),(236,3800484175735572308009),(238,4611978784842451255318),(239,1153060608935428268),(240,16712015912),(244,12617809972),(245,1540148),(246,1343540),(249,1491011),(256,77380587593332631719485585),(257,864796143493808180),(261,1000352269977598010409147957277),(263,262463237855265752723526688774),(265,1711436585662636061),(266,11363649248705133297709),(275,279807698323392388059114111008),(276,132506789404712),(277,89464680079549716725309476),(278,138555176222816),(279,102815344336948),(280,1139514621251829812),(281,15638257704),(282,11437553330685045162015),(283,126035128889807458126962729),(284,38388006967746293205008422),(286,95668384538676),(287,139100905906228),(288,16979828788),(289,11437445226701668032534),(290,1135011021691519029),(296,38387564200847577683779625),(305,314474553190431069083676368925),(306,869299743725289634),(308,13208364209916567396422),(309,127555161341992),(311,860288145685758111),(312,77380661380295180246335647),(313,16912449588),(314,100616522317864),(315,864796144030818462),(316,1144019871287656606),(317,314466089897960452498001231894),(318,1144019320927789214),(321,26296534901074886576562205),(324,309519165702284252952962400288),(325,21103786602892809248501934089470025760),(328,96723215802817967316017181),(329,314474553079768606944965091376),(330,16710942784),(334,119687567288493311217205314),(335,314474553079768619039928582175),(337,9445881516150992003248),(338,16980582641),(339,1044962121035686024),(341,12987016787981033013279),(342,549915581042350186385196155090118658752532),(343,13134604260167631298661),(346,141295700901952),(347,122060220784775),(350,132505111412776),(352,118210453495965),(353,138553499181212),(355,314474553079777614144219832368),(356,1786062),(357,1022632168259496368033604354070),(359,13208337187768711651407),(361,2150170653798176453410861072367660),(362,14430101663),(363,13245334269153927553118),(365,96718751479049958212427805),(374,15101280465),(377,1153061708514468000),(381,108203546837467422882455593),(382,314470321470415540720478142508),(390,108202919607636519708975187),(393,26125523834744543262775689672621798926481331822614),(396,15827855906080488570906),(397,314474552489378214395135647773),(404,314470925970277376929588224038),(406,1878069771674386533),(409,16644759703),(416,16711950460),(418,140204377383135),(419,136354543165599),(420,314470925933374899175100301343),(423,140203907621023),(424,1148544912465322129),(425,1148550410023739551),(431,12987016787982039621649),(434,141302345375880),(435,1687709),(437,14429716639),(439,9445881489758954471581),(441,13208765033582005379170),(442,11363757335096324431892),(443,108202698242201286250643479),(444,108202919607636518030991401),(446,107598678076772488547999780),(453,12282232979),(455,37781330218939061262123040),(458,4686035980413466746921),(459,11437445230550093045801),(467,14093884498193834369086),(468,115463853326531619520241686),(474,17249050676),(479,16913375404),(482,435580207154399965940830382033066233430045),(483,108203030288100962167349295),(486,7748766888976957276835357435682910),(488,11806208975237504294929),(489,13503584177088541343790),(490,140754602959008),(492,15385147569556574478396),(496,314471831225602389870454767636),(500,11363757328498919055401),(501,14647106643980540108804),(507,15938450805975700381737),(508,38386863053417298511839264),(512,11806353092076257116189),(515,1603350194404778085),(516,140752589160607),(517,1720444882952806462),(519,9482761497898112516288),(521,15100993695),(522,15532708012996233412658),(536,1878069768117198868),(544,314474553190431069083676368949),(545,14093884496544365289527),(547,208915598770236),(548,38388006967746292735189021),(553,1823994134176776196),(562,4612172442924493283345),(564,14093884498192760496175),(569,1417268),(579,1819512527466643500),(580,3481897),(582,314474552489441279634735104029),(583,1860020734655873062),(584,1783483730447679532),(585,262470492037476332793191841836),(586,89464680070542517336350758),(588,11843318661460032880688),(589,3456759802610970310560007358970267057571020804),(590,10957829906074121445417),(591,9998612718994336612418),(593,1148557009375043636),(594,3318043),(595,3547421),(598,3514655),(599,3547423),(600,88517128732700),(601,38386973832963681350451231),(602,16710942774),(604,38387674926355715346702384),(606,1396163716931960851),(607,123705863471134),(608,11806479192865823260701),(609,3547433),(610,1228852),(611,14942340130748496445506),(612,499764),(613,139103656787996),(614,262463237744553761983627837444),(621,3547445),(622,314474551308696522786098004006),(624,3137847),(627,3449189),(630,314474552710671593135073992736),(631,19647332212729982784610326),(633,3547457),(634,14429716615),(635,77380144655277888233537695),(638,14610298737421724516418),(639,3252569),(640,1139516821281816738),(641,3383639),(642,67),(643,1080969473349263401),(645,9335137974920974434463),(646,1878057676240756777),(647,9335137974922383736992),(653,3514721),(654,11806479219254303629329),(657,3416421),(658,77380144655275139454468253),(661,3984960646211910934569),(662,31133566412661804285370376),(664,3449191),(667,12953239697),(668,124826276857168573564903465),(669,15385147562956551528489),(671,14905446628856175190060),(672,93998668456996079970009126),(677,3481969),(680,12953297046),(681,11806479192864413949969),(683,15385052987364376748073),(684,37176867309135595300978710),(686,16644841678),(688,87421711728787),(689,16644497559),(695,4612194980714644938793),(701,16644300951),(703,13208440776058035019846),(713,132506252460225),(728,1116979575516307485),(733,9408974517204690936015),(744,38388006850631808145678353),(749,1711437685778194461),(750,127557309087879),(751,37783433390982034291671069),(753,12953313416),(754,4686035992508094652447),(757,105563787690048),(759,13208364209366676987945),(760,4686035996356855111709),(762,1603338098971156521),(763,37783101313542317979017248),(765,1711437685778686053),(766,15237433991083321770006),(767,11806353092076122742801),(769,11806208974137992667153),(770,10671546422),(788,35062649252999981638787113),(797,16912449632),(811,38388006967746293205090369),(823,38387674912839417496821815),(826,16980574414),(827,7748761920290584178523047973077028),(835,124826276857168574034927678),(843,136905304817776),(850,1044962118283944007),(862,1035927981732978822),(876,1720444885033271358),(879,3383607),(880,14093884498192760234015),(881,3416445),(882,1715924790650994720),(883,111225344864159682556985361),(887,11437373172956055117855),(888,3383679),(889,3137917),(890,38388006981248293578178591),(896,1116981224716894238),(902,140749702610984),(903,250093206785087918140614320157),(904,1932097572764778528),(907,16644497534),(914,105563787812928),(915,1153061705292841119),(916,38388006967745192753815583),(918,3416373),(919,16644194438),(921,287221736372624968617094840352),(924,16644194441),(926,3383655),(929,12953297032),(931,1400655222401368096),(932,4612235486722340978717),(933,136905304703030),(941,15237402452140222750751),(943,314470925933343354736255344681),(944,1445724208050896956),(947,1878069772278464572),(948,11363716799950899028004),(950,10537279624),(953,1711437685778710588),(954,38388006895662307465281567),(955,87421711614006),(959,9445818464106941382829),(961,3547447),(964,1029997548557217048855180664870),(965,14130597807717649653791),(967,314470925933374893678213390389),(970,11437373174605322436639),(976,11437553313092724973609),(979,96718234826099057001496593),(981,111225344864159682825822285),(983,1445689568937689110),(984,19647332212727234408218646),(987,14093884498192089227295),(991,13171538285660035973180),(992,11363649245956488470569),(993,14093884498192089145375),(994,140754467790909),(995,9335137974922383736991),(996,9445818456959444705440),(997,1144014365272825887),(999,7084369465202650300469),(1001,855787295844065437),(1002,1116971880008785961),(1006,1445725306757038142),(1007,141304224686144),(1009,2576145825245690521095919175467039),(1012,17248821384),(1013,314474552120375782775898505247),(1015,287231407963689860433635999773),(1019,12282232991),(1020,9297978754048064987190),(1021,9298194926832661831741),(1022,9297978755151536250903),(1025,15385147566807795408932),(1032,1445725307562344510),(1033,4685909879623765975069),(1034,11806425149670160670752),(1035,4686035998006323879967),(1036,136347026006057),(1037,108202698242201285109932073),(1038,108202698242202934377373737),(1039,14093884489946423025695),(1041,314474553079777614144354091049),(1046,14020097521898996146236),(1047,1148557009039663292),(1061,15237582613718174720022),(1063,4612235514763310547021),(1064,136355616866513),(1065,2941239),(1067,111225787599528250737033264),(1072,255035295425001063863829135382),(1075,1585381974309847072),(1076,1720444885033402462),(1078,11437445232199360462895),(1082,62870636648581770155008136),(1086,1310865),(1087,1711471770639220852),(1090,111225344855152483302244369),(1091,14093884491596093440062),(1092,115457101755155197662339103),(1093,1114135),(1098,1153054010859307168),(1100,4612194980714980483113),(1103,14093884498193632993367),(1104,10671538321),(1108,14093884498192558989367),(1115,232751467765222564116929134614),(1119,115457101809195093984813111),(1122,15101075592),(1123,14429667475),(1127,11437553318590417379350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf40fc830b1035 0x1a6a140c1290dbe 0xfac06e42c5883a 0x10dc1d984fd098e) (w 0x86420c8445088e 0xb46124805281bb 0x4a412681610f29 0x1f0414084d082c3)) (q (w 0xa061c1836903b6 0x8aa16cc4230c89 0x7d425e886d05a2 0x134426b86df0912) (w 0x2520fac12903b6 0xc407c42d18c0a 0x1a6a171c0950126 0x7aa187c65b0012))) (q (q (w 0x71408f431d90fe 0x8cc09b80a70052 0x94c1e8858c8677 0x1a7c2d584b101d6) (w 0x172a19ec30f058a 0x1a7c2bc87c300fe 0x108433f4363858a 0x1304258437b8d36)) (q (w 0x1f0c1b18097018a 0x1e0c274857906f6 0xb1434f824f0dbe 0x13241424097861e) (w 0x29c1b181a109e6 0x7ec21081210cfe 0x25c04a806b119e 0xc3c162869f049e)))) (q (q (q (w 0xe0c21984710d3a 0x1a4c1c0869906fe 0x1a6c16c869b083e 0x3c16c40978d22) (w 0xb1434f86990d22 0x1a6c20f8693061e 0xb6634d869d054a 0xd8e23881550865)) (q (w 0x19fc348878f0769 0x108c21986450842 0xb641b1869903c2 0xc3c162869f0d3a) (w 0xb6634d841f0d26 0x12141bdc1e10865 0x9fc162843f07ce 0x684053437f861e))) (q (q (w 0x13ac3c482850242 0x93c33f81bf0ece 0xc3c21186450842 0x554162869f086a) (w 0xda404b837f0d32 0x105c34d841f0d26 0x1a6a04bc69105b2 0x1ebc19e42858846)) (q (w 0x93c04a809900d6 0x4a418782c50d3e 0x107c34982850c8a 0x7ea19ec69b012e) (w 0x26403580c50e8e 0xb6419e821f012a 0xc3c162869f049e 0x1a4c14286450252))))) (q (q (q (q (w 0x25e04b869b083e 0x12ea0fdc4210d35 0x524183830b1096 0xb6609483830a5a) (w 0xb640d680330b19 0x191434d841f0d26 0xb1434f8691050a 0x19fc04b8023061e)) (q (w 0x25e04b803703f6 0x7ee0af86bd0051 0x4de09b8229014d 0x8a61c281290651) (w 0x9a4434819105a5 0x10d41b482fd08aa 0xee4089836c8323 0x88c1dc87bf0832))) (q (q (w 0x9140e042698832 0xa64071827c8383 0x18a11dc23b0542 0x66c0a04063806e) (w 0xc7c1a682c88283 0x60c0c3815e8337 0x8fc08c81e8848b 0x5600a84cc8233)) (q (w 0x26213ec1b30dcd 0x7c0fd4285806e 0xdc462401f8052 0x26403c802c8053) (w 0x1e606d836a805b 0x19720fdc1db07d1 0x32c2e242a18266 0x142a162c15b0b4e)))) (q (q (q (w 0x1aa2169c00301c6 0xf8216cc6b50702 0x63e10b82db031e 0xf320ccc1990275) (w 0xa1a17ec52f0ae2 0xbd4164430f9022 0xb1c12985c285eb 0x59a163c1af1046)) (q (w 0x94c18741678252 0x4d400c815c8653 0x4d62b786a88033 0x57610882230921) (w 0x5d2111c2e506b9 0xc0ac41758006 0xcf600184f682b3 0x8c21a6c0030a01))) (q (q (w 0xc11e42318006 0xdae0018524847b 0x9ba132c00304c9 0xc287426f8006) (w 0xdfe00187c686db 0x3c21b7c00306dd 0xc0e140f18006 0x28e00180a28387)) (q (w 0x50a060c0030181 0xc0a841438006 0x9c6001827082a3 0xc6a001c0030391) (w 0x41435441c98196 0xe2627f84908637 0x19d412e82d50ba9 0x194435480ff072e)))))) (q (q (q (q (q (w 0xb5603186b50da6 0x89420c86290d51 0x16d432882d50da2 0x109c21780630d6a) (w 0x11b41b742d58856 0xe3619586d086df 0x234397439385aa 0xe4c3ba85d509ea)) (q (w 0x76c076869b0da6 0x199c16086510252 0x109c35a806305aa 0x1e603c82d480c7) (w 0x23617782b10579 0xac62ea88170719 0x1a6c36982d500f2 0xcc3b64079884e))) (q (q (w 0x1c03c80628583 0x1e619f827a80c7 0x19da031c42b00c5 0x137c3c185230af2) (w 0x97403c427b83ee 0xb5610b82da80f3 0xe4e2c485070dcd 0x4a4356849d0929)) (q (w 0x108403142298452 0x148c2fa865c80c7 0xe561ca86b68733 0xa6a1cec4990519) (w 0x38c13681b9069a 0x1c5a1a6c4630e4e 0xd342ea4017802e 0xe7e19b83390da6)))) (q (q (q (w 0xcac1a685b10b69 0xe9619585b48743 0x5dc05d81c70136 0x151425785310f56) (w 0x15e42b9812b0a42 0x221c1e1812f0d0e 0x19e435a82d906d2 0xc420bbc25d0d7e)) (q (w 0x102c22c81210d4a 0x1b7c28186f103fa 0x16d41af85968623 0xe7c1d9c0ed01e6) (w 0x18c34586670da2 0xc4428a8099076b 0x1a2c1cf86cb0466 0x178c2ea825d03b6))) (q (q (w 0x199c03186d1006e 0x33c337810a8773 0x15fc0bb830306b6 0x15d409585310a96) (w 0x221c1e1812f0ae6 0xee435a82d906d2 0x106c36586bf04ba 0x1754345839f0d52)) (q (w 0x18c36880370bc6 0xec400a410b8cce 0x1a43ad8255055e 0x129c291803900ce) (w 0xbac1ae851f0a2e 0x1afc33c80f30b2e 0x16d40ed85d50836 0x71c36f86d10656))))) (q (q (q (q (w 0x1cf41e380630d16 0x5636586a906d2 0x542cb851506bd 0x1ad416c809901e6) (w 0xcac1d085b5084a 0xe7c365810b0da6 0x1b4401b85e30d16 0xf3200ac66700c6)) (q (w 0xe639e86f10ac6 0xe7c01c85150765 0xe601b86510132 0xcec35a82d90e2e) (w 0x199c01b80150ca2 0x18c36886cb0d16 0x1060268040802b 0xd741af82e10b2e))) (q (q (w 0xcac2da80e30cea 0xcc3ea814a809b 0x8e35483870046 0x3542cb82f10081) (w 0x38c2da804d0cea 0xcdc12e85d50656 0x13621286d28083 0x7dc35a80230082)) (q (w 0x136436f851b0486 0x199c0ed87c109a2 0x1b4435486cb0d16 0xbf2011c01500c6) (w 0xe1c35a85630a1a 0x10b400b86cb0d52 0x8c3288717002f 0x8ec08f4015802a)))) (q (q (q (w 0x4dc07d811e8047 0xdc0c5815f0046 0x199c0e987df08a2 0x62c15186748047) (w 0x199c0e980230da6 0xb4c2ea40238fbe 0x134436f86f10752 0x252020c6a90f82)) (q (w 0x4f40ff40fb8ac6 0x194052816f04c2 0x3ec017808f0e5e 0x10b41b680ed06fe) (w 0xcdc020808f8ca2 0x1aa2020c0630d16 0x10a4328824301fe 0x10436984250d6a))) (q (q (w 0x199c36880150046 0x40417586e4802b 0x3b407985b50b2e 0xeb419c8099018a) (w 0x1a2c2f186a90baa 0x199c365803700c6 0x74c1b74041802a 0x6416182b881ff)) (q (w 0x97415e86510676 0x16d40e485f105c2 0x62c01b843f06aa 0x18c34586d30672) (w 0xdc2f185d50e86 0x1dc12283fa8033 0x1de23681d307ae 0x99c09f801b0129))))))) (q (q (q (q (q (q (w 0x1dc08f81850532 0x74c01b815f014e 0x3fc0e0846d0316 0x10fc33380410032) (w 0x4d43654019802a 0x1542020c019002a 0x24a03bc5b50ac6 0x4d6071810b8af6)) (q (w 0x64404d82ff0631 0x96439e86f1059e 0x213c2af856904be 0xce40e485db0be2) (w 0x1dc21a836904d2 0x19e41c182810ca2 0x4d42ea86a90d7e 0x1de031868b0da6))) (q (q (w 0x1f0412e831109a1 0x10b435a413783b6 0xe4409b8651027b 0x1aa436980770d6a) (w 0x1a2c09a85d50672 0x10a4328413780c6 0x1a2c35a8281027f 0x4dc21286a900c6)) (q (w 0x199c00a80190082 0x6601b888a802b 0x5c3284041802a 0x1b4c09a85d500e6) (w 0x5433380630d16 0xeac0a141378082 0x50e297852306fa 0x99414783bb0299)))) (q (q (q (w 0xe0c0a183768297 0x7fc090813d06d2 0x19d4177803f0296 0x43c039865106da) (w 0x1aa408e85d50836 0x1b4429b8551026a 0xfe031868b00d6 0xb9417483190399)) (q (w 0xd7405c830500ee 0x4d42cb814f0baa 0x146c33c85370aa2 0x65443486d90ad2) (w 0x1ac222855f0de2 0x1b4c19b8419086a 0xf9c01f80630d16 0x10400a8667026e))) (q (q (w 0x1754039813e807f 0x18c333868b026a 0x1e8200ac03f002a 0x28a01fc46909c2) (w 0x9b414b80c100ae 0x1f4c2da404181da 0x6e40e2822502ea 0x8241a682970da2)) (q (w 0x15e333826d01c6 0x1b4415a8189105d 0x151a03bc6d30cce 0x1aa440c8857046e) (w 0x15c2cb82eb0362 0xcdc36983390baa 0x10400a80630d16 0x9b403b82250b6a))))) (q (q (q (q (w 0xce436985d501c6 0x18c345832f066e 0x1b2c00a82090cce 0x15e09a86668083) (w 0x8cc1da83110a29 0x1b2c0ed825d02ee 0x106c02b85d50082 0x1a2c36986d10d52)) (q (w 0xe200cc01900c6 0x194419d86b505b2 0xdc03186d10d16 0x6404c40398cce) (w 0x15c2ea8597019e 0x1b2c3698039006e 0x66333803703a2 0x1b4a01cc07300f1))) (q (q (w 0x9ea00bc019002e 0x19440ed807304ba 0x6440c810f002e 0x10434586cb0da6) (w 0x1aa420d80570baa 0x146c1af401780c6 0x91c0fe859709ca 0x26414c812101e6)) (q (w 0x16d4365803702ae 0x77c0c181870656 0x118c2148651105e 0x1ad200cc6670da2) (w 0x642958077884a 0x10a432881db00e6 0x1aa400b882f0756 0x5410486670da2)))) (q (q (q (w 0x175402080630d16 0x1c442bb401780ae 0x91c17580cf0db2 0x1944078829b0b2e) (w 0xd5436984810bca 0x18c34586cb0412 0x10fc02b85d50082 0x5c11285b501da)) (q (w 0xa1200cc667002a 0x5c11285b501da 0x1da020c667002a 0x5c36586a902d6) (w 0x6409f80410032 0x663688023002f 0x39c17480450135 0x9741108039116e))) (q (q (w 0x17542da859700e6 0x31407180ed01e6 0xb3433386bf0cf2 0xcdc36880150cea) (w 0x76c031868b0da6 0x32c05481f68047 0xcf42ea807304ba 0x82436886a90fbe)) (q (w 0xcdc00b8667002a 0x76c031868b0da6 0x6404780230032 0x1b4400b832b0b6a) (w 0x14ac32840238cce 0x109421483ab0d6a 0x1aa400c8023105e 0x5410486670da2)))))) (q (q (q (q (q (w 0x5e442982428033 0x9743c586e08047 0x18c34580570baa 0x26201cc6d30032) (w 0x1944020c38b0e72 0x8942da80ed0072 0xe633380150032 0x1da022c35306cd)) (q (w 0x1142ea80730046 0x194407f868b0d52 0x18c076846d06d6 0x6411285b50072) (w 0x563338015002e 0x1bc4229819308b1 0x44c0338013087a 0x13bc18784e9022a))) (q (q (w 0xb543f7818f07f2 0x93c0ed80d7042e 0x1aa41d280138836 0x5435f86790da2) (w 0x18c34586d3066e 0x6620c8440802f 0x1a2c3698015002e 0x1ce4048401780c6)) (q (w 0x36c040808b0073 0x20401b8094808b 0x1b4c00a88130baa 0x4f202bc0170ca2) (w 0x85c2ff84eb0a1a 0x15c00a80170ca2 0x22842cb40578d52 0x204c2ea808100ae)))) (q (q (q (w 0x5c32886d3002a 0x16d402282b080af 0x1b4c00b865100ae 0x85429f4017802a) (w 0x13ac1f5872d09de 0x35c1e2829d098e 0x11619a833103b6 0x11426380690559)) (q (w 0xcc410b841b03b6 0xe0406f4045866a 0x1ccc1ce82270226 0x15e124841b03b6) (w 0x1a62cb857b1141 0xebc27780570366 0xcd4022830906ae 0x194434586bf0cf2))) (q (q (w 0x85c36586a900c6 0x1c442784057802a 0x6cc175828d0103 0x15c034808b842e) (w 0x42a02bc6cb002a 0x15c2da808f81b6 0x1641c685b480af 0x15c02cc5d501d2)) (q (w 0x5432880630d16 0xbbc3bf827080af 0x246230867507b6 0x124c29f84390bbd) (w 0x19c04f40a3898e 0x136c25381e5015a 0xec25281010ad6 0x76c051853f076e))))) (q (q (q (q (w 0xee12582170836 0x27e0be81a902a5 0x1a401dc1db0076 0xcd418484ef03ba) (w 0x1a2c35f86790662 0x1aa400a865100c6 0x62c04886d1016e 0x1ad2051c01700ae)) (q (w 0x1b7c212848710da 0x44c08a843908a6 0x177c036807509d2 0x19e42778401071e) (w 0x76c031868b0d7e 0x85c354841b0ca2 0x24436880150b6a 0x1b600b80570316))) (q (q (w 0x157c15483eb0bf9 0x1d2422282bd022a 0xc5c21b82ff10a2 0x76c031868b0cf2) (w 0x85c354841b0ca2 0x19c02f4075802a 0x136c21886b5031a 0x147c28b84250f06)) (q (w 0x1d401d82e506ba 0x5c35f86790922 0x1aa40ed80630d16 0x92c3688057042e) (w 0x27c00a86510492 0x1b4400a865103b6 0x244051806d00d2 0x2dc02b80170316)))) (q (q (q (w 0x6b4034403b8b6a 0x542da803b0e1e 0x23c354865103b6 0x1944031868b00b2) (w 0x42c2ea403b802a 0x5401d80c501a2 0x542148016802b 0x5e01b80fa802b)) (q (w 0x85c40a855709d5 0xf5201dc38701ae 0xa4333405788de 0xa12014c0150d36) (w 0x3a42ea805981ca 0xa434586510b6a 0xa600a869b00c6 0x17e00a83270d35))) (q (q (w 0xc9c2da40298052 0x5e00b802880cf 0x137c39687c10d51 0xd1c2ea825d0dde) (w 0x11fc36880c7044a 0x5c031868b064a 0xa62da80150d36 0x3f2034c0c900dd)) (q (w 0x1b62cb846b068a 0x1b44365831b002d 0x5434d85b5064a 0x34c0cb405f80be) (w 0x199c3b0855280df 0x89421a83470b26 0x5c19286d10832 0x165c36980150d36)))))))) (q (q (q (q (q (q (q (w 0x1a6a03ac5b500be 0x1942047c015064a 0x199c07b80410052 0x175404786d10ba2) (w 0x5434d801700ea 0x165c031868b0da6 0x5434d832700be 0xa407a887c8053)) (q (w 0x15a014c0150d36 0x1944141866701ee 0x5434d80630d16 0x199c0d684290052) (w 0xd3c2ea801701ee 0x1a6c02f80290b6a 0x17c23583d5002a 0x1b400a869b0052))) (q (q (w 0x5434d802900be 0x3bc1a28894802f 0xa402f846b002e 0x79a00ac0150d36) (w 0x26200bc1e3041e 0x10607080298062 0xe7202bc0630001 0xb9c1d7815f0342)) (q (w 0xe0402281e1006e 0x19ac3568229042e 0x1b3c32a80350012 0x7cc19b86b90d8e) (w 0x4c3504045883e 0x7cc35786b9052a 0x166a02fc015083e 0x1982020c5d90082)))) (q (q (q (w 0x24335406d8012 0xafc298837280eb 0x3e440f82f10ae6 0x25408487250b8a) (w 0x19741c083690132 0x10cc1e18475006e 0x23e00a81e100ea 0xf0c12787dd05b5)) (q (w 0x24404580408123 0x15c047821701d2 0xde420282d68083 0x12f4029830b002e) (w 0x96c12b81f9024e 0x14e43af854109a2 0x1b403a83c3002f 0x4a41c281db03e6))) (q (q (w 0x121421940538452 0x14c0f080410012 0x15c00a804500be 0x170c01b82d08083) (w 0x191c31f88130076 0x5402086550012 0x193c00986a68077 0xec35d80a10d9e)) (q (w 0x5402b81f3008a 0x11d401485888077 0x243344041818a 0x7840208432808b) (w 0x76c09480168083 0x18fa00bc3850786 0x11402080170012 0x2840368075066e))))) (q (q (q (q (w 0xec06b80d5052a 0x5e00a805703e6 0x5201dc0090cb9 0x5e00b8041883a) (w 0x5c029c4230029 0x1d419b8448802f 0x54050841d052a 0x1b8c2ed86ac8117)) (q (w 0x89444c881509d6 0x1b3c276864e811f 0x12141bd808f0d66 0x9fc112843f083e) (w 0x15c00b808b0082 0x35c0454041802a 0x14c00b80570082 0x10743c785b8802f))) (q (q (w 0x16a42d680090b4e 0x5420f85af00c6 0x10421185a48083 0x5c020c5b3002a) (w 0x243324017812e 0x1a420985d280a7 0x52045c2170d2e 0xdea047c0170682)) (q (w 0x2bc32e409188fa 0x28400a8091044a 0x24082865c813f 0x5c0508015013e) (w 0x184356409f811e 0x2bc35080618c8e 0x89400b841f083a 0x28e04f808f002a)))) (q (q (q (w 0x65c2ca80c50051 0x193c20e86cf00de 0x5404f808f0146 0xf52014c0150846) (w 0x1840b38467097e 0x107c44c86a10c8e 0x341fb4061802a 0x1a2432786a70252)) (q (w 0x18c03086b30d76 0x89400b8015083e 0x36014809f011e 0x1ab403484130b99) (w 0x15c20e8899044a 0x27c0068017002a 0x1a22014c029011e 0x27c00680290116))) (q (q (w 0x5c00a8063011e 0xcac334400d8082 0x5c0048014802f 0xcac0064017801a) (w 0x36c01680928053 0x106207837a805b 0x5c13f80150052 0x18606d87f680af)) (q (w 0xce41ae850d0a2d 0x36417580610bae 0x18c000807b0b32 0x1be00a841f0d6e) (w 0x1bc329849d0455 0xa435b86ab021e 0x3420f8057012e 0x1b3200bc017002a)))))) (q (q (q (q (q (w 0xd0400680170656 0x242424017802a 0x10fc0f08433083a 0x126a014c015002e) (w 0x3742b58783024e 0x7ec1ba8769021a 0x10640ed812903ea 0xea02bc1af0432)) (q (w 0x221201dc29502d6 0x162428388030a8e 0x197403d83ad021e 0xe1401d80090c7e) (w 0x5c0068015052a 0x173201dc029012e 0x2264006864700c2 0xce401480170076))) (q (q (w 0x1be0318001012e 0xd6402b83a30bed 0x25c282833500de 0x1a8410c80630002) (w 0xa400b803b1132 0x15a037c015083e 0xc8c35182c9059a 0x22643508505001a)) (q (w 0x107c01480170076 0x15e0318001002a 0x5b417580810c05 0x1ec030858f0b9a) (w 0x226403780570c8e 0x34014803b0432 0x1652014c097002e 0x14ec27585ff0582)))) (q (q (q (w 0x9fc10c86a70082 0x5404b802900a6 0x5e00b843f001a 0x5a014c0090b89) (w 0x19a2006c00d064e 0xb2200bc47108f6 0xee18f819b0f92 0x1692029c2a50459)) (q (w 0x108c2e188130656 0xd8c3554057802a 0x14ac3e2862880c3 0x5c022865d0836) (w 0x341f38047052a 0x17c2654017802a 0x7bc00a841f0d6e 0x8c01383ea808b))) (q (q (w 0x51c108815d036e 0x43c1c1852b02f6 0x5c424e803f0c52 0xa5403a865d0252) (w 0x1064000850500da 0x341f3804700c6 0xe5435c4023802a 0x1ab2013c015083e)) (q (w 0x864013801103b2 0x18fa008c43f0046 0xf9c023803f8846 0x11e4072803a808f) (w 0x340eb80968077 0x1374356405f802a 0x9c094821903b6 0x15c202fc05f087e))))) (q (q (q (q (w 0x1b610c87b70a76 0x17aa037c3830aad 0x1ee00a80370012 0x2c405382070005) (w 0x2640fe81210166 0x17c42bc85a70f06 0x9e4039825d0dc2 0x108c0ed807b0052)) (q (w 0xcdc3348037008e 0x75c0aa809706c6 0x240318001001a 0x5a001c01500ea) (w 0x3400a80470046 0xe6426f40178006 0xec0948029046a 0x2414a8001007e))) (q (q (w 0x25c006801500ea 0x10740018063002e 0x15403c4003802a 0x1ff407385990966) (w 0xb406280eb0bae 0x4c01b85b70132 0xd8c28280610d86 0x540eb8097066e)) (q (w 0x7bc0318001001a 0xc00c8003049e 0x3400a81d7012e 0x47a004c0630002) (w 0x227c00f83c100e2 0x157c17086f1057a 0x169406b85db091a 0xdc40b85c30eee)))) (q (q (q (w 0xcdc00484230ca6 0x75c04b8363022e 0x3400a841f02aa 0x2600180630002) (w 0x1dcc2b284e70be9 0x1aac19585ac8027 0x148c27485f505aa 0x1141cb84df0dbe)) (q (w 0x18c00083370012 0x3408b8003049e 0x8040708874802f 0x161c0d0803305f2) (w 0x1bc27585ff051a 0xcac3e785a501ae 0x108c329847100ae 0x5c25a80bf0736))) (q (q (w 0x3408b800904fe 0x2fa00bc0150006 0x4410c84b50026 0x5408b80170832) (w 0x460018009001a 0x4e00a800d00a6 0x4013828100bd 0x10fc03180110012)) (q (w 0x5e00180130432 0x2fc01d806d0b85 0x108c00980170caa 0x3400a8011012e) (w 0xc00480630002 0x1712001c015083a 0x2637085c9117e 0x3607a846b05e5))))))) (q (q (q (q (q (q (w 0xca2008c0030265 0x1fe41634013867e 0x5e36f82ca802b 0x123a00cc00303d9) (w 0x177c14384e9081a 0x16ba00fc0d7043e 0xc0f4402381ae 0xb600181ea804f)) (q (w 0x56201dc003047d 0xc239403f8006 0x14e0018230808b 0x8f202ac0030945) (w 0xc26240578006 0x186001824080bf 0x9ca031c0030405 0xc117406d8006))) (q (q (w 0x1c6001815080df 0xc7203ac0030231 0xc15040798006 0x6640b2804a8007) (w 0xbc01080f90276 0x46c013402189ea 0x231c0528169040a 0xadc16e8020805f)) (q (w 0xbbc0178005010e 0x422010c3210212 0xc52010c021011a 0x13cc0d186bf0712) (w 0x1b6410e820d0af2 0x3443e5833f0026 0x199c2ea843508a2 0x12e0468366805f)))) (q (q (q (w 0x175421a81bf0025 0xbc0254013858a 0xbc0098666805f 0x10ac010401380da) (w 0x436580130656 0x20c02f4013812e 0xdc03f80948043 0x4c0108000805f)) (q (w 0x14c0164013885e 0x1d413781ff0262 0x4e009868a8097 0x24c03ac0b30059) (w 0x21c03e800480f7 0xccc171400580f6 0x1ad2002c0050042 0x1944002800f0856))) (q (q (w 0x199c34580130d52 0x1084008868b085e 0x4e09480aa800b 0x17142a280e10725) (w 0x197417d83490e7a 0xf9c1e181290026 0x1600280008043 0x42417780710059)) (q (w 0xb2203dc06d0316 0x214415f807d839e 0x1fe191818b006e 0x1403f82630b69) (w 0x120c3338417087e 0x1aa4228807b087e 0x12c171407b8d96 0x62c135404b810a))))) (q (q (q (q (w 0x9d203fc131037a 0x18c10281ff00ca 0x21403f817500ae 0x1b2c328802d008a) (w 0x112c016406380f6 0x1b4032c1e10866 0xbbc0b9407b80c6 0x1140de8367077e)) (q (w 0xb0c00e405780ae 0x219a00ec05f057a 0x146c017801d02b6 0xcdc18088a90aee) (w 0x10fc02b841f000a 0x1bcc004401d82aa 0x197420b802f00f2 0x10d40028301003a))) (q (q (w 0x1ec21f80630082 0x6fc37a85c28013 0x191c0238417005e 0x18c3a580050846) (w 0x46a004c00900f6 0x1c409c802702ca 0x30c15982ef0bba 0x7635a83910212)) (q (w 0xbe00c80450235 0x127a004c0110012 0x2f405d8049013a 0x9f42cb802b0baa) (w 0x14c42a581c70f56 0x15e42b98575095e 0x4bc443812d0256 0x7cc19b83810786)))) (q (q (q (w 0x35c35f824f03de 0x3e415382c88083 0x10435a82330af6 0xdc04c809500d6) (w 0x2419086a90cce 0x14036832b0b6a 0x16d406b828a8083 0x1aa4020832b070e)) (q (w 0x1419b866700da 0x18402540418012 0xbc020865100da 0x93c0df81ca8083) (w 0xeb420b83370cce 0x10400480050d52 0x116042805e8083 0x192020c0410ca2))) (q (q (w 0x107c32e86a104a2 0x78401b82be808f 0x12e03280408093 0xe1c00780230515) (w 0xd240818028801f 0x3c32f81290042 0xcac023804b070e 0x24002833700da)) (q (w 0xc4a007c041083e 0x15e410d8125095e 0x94c44487e3025e 0xac04a85c300d6) (w 0xb9c17585870066 0x35c0848089059a 0x192c32485a5035e 0x107c19b84230c7e)))))) (q (q (q (q (q (w 0x2fc28283870656 0x14007806d00ca 0xdea002c0410012 0x10fc2428041005e) (w 0x114400483e7000a 0x1c002c0970022 0x3e19980948013 0x1a2004c0090001)) (q (w 0x8240164021843e 0xa607281028047 0x16d2020c3250009 0xc9c01185d500d2) (w 0x4433380050052 0x11e004804100da 0xbe017800503ae 0x1fa2025c07d0579))) (q (q (w 0xbdc18f804b006e 0x44333404b8316 0x174c01085b280af 0x17e01786ca8043) (w 0xd0419380290041 0x1402f802f0012 0x4a010c02f0142 0x1a84009c0210786)) (q (w 0x1fec149402f8c8e 0x4e01081af0026 0x17e00487290041 0x1a840108385005d) (w 0x172017c6a9083e 0x10c07a82f50062 0x33405e81a10b1e 0xd0c06480730fd6)))) (q (q (q (w 0x1642d685cd043e 0x13cc0048327063e 0xd041d38579095e 0x1aa420f86a1000a) (w 0x191c0178021049e 0x15c42918406805f 0x841e184350886 0xdc1b280488063)) (q (w 0xaa401886510e1a 0x18ec01780210cae 0xc600283550082 0x1643fd829f0b9d) (w 0x24010841f064e 0x12600283550c76 0x1642ea87290ca1 0x18ec01780090042))) (q (q (w 0x16600283550082 0xbc02c80310091 0xc9c00240318082 0xa4c10f80668093) (w 0xd5432880410c76 0xc40d78005005e 0x5432440418042 0x18ec02480130052)) (q (w 0xd54020841f064a 0x840188387000a 0xc9431d4013805e 0xa6002801586aa) (w 0x15c2017c4b90041 0xa5c12383a7065a 0x17c380802f0342 0x199c00283550412))))) (q (q (q (q (w 0x1aa41c083ad082e 0x194400980290042 0x1cf41868414805f 0x8e42af856503e2) (w 0xc64168181036a 0xf0c1c08369005e 0x194421a80090042 0xbe01486a9082e)) (q (w 0x157415983e300a1 0xfc002834706c2 0x1c042ea8409005a 0x20b42af86f10f86) (w 0xd5401786b50046 0x1aa40148021000a 0x4c33380090ca2 0x10d40188008805f))) (q (q (w 0x841c084170786 0xa432e802306d2 0xbc00280910026 0x24048865e8013) (w 0x14017841f0026 0x24048863e8013 0x160178013000a 0xeb41e1819f0bf5)) (q (w 0x4c0018295082e 0xbc0108029000a 0xc21180468007 0x16027805a8007) (w 0xec0dd867505e2 0x26407c802d00a6 0xc94195827f006e 0x15ec04a400980da)))) (q (q (q (w 0x260048013806e 0x118402a82710211 0x1a2c01b800e8043 0x8e03a8284801f) (w 0x29c15e801b0571 0x62c0ea82f90586 0x26407c80950602 0x26a00dc013006e)) (q (w 0x2ec155835d05ce 0xf62014c4ab0a2e 0x6940d580290702 0xce400d86cb0512) (w 0x7cc1b8827f06aa 0x1afc007843f0d52 0x2401185b5043e 0x2540358099018a))) (q (q (w 0x4c2ea824d006e 0x13ac3d3400f8ca2 0x1b2c2cb838107b2 0x3c04b804b01ea) (w 0x2642ea80c5049a 0x194421f86a90026 0x8c2da821f006e 0x15642ef40098012)) (q (w 0x114004400f843e 0x1ad4001804c8013 0xd400c40098012 0x107400cc0030027) (w 0x4a004c0570012 0x260018009083a 0x4e00181170d9d 0xcc33a82ef00b5))))))))) (q (q (q (q (q (w 0x12b42cb80bd0086 0x218427281a1035a 0x9343ca80730672 0x15401080d70baa) (w 0x1a2c36586670b6a 0x109c04b80110252 0x1b2a00dc00900da 0x1b4195801b003a)) (q (w 0x107432880090026 0x109c345401b8026 0x860128452803b 0x5140a484bd0222) (w 0x5c29a84bb0f06 0x58c29e83d30bde 0x77412581a70a7e 0x1afc09483830f62))) (q (q (w 0xe0018009035a 0x175406d85610071 0xa00bc06b00e6 0x70c002400381b2) (w 0xf408d806f02ea 0xc2cb80eb0066 0x214416482cd002e 0x7428280570646)) (q (w 0x1b2c03b80090d52 0x1600e80128007 0x241258123003d 0x124c19a8222802f) (w 0xedc1098445086e 0x13c423286e30a36 0x105c2a981ad09d6 0x2406b81a7043e)))) (q (q (q (w 0x934039800e803b 0xac2ea400f81ae 0x5c00e8597001e 0x141435f80570b6a) (w 0x1404b86a9082e 0x25c009801b0006 0x93405a40038ca2 0x107400140058012)) (q (w 0xe00984290026 0xaec1ff814105bd 0xf6c2dd8277077e 0x11ac006834f033a) (w 0xb241a582ed0022 0x10a41928009063e 0x4c001841d0d96 0x1606880048007))) (q (q (w 0x8ac0a4800b0041 0x1e0c261820b097a 0x2409481af09e6 0x2074183835e8017) (w 0x35c005851f0a6a 0x16d401585970012 0x1ad400285d50656 0x1aa435f8819035e)) (q (w 0x9a005c4250012 0xbac06c839d0412 0x1754083802b0b2e 0x6bc35a800502fe) (w 0x1aa41d684171032 0x2c03684250012 0x1620e8001012e 0x7cc002841d0ca1))))) (q (q (w 0x1600c8003084e 0xe1c1c2841f0d41 0x12005c0091032 0xac1484005808a) (w 0x5841ec85d509d6 0x1aa42da8651043e 0x2c20e83270852 0x400c80150012)) (q (w 0x60018005000e 0x3242cb83510ba9 0xf6427588150a3a 0x16d435a82c9043e) (w 0xc7c20e83270d52 0x5400080090016 0x15c00280030032 0x19083a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h44 h59 h60 h64 h74 h76 h92 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u110 := (R (R (R u106 (R (R Z2166 u74 74) u105 105) 106) u108 108) u122 122)
  have u98 := (R (R (R u106 (R (R Z2167 u74 74) u105 105) 106) u108 108) u122 122)
  have u46 := (R u110 Z2329 110)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1449 21),Z2910,Z4013⟩,⟨(R u76 Z544 76),Z1608,Z3311,(R Z4125 u114 114)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2170,Z3670,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1105 85),Z2648,Z3899,(R u85 Z1105 85)⟩⟩,⟨⟨Z139,Z1517,(R u123 (R u121 Z3028 121) 123),Z4032⟩,⟨Z645,(R Z1658 u92 92),Z3385,(R Z4141 u114 114)⟩,⟨Z936,(R u110 (R u106 Z2361 106) 110),Z3775,Z936⟩,⟨Z1182,(R u100 Z2693 100),Z3943,Z1182⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1545,(R (R Z3179 u46 46) u64 64),Z4051⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),Z3512,(R Z4157 u60 60)⟩,⟨Z989,Z2394,Z3823,Z989⟩,⟨Z1217,Z2806,Z3964,Z1217⟩⟩,⟨⟨(R u1 Z408 1),Z1580,Z3292,Z4073⟩,⟨(R u76 Z808 76),Z2011,Z3575,(R u76 Z808 76)⟩,⟨(R u21 Z1044 21),(R u110 Z2475 110),Z3874,(R u21 Z1044 21)⟩,⟨Z1288,Z2849,Z3984,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1500,(R u57 Z2923 57),Z4017⟩,⟨(R u76 Z548 76),(R Z1630 u64 64),Z3318,Z4129⟩,⟨Z894,(R u44 Z2177 44),Z3725,Z894⟩,⟨(R u85 Z1111 85),(R (R Z2668 u36 36) u60 60),Z3903,(R u85 Z1111 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1527,(R u123 (R u121 Z3038 121) 123),Z4036⟩,⟨Z677,Z1765,Z3460,(R (R Z4145 u60 60) u114 114)⟩,⟨Z945,(R u110 Z2371 110),Z3782,Z945⟩,⟨Z1196,(R u101 (R u85 Z2742 85) 101),Z3951,Z1196⟩⟩,⟨⟨(R Z323 u5 5),Z1554,(R (R Z3184 u46 46) u64 64),Z4058⟩,⟨Z780,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3521,Z4161⟩,⟨(R Z1014 u28 28),Z2413,Z3828,(R Z1014 u28 28)⟩,⟨Z1221,Z2814,Z3971,Z1221⟩⟩,⟨⟨Z476,Z1587,Z3297,Z4077⟩,⟨Z813,Z2026,Z3614,Z813⟩,⟨(R u85 Z1062 85),(R u57 Z2490 57),Z3878,(R u85 Z1062 85)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2863,Z3988,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1507,(R u57 Z2927 57),Z4024⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z1646,Z3325,(R Z4133 u114 114)⟩,⟨Z899,(R Z2196 u59 59),Z3739,Z899⟩,⟨(R u21 Z1140 21),(R u100 Z2679 100),Z3911,(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z184 76),Z1533,(R u123 Z3083 123),Z4043⟩,⟨(R u110 Z701 110),(R u100 Z1796 100),Z3488,Z4149⟩,⟨Z967,Z2383,Z3787,Z967⟩,⟨Z1201,Z2766,Z3956,Z1201⟩⟩,⟨⟨Z346,Z1562,Z3211,(R Z4062 u60 60)⟩,⟨Z787,(R u37 Z1961 37),Z3563,(R Z4165 u60 60)⟩,⟨Z1027,Z2426,Z3833,Z1027⟩,⟨Z1225,Z2829,Z3976,Z1225⟩⟩,⟨⟨Z530,Z1595,Z3301,(R Z4087 u114 114)⟩,⟨Z817,(R u100 Z2044 100),Z3618,Z817⟩,⟨(R u85 Z1068 85),Z2594,Z3882,(R u85 Z1068 85)⟩,⟨Z1352,(R Z2883 u64 64),(R Z4001 u114 114),Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1513,(R u57 Z2953 57),Z4028⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R Z1654 u92 92),Z3339,Z4137⟩,⟨Z920,(R Z2299 u46 46),Z3761,Z920⟩,⟨(R u85 Z1156 85),(R u100 Z2683 100),Z3916,(R u85 Z1156 85)⟩⟩,⟨⟨Z261,Z1540,(R u57 Z3112 57),(R Z4047 u60 60)⟩,⟨Z736,(R Z1817 u97 97),Z3505,Z4153⟩,⟨Z983,Z2389,Z3797,Z983⟩,⟨Z1213,Z2771,Z3960,Z1213⟩⟩,⟨⟨Z401,Z1569,(R (R Z3236 u59 59) u64 64),Z4069⟩,⟨Z797,(R u101 Z1988 101),Z3569,Z797⟩,⟨(R Z1037 u92 92),(R u44 Z2442 44),Z3861,(R Z1037 u92 92)⟩,⟨Z1232,Z2838,Z3980,Z1232⟩⟩,⟨⟨(R u76 Z539 76),Z1602,Z3307,(R Z4097 u60 60)⟩,⟨Z827,(R u100 Z2056 100),Z3661,Z827⟩,⟨(R u21 Z1078 21),(R Z2619 u59 59),Z3886,(R u21 Z1078 21)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2906,Z4009,(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u85 Z1475 85),Z2911,Z4014⟩,⟨(R u76 Z545 76),(R Z1627 u28 28),Z3313,Z4126⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 Z2172 44),Z3716,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1106 85),Z2651,Z3900,(R u85 Z1106 85)⟩⟩,⟨⟨Z141,Z1518,(R u123 (R u121 Z3029 121) 123),Z4033⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),Z3424,(R Z4142 u114 114)⟩,⟨Z941,(R u110 (R u106 Z2362 106) 110),Z3776,Z941⟩,⟨Z1187,(R u37 (R u21 Z2710 21) 37),Z3944,Z1187⟩⟩,⟨⟨Z300,Z1550,(R Z3180 u64 64),Z4055⟩,⟨Z775,(R u101 Z1895 101),Z3515,Z4158⟩,⟨Z990,Z2401,Z3825,Z990⟩,⟨Z1218,Z2811,Z3965,Z1218⟩⟩,⟨⟨(R u1 Z411 1),Z1582,Z3294,Z4074⟩,⟨(R u76 Z809 76),Z2019,Z3577,(R u76 Z809 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 Z2477 110),Z3875,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1310 u28 28),Z2851,Z3985,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1503,(R u57 Z2924 57),Z4018⟩,⟨Z550,(R (R Z1631 u28 28) u64 64),Z3319,(R Z4130 u60 60)⟩,⟨Z896,(R u44 Z2179 44),Z3726,Z896⟩,⟨Z1128,(R (R Z2672 u36 36) u60 60),Z3908,Z1128⟩⟩,⟨⟨(R u76 Z172 76),Z1529,(R u123 (R u121 Z3039 121) 123),Z4040⟩,⟨(R Z694 u46 46),Z1782,Z3462,(R Z4146 u114 114)⟩,⟨Z954,(R u110 (R u106 Z2374 106) 110),Z3783,Z954⟩,⟨Z1197,Z2753,Z3952,Z1197⟩⟩,⟨⟨Z333,Z1558,(R u110 Z3200 110),Z4059⟩,⟨Z781,(R u37 Z1908 37),Z3524,(R Z4162 u60 60)⟩,⟨(R Z1015 u28 28),Z2416,Z3829,(R Z1015 u28 28)⟩,⟨Z1222,Z2815,Z3972,Z1222⟩⟩,⟨⟨Z512,Z1588,Z3298,Z4078⟩,⟨(R u76 Z814 76),Z2031,Z3615,(R u76 Z814 76)⟩,⟨(R u85 Z1064 85),(R Z2562 u34 34),Z3879,(R u85 Z1064 85)⟩,⟨(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),Z2869,Z3997,(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1510,(R u57 Z2928 57),Z4025⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z1648,Z3327,Z4134⟩,⟨Z901,(R (R Z2218 u105 105) u108 108),Z3756,Z901⟩,⟨(R u21 Z1142 21),Z2680,Z3913,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1537,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4044⟩,⟨(R u110 Z713 110),(R u100 Z1797 100),Z3489,Z4150⟩,⟨Z969,Z2385,Z3789,Z969⟩,⟨Z1202,Z2767,Z3957,Z1202⟩⟩,⟨⟨Z359,Z1563,(R (R Z3232 u59 59) u64 64),Z4063⟩,⟨Z791,(R u37 Z1969 37),Z3564,(R Z4166 u60 60)⟩,⟨Z1028,Z2428,Z3835,Z1028⟩,⟨Z1226,Z2830,Z3977,Z1226⟩⟩,⟨⟨Z531,Z1596,Z3302,Z4089⟩,⟨(R u76 Z820 76),Z2045,Z3619,(R u76 Z820 76)⟩,⟨(R u85 Z1073 85),(R Z2615 u59 59),Z3883,(R u85 Z1073 85)⟩,⟨Z1358,(R Z2884 u64 64),(R Z4002 u114 114),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1514,(R u57 Z2955 57),Z4029⟩,⟨Z621,(R Z1655 u92 92),Z3341,(R Z4138 u60 60)⟩,⟨(R (R Z932 u66 66) u114 114),(R u110 (R u101 Z2304 101) 110),Z3762,(R (R Z932 u66 66) u114 114)⟩,⟨(R u85 Z1158 85),(R u100 Z2690 100),Z3917,(R u85 Z1158 85)⟩⟩,⟨⟨Z262,Z1541,(R u57 Z3117 57),Z4048⟩,⟨Z747,(R u100 (R u98 Z1847 98) 100),Z3508,Z4154⟩,⟨Z984,Z2390,Z3818,Z984⟩,⟨Z1214,Z2794,Z3961,Z1214⟩⟩,⟨⟨Z402,Z1571,(R Z3237 u59 59),Z4070⟩,⟨(R u76 Z804 76),(R u101 Z1996 101),Z3570,(R u76 Z804 76)⟩,⟨(R Z1039 u92 92),(R u44 Z2453 44),Z3866,(R Z1039 u92 92)⟩,⟨(R u57 Z1239 57),Z2840,Z3981,(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z541 76),Z1604,Z3308,Z4099⟩,⟨(R u21 (R u1 Z836 1) 21),Z2057,Z3663,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1080 21),(R Z2620 u59 59),Z3896,(R u21 Z1080 21)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2907,Z4010,(R (R Z1366 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u85 Z1481 85),(R u57 Z2915 57),Z4015⟩,⟨(R u76 Z546 76),(R (R Z1628 u28 28) u64 64),Z3314,Z4127⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 Z2174 44),Z3719,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1107 85),Z2654,Z3901,(R u85 Z1107 85)⟩⟩,⟨⟨Z147,Z1519,(R u123 (R u121 Z3036 121) 123),Z4034⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1677 1) 37),Z3447,(R Z4143 u114 114)⟩,⟨Z943,(R u110 (R u106 Z2367 106) 110),Z3778,Z943⟩,⟨Z1191,(R u37 (R u21 Z2716 21) 37),Z3945,Z1191⟩⟩,⟨⟨Z308,Z1551,(R (R Z3181 u46 46) u64 64),Z4056⟩,⟨Z777,(R u101 Z1896 101),Z3517,Z4159⟩,⟨(R Z1011 u28 28),Z2411,Z3826,(R Z1011 u28 28)⟩,⟨Z1219,Z2812,Z3966,Z1219⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1584,Z3295,Z4075⟩,⟨(R u76 Z810 76),Z2020,Z3578,(R u76 Z810 76)⟩,⟨(R u85 Z1060 85),Z2481,Z3876,(R u85 Z1060 85)⟩,⟨(R Z1311 u28 28),Z2858,Z3986,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1504,(R u57 Z2925 57),Z4019⟩,⟨Z551,(R (R Z1632 u28 28) u64 64),Z3321,Z4131⟩,⟨Z897,Z2181,Z3727,Z897⟩,⟨(R u21 Z1131 21),(R (R Z2673 u36 36) u60 60),Z3909,(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z175 76),Z1530,(R u123 (R u121 Z3040 121) 123),Z4041⟩,⟨(R Z695 u46 46),Z1785,Z3465,(R Z4147 u114 114)⟩,⟨Z956,(R u110 (R Z2379 u102 102) 110),Z3784,Z956⟩,⟨Z1199,Z2764,(R Z3953 u114 114),Z1199⟩⟩,⟨⟨Z335,Z1559,(R u110 Z3204 110),Z4060⟩,⟨Z785,Z1958,Z3525,Z4163⟩,⟨Z1016,Z2417,Z3830,Z1016⟩,⟨Z1223,Z2823,(R Z3973 u114 114),Z1223⟩⟩,⟨⟨Z528,Z1589,Z3299,Z4083⟩,⟨(R u76 Z815 76),(R u100 Z2042 100),Z3616,(R u76 Z815 76)⟩,⟨(R u85 Z1065 85),Z2563,Z3880,(R u85 Z1065 85)⟩,⟨(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),(R Z2880 u64 64),Z3998,(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1511,(R (R u57 Z2929 57) u59 59),(R Z4026 u114 114)⟩,⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z1652,Z3328,Z4135⟩,⟨Z903,(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u60 60),Z3758,Z903⟩,⟨(R u21 Z1144 21),(R u100 Z2681 100),Z3914,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1538,(R u57 Z3106 57),Z4045⟩,⟨(R Z718 u74 74),(R u100 Z1800 100),Z3491,(R Z4151 u60 60)⟩,⟨Z970,Z2387,Z3792,Z970⟩,⟨Z1203,Z2768,(R Z3958 u60 60),Z1203⟩⟩,⟨⟨Z363,Z1565,(R (R Z3233 u59 59) u64 64),Z4064⟩,⟨Z792,(R u37 Z1974 37),Z3566,Z4167⟩,⟨Z1031,Z2435,Z3837,Z1031⟩,⟨Z1227,Z2832,(R Z3978 u60 60),Z1227⟩⟩,⟨⟨Z532,Z1599,Z3303,Z4092⟩,⟨(R u76 Z821 76),Z2046,Z3620,(R u76 Z821 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2616 u59 59),Z3884,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2885 u64 64),Z4003,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1515,(R u123 (R u121 Z3026 121) 123),Z4030⟩,⟨Z622,Z1656,Z3351,Z4139⟩,⟨(R (R Z933 u66 66) u114 114),(R u110 (R u101 Z2311 101) 110),Z3763,(R (R Z933 u66 66) u114 114)⟩,⟨(R u85 Z1166 85),Z2691,Z3940,(R u85 Z1166 85)⟩⟩,⟨⟨Z287,Z1543,(R u57 Z3118 57),Z4049⟩,⟨Z749,(R u100 (R u98 Z1860 98) 100),Z3509,Z4155⟩,⟨Z985,Z2391,Z3820,Z985⟩,⟨Z1215,(R (R Z2802 u102 102) u114 114),Z3962,Z1215⟩⟩,⟨⟨Z404,Z1572,(R Z3261 u125 125),(R Z4071 u114 114)⟩,⟨Z805,(R u101 Z1999 101),Z3572,Z805⟩,⟨(R Z1040 u92 92),(R (R Z2459 u46 46) u64 64),Z3868,(R Z1040 u92 92)⟩,⟨(R u57 Z1248 57),Z2841,Z3982,(R u57 Z1248 57)⟩⟩,⟨⟨(R u76 Z542 76),Z1605,Z3309,Z4101⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2061 u102 102),Z3665,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1083 21),(R Z2643 u113 113),Z3897,(R u21 Z1083 21)⟩,⟨(R Z1367 u59 59),Z2908,(R Z4011 u60 60),(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R Z1496 u89 89) u125 125),(R u57 Z2918 57),Z4016⟩,⟨(R u76 Z547 76),(R (R Z1629 u28 28) u64 64),Z3317,Z4128⟩,⟨Z883,(R u44 Z2175 44),Z3721,Z883⟩,⟨(R u85 Z1109 85),Z2660,Z3902,(R u85 Z1109 85)⟩⟩,⟨⟨Z153,Z1520,(R u123 (R u121 Z3037 121) 123),Z4035⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),Z3458,(R Z4144 u114 114)⟩,⟨Z944,(R u110 (R u106 Z2368 106) 110),Z3780,Z944⟩,⟨Z1193,(R u101 (R u85 Z2736 85) 101),Z3946,Z1193⟩⟩,⟨⟨Z309,Z1553,(R (R Z3182 u46 46) u64 64),(R Z4057 u114 114)⟩,⟨Z779,(R u101 Z1901 101),Z3519,Z4160⟩,⟨(R Z1013 u28 28),Z2412,Z3827,(R Z1013 u28 28)⟩,⟨Z1220,Z2813,Z3967,Z1220⟩⟩,⟨⟨Z465,Z1586,Z3296,(R Z4076 u60 60)⟩,⟨Z811,Z2025,Z3579,Z811⟩,⟨(R u85 Z1061 85),(R Z2486 u108 108),Z3877,(R u85 Z1061 85)⟩,⟨(R Z1312 u28 28),Z2859,Z3987,(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1506,(R u57 Z2926 57),Z4020⟩,⟨(R u76 Z596 76),Z1635,Z3322,Z4132⟩,⟨Z898,Z2188,Z3729,Z898⟩,⟨(R u21 Z1133 21),Z2678,(R Z3910 u114 114),(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1532,(R u123 (R u121 Z3041 121) 123),(R Z4042 u114 114)⟩,⟨(R Z697 u46 46),(R Z1787 u36 36),Z3467,Z4148⟩,⟨Z957,Z2382,Z3786,Z957⟩,⟨Z1200,Z2765,Z3954,Z1200⟩⟩,⟨⟨Z336,Z1560,(R (R Z3206 u122 122) u125 125),Z4061⟩,⟨Z786,(R u37 Z1959 37),Z3545,Z4164⟩,⟨Z1018,Z2418,Z3832,Z1018⟩,⟨Z1224,Z2824,Z3974,Z1224⟩⟩,⟨⟨Z529,Z1591,Z3300,Z4085⟩,⟨(R u76 Z816 76),(R u100 Z2043 100),Z3617,(R u76 Z816 76)⟩,⟨(R u85 Z1066 85),(R Z2565 u34 34),Z3881,(R u85 Z1066 85)⟩,⟨Z1341,(R Z2881 u64 64),Z3999,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1512,(R u57 Z2951 57),Z4027⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z1653 u92 92),Z3331,Z4136⟩,⟨Z906,Z2276,Z3759,Z906⟩,⟨(R u21 Z1145 21),Z2682,(R Z3915 u60 60),(R u21 Z1145 21)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1539,(R u57 Z3111 57),Z4046⟩,⟨Z724,Z1809,Z3495,Z4152⟩,⟨Z971,Z2388,Z3793,Z971⟩,⟨Z1206,Z2770,Z3959,Z1206⟩⟩,⟨⟨Z382,Z1566,(R (R Z3234 u59 59) u64 64),Z4065⟩,⟨Z793,(R u101 Z1987 101),Z3568,Z793⟩,⟨(R Z1036 u92 92),(R u44 Z2440 44),Z3854,(R Z1036 u92 92)⟩,⟨Z1229,Z2837,Z3979,Z1229⟩⟩,⟨⟨(R Z534 u12 12),Z1600,Z3305,Z4095⟩,⟨(R u76 Z822 76),(R u100 Z2054 100),Z3651,(R u76 Z822 76)⟩,⟨(R u21 Z1077 21),(R Z2618 u59 59),Z3885,(R u21 Z1077 21)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2905,Z4004,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1516,(R u123 (R u121 Z3027 121) 123),(R Z4031 u60 60)⟩,⟨(R Z644 u5 5),(R Z1657 u92 92),Z3384,Z4140⟩,⟨(R (R Z934 u66 66) u114 114),(R u110 (R u106 Z2356 106) 110),Z3764,(R (R Z934 u66 66) u114 114)⟩,⟨(R u85 Z1168 85),(R u100 Z2692 100),Z3941,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1544,Z3158,Z4050⟩,⟨Z756,(R (R u100 Z1869 100) u108 108),Z3510,(R Z4156 u60 60)⟩,⟨Z988,Z2392,Z3821,Z988⟩,⟨Z1216,(R (R Z2804 u102 102) u114 114),Z3963,Z1216⟩⟩,⟨⟨Z405,Z1573,Z3291,Z4072⟩,⟨Z806,Z2009,Z3574,Z806⟩,⟨(R Z1041 u92 92),(R u110 Z2464 110),Z3873,(R Z1041 u92 92)⟩,⟨(R u57 Z1251 57),Z2842,Z3983,(R u57 Z1251 57)⟩⟩,⟨⟨(R u76 Z543 76),Z1606,Z3310,Z4124⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2076 57),Z3668,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1103 85),Z2647,Z3898,(R u85 Z1103 85)⟩,⟨(R (R Z1388 u89 89) u92 92),Z2909,(R Z4012 u60 60),(R (R Z1388 u89 89) u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
