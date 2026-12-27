import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 26940786647049) (lf 14698569875) (lf 3211569)) (node (lf 112711552868493) (lf 12282388627) (lf 15101321431) (lf 13087473688)) (node (lf 100615582834823) (lf 1432179319744348190) (lf 15638012073) (lf 15436636262)) (node (lf 8191075032088930599054) (lf 12175328519692063703106) (lf 2056411) (lf 8191075032088930599054))) (node (node (lf 11074183301) (lf 483375) (lf 53332287348761) (lf 3293509)) (node (lf 82209907356971112272592904) (lf 828762948696850582) (lf 6510288977) (lf 13087522846)) (node (lf 84628054144109948558278664) (lf 55530505183301) (lf 16980484269) (lf 126458870415456)) (node (lf 123705863954589) (lf 7315628109) (lf 8389599329) (lf 123705863954589))) (node (node (lf 22541666164743) (lf 11611185293) (lf 16846151899) (lf 3375457)) (node (lf 1220629) (lf 136901614280857) (lf 128108474179749) (lf 16643981347)) (node (lf 50029859676187) (lf 56629748359175) (lf 16040960209) (lf 50029859676187)) (node (lf 55528894341157) (lf 14966989007) (lf 3326221) (lf 55528894341157))) (node (node (lf 110511187370117) (lf 1450033) (lf 16980386013) (lf 3252619)) (node (lf 12147957909) (lf 11658900734476825231388) (lf 57731273498665) (lf 12214362166)) (node (lf 8117288054694580748428) (lf 1646665) (lf 1728691) (lf 8117288054694580748428)) (node (lf 30239321546759) (lf 123709085573265) (lf 3522845) (lf 30239321546759)))) (node (node (node (lf 1204359) (lf 97318121824421) (lf 120960373522580) (lf 3506485)) (node (lf 17043571204103) (lf 169328347742228) (lf 15101321375) (lf 126454038577176)) (node (lf 118208171532435) (lf 12617973936) (lf 1941739) (lf 16913031292)) (node (lf 18144022470681) (lf 1695939) (lf 8389369917) (lf 18144022470681))) (node (node (lf 4765048839) (lf 1925293) (lf 66526963769417) (lf 3424585)) (node (lf 7674638256168252850316) (lf 101717107974313) (lf 123709958095056) (lf 136350046027806)) (node (lf 10330573015638421438472) (lf 112713432342661) (lf 130307497500845) (lf 126459138850916)) (node (lf 10805813401) (lf 15906513101) (lf 3227907) (lf 10805813401))) (node (node (lf 22541666230281) (lf 15906218125) (lf 1810525) (lf 3514795)) (node (lf 29139004497941) (lf 136901614182553) (lf 1062975421309026468) (lf 117659019165736)) (node (lf 87421711769747) (lf 127007486189767) (lf 15906513073) (lf 87421711769747)) (node (lf 99517145063557) (lf 16040845519) (lf 3457297) (lf 99517145063557))) (node (node (lf 6198790635083801870468) (lf 11879702697) (lf 16980353229) (lf 3416479)) (node (lf 6641530511650192507012) (lf 139100906021045) (lf 66527500509225) (lf 123157516910646)) (node (lf 1302559) (lf 110514274869385) (lf 991287) (lf 1302559)) (node (lf 100617059377319) (lf 15101206733) (lf 3211559) (lf 100617059377319)))) (node (node (node (lf 4630585349) (lf 101716168319113) (lf 122609976631447) (lf 3326269)) (node (lf 113810124972175) (lf 846777897163571364) (lf 14967038159) (lf 86871887822876)) (node (lf 118209782210711) (lf 103366442483872) (lf 1941613) (lf 136352864600136)) (node (lf 53328528793625) (lf 1925339) (lf 139104999932092) (lf 53328528793625))) (node (node (lf 11208302727) (lf 4094042157) (lf 6241869851) (lf 3293515)) (node (lf 1812111379) (lf 12416639129) (lf 123709823778976) (lf 12214255651)) (node (lf 720660063086346376) (lf 15369609413) (lf 16040911023) (lf 15435915366)) (node (lf 15100813465) (lf 13758931085) (lf 3326211) (lf 15100813465))) (node (node (lf 92918464454791) (lf 4228259887) (lf 68725987057693) (lf 3539301)) (node (lf 10268876947) (lf 12685107379) (lf 131407277777063) (lf 138549740404776)) (node (lf 981886983952629915) (lf 127007083520135) (lf 130857723101360) (lf 981886983952629915)) (node (lf 125906229436549) (lf 53331750412361) (lf 3408153) (lf 125906229436549))) (node (node (lf 1155085) (lf 11879686313) (lf 9298167940976811278492) (lf 92368640737296)) (node (lf 17044108140551) (lf 12684992669) (lf 15638257865) (lf 136351656640566)) (node (lf 86441664234464075638292494) (lf 936859236700815496) (lf 2039929) (lf 86441664234464075638292494)) (node (lf 127005875314855) (lf 14027399313) (lf 3506473) (lf 127005875314855)))) (node (node (node (lf 11074084997) (lf 8560118009301034123400) (lf 118211594469526) (lf 3350935)) (node (lf 927837190414786694) (lf 846777897163456660) (lf 8265145767599913156766) (lf 136349911810076)) (node (lf 7896026205551422750854) (lf 1630403) (lf 16980484325) (lf 15772336214)) (node (lf 53328528777233) (lf 7315529805) (lf 2048238) (lf 53328528777233))) (node (node (lf 11208417415) (lf 11879686309) (lf 14832853203) (lf 3473751)) (node (lf 12013707411) (lf 12416622761) (lf 1603340847951945764) (lf 15033172003)) (node (lf 828750302635262088) (lf 8412634141899923931268) (lf 16040911055) (lf 16644923512)) (node (lf 319523) (lf 5436465223) (lf 3358983) (lf 319523))) (node (node (lf 110512261111943) (lf 11745419407) (lf 16980353243) (lf 3309933)) (node (lf 99516339658901) (lf 68723570860085) (lf 1044962122311188646) (lf 123157382692916)) (node (lf 121506572230797) (lf 7896134315035445444742) (lf 2056403) (lf 121506572230797)) (node (lf 1026919682631049348) (lf 12396576851988690042896) (lf 3522841) (lf 1026919682631049348))) (node (node (lf 9887797121271134789636) (lf 12282405043) (lf 123710025195735) (lf 10200834072)) (node (lf 47832447000599) (lf 9298010295745849426076) (lf 15638241449) (lf 15033983072)) (node (lf 122606352326807) (lf 1044949476249731208) (lf 16712007864) (lf 122606352326807)) (node (lf 1035923583082487942) (lf 1794259) (lf 3260715) (lf 1035923583082487942))))) (node (node (node (node (lf 1106053) (lf 10920940888539839889416) (lf 14765670596) (lf 3244337)) (node (lf 95118293049477) (lf 1482805) (lf 123710025162911) (lf 109961363914776)) (node (lf 118207768879239) (lf 12685090993) (lf 136904835670185) (lf 16643981379)) (node (lf 999887088878043286) (lf 1695949) (lf 2056379) (lf 999887088878043286))) (node (node (lf 13221666949) (lf 10994736881380318609442) (lf 66526426882121) (lf 3342661)) (node (lf 82209907429036952849072136) (lf 101167352037526) (lf 106389051217826615441096736) (lf 123155906297886)) (node (lf 10330573015638421454868) (lf 11953832472922519257092) (lf 15906480301) (lf 15772418144)) (node (lf 10805829785) (lf 7315496973) (lf 3162371) (lf 10805829785))) (node (node (lf 40133852209159) (lf 15906218149) (lf 14967070875) (lf 3408225)) (node (lf 15944596496403) (lf 12416524441) (lf 1062977070778040516) (lf 16912449571)) (node (lf 32437673615379) (lf 56630687883271) (lf 16040960177) (lf 32437673615379)) (node (lf 99517413531813) (lf 16040730831) (lf 3162383) (lf 99517413531813))) (node (node (lf 110512261111941) (lf 26941189333009) (lf 15101304989) (lf 3449251)) (node (lf 10537312389) (lf 12685107381) (lf 57731273269289) (lf 13087719478)) (node (lf 8117414157133615939732) (lf 99135164195684672269221896) (lf 137454121795762) (lf 8117414157133615939732)) (node (lf 56628540153895) (lf 14027448465) (lf 3359007) (lf 56628540153895)))) (node (node (node (lf 1597575) (lf 92919941079177) (lf 14765555860) (lf 3522869)) (node (lf 43432789811215) (lf 1387141674136010772) (lf 14967070935) (lf 15771828248)) (node (lf 118209782145171) (lf 12617973920) (lf 1958123) (lf 117661166649416)) (node (lf 18144022470673) (lf 1794255) (lf 139104127525053) (lf 18144022470673))) (node (node (lf 79187223900077411688054791) (lf 1532079) (lf 53332287234073) (lf 3457353)) (node (lf 7674638256168252850312) (lf 101717107974297) (lf 123709958095008) (lf 138549069316126)) (node (lf 88520954929301) (lf 15369576645) (lf 9298226494919463764140) (lf 15772450916)) (node (lf 10805813393) (lf 14027432077) (lf 3252619) (lf 10805813393))) (node (node (lf 40133852274697) (lf 8707709976289488437388) (lf 68725987057755) (lf 3539297)) (node (lf 29138736029701) (lf 9150418326558640242840) (lf 1062977070777794724) (lf 123156577386536)) (node (lf 102815008792731) (lf 113812943986823) (lf 130857723298000) (lf 102815008792731)) (node (lf 125906229469349) (lf 14966972559) (lf 3490065) (lf 125906229469349))) (node (node (lf 7379382255801213173892) (lf 11879702697) (lf 14832738461) (lf 3383707)) (node (lf 1237015) (lf 12685058221) (lf 15638257893) (lf 125356540198966)) (node (lf 17044242358287) (lf 114912455614601) (lf 843863) (lf 17044242358287)) (node (lf 96218610196615) (lf 123709085556881) (lf 3309863) (lf 96218610196615)))) (node (node (node (lf 4630618117) (lf 128104447385737) (lf 122609976533143) (lf 3162431)) (node (lf 96217938911367) (lf 846777897163571348) (lf 122609976598687) (lf 92369446043676)) (node (lf 118209782145159) (lf 565315) (lf 68726792429645) (lf 138551887888456)) (node (lf 53328528793617) (lf 1053962173398220994) (lf 139104060407996) (lf 53328528793617))) (node (node (lf 13355786375) (lf 3288702989) (lf 6376087579) (lf 3342667)) (node (lf 1812127763) (lf 16711622839) (lf 15504023779) (lf 1597475)) (node (lf 828750302635278484) (lf 13758931077) (lf 1958095) (lf 136354877866086)) (node (lf 15100813457) (lf 15906611405) (lf 3350935) (lf 15100813457))) (node (node (lf 110510650499207) (lf 3288719375) (lf 15101305051) (lf 3178861)) (node (lf 99516339626131) (lf 16845873339) (lf 128108608413863) (lf 100067638165556)) (node (lf 981886983952621714) (lf 127008023109831) (lf 130857454665904) (lf 981886983952621714)) (node (lf 810742502202318980) (lf 53331750412305) (lf 3424537) (lf 810742502202318980))) (node (node (lf 15944059559941) (lf 1450157) (lf 1826911) (lf 123154966773776)) (node (lf 30238650343447) (lf 16980091053) (lf 15638257833) (lf 138550679928886)) (node (lf 86441664369572614550798358) (lf 8560226109437932765320) (lf 2040040) (lf 86441664369572614550798358)) (node (lf 100617059360903) (lf 15101206673) (lf 3522857) (lf 100617059360903)))) (node (node (node (lf 13221568645) (lf 8560118009301034107016) (lf 122060220711062) (lf 3547567)) (node (lf 927837191354310790) (lf 1499191) (lf 1843297) (lf 138548935098396)) (node (lf 1253401) (lf 1728707) (lf 15906676941) (lf 136353804124246)) (node (lf 53328528744465) (lf 5436448781) (lf 2048222) (lf 53328528744465))) (node (node (lf 13355901063) (lf 12685025453) (lf 16846135515) (lf 3539287)) (node (lf 14161191059) (lf 12416622745) (lf 1603338648727093284) (lf 15301640227)) (node (lf 1269787) (lf 1630279) (lf 16040911023) (lf 16912449643)) (node (lf 1351717) (lf 5436465167) (lf 3383707) (lf 1351717))) (node (node (lf 92918464454789) (lf 16040452263) (lf 14832853149) (lf 3342701)) (node (lf 10537345173) (lf 68723570810925) (lf 1071983720075411622) (lf 126455917625396)) (node (lf 121506840682645) (lf 8486430125394151096454) (lf 2056371) (lf 121506840682645)) (node (lf 1368103) (lf 123709085573321) (lf 3244315) (lf 1368103))) (node (node (lf 86321394720901) (lf 12550840499) (lf 15101321435) (lf 92369177608216)) (node (lf 100615582834835) (lf 34638576148511) (lf 136904835899593) (lf 15301640259)) (node (lf 122606218076311) (lf 647245) (lf 2072827) (lf 122606218076311)) (node (lf 1035927981128999046) (lf 1728659) (lf 3309867) (lf 1035927981128999046))))) (node (node (node (node (lf 1204357) (lf 10920940892388331929608) (lf 14765670548) (lf 3391797)) (node (lf 112710479093893) (lf 169328817643556) (lf 15101321423) (lf 123155503644696)) (node (lf 118209782161559) (lf 12685090977) (lf 9150634525732254580904) (lf 16644595832)) (node (lf 999887088878010510) (lf 1679555) (lf 2072701) (lf 999887088878010510))) (node (node (lf 13221798021) (lf 1433773) (lf 48934106505241) (lf 3342663)) (node (lf 97317584773257) (lf 100617260679318) (lf 123710025212065) (lf 125354929586206)) (node (lf 10330573011789929414664) (lf 13758963909) (lf 139104127590605) (lf 136354475212896)) (node (lf 123705863954577) (lf 14027432133) (lf 3187075) (lf 123705863954577))) (node (node (lf 22541666164741) (lf 12684992653) (lf 16846119067) (lf 3440993)) (node (lf 29138736029715) (lf 16711622825) (lf 1062977070778040484) (lf 100066832859176)) (node (lf 50031738740763) (lf 98531217821735768159698950) (lf 16040927441) (lf 50031738740763)) (node (lf 95119098552453) (lf 14966972615) (lf 3244303) (lf 95119098552453))) (node (node (lf 110512261177481) (lf 26941055115281) (lf 139103322218701) (lf 3187075)) (node (lf 12147990677) (lf 12685107357) (lf 66527500738601) (lf 109963377180726)) (node (lf 8117414155484147122316) (lf 99135754527527676485877768) (lf 991335) (lf 8117414155484147122316)) (node (lf 56627600613383) (lf 123709085556937) (lf 3522847) (lf 56627600613383)))) (node (node (node (lf 1597587) (lf 128104447402149) (lf 1761367) (lf 3506491)) (node (lf 9961593105863934074886) (lf 103915996995749) (lf 122610245099679) (lf 136349643374616)) (node (lf 100615985488007) (lf 12617908384) (lf 1925347) (lf 123158724870216)) (node (lf 53328528793629) (lf 1925327) (lf 139105000063196) (lf 53328528793629))) (node (node (lf 9597689991) (lf 128655344124076) (lf 66526963769369) (lf 3162443)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 1013431976714698912) (lf 11274616867)) (node (lf 88520954929289) (lf 13490495621) (lf 1958119) (lf 136354743648356)) (node (lf 15100813469) (lf 14832738501) (lf 3285391) (lf 15100813469))) (node (node (lf 40134926016521) (lf 1433647) (lf 53332555816989) (lf 3391845)) (node (lf 86321931657363) (lf 4228341787) (lf 1892455) (lf 126455112319016)) (node (lf 120407194837147) (lf 127008023060679) (lf 130857723297968) (lf 120407194837147)) (node (lf 125906229502117) (lf 16040714383) (lf 3391763) (lf 125906229502117))) (node (node (lf 7379454313395251101828) (lf 11879702673) (lf 16980353181) (lf 85771570872336)) (node (lf 17044108140563) (lf 12685058205) (lf 128108608659657) (lf 126456051843126)) (node (lf 34636696870935) (lf 128106595147913) (lf 843831) (lf 34636696870935)) (node (lf 127005338443943) (lf 14027432081) (lf 3408169) (lf 127005338443943)))) (node (node (node (lf 4630683653) (lf 6789194545579406164104) (lf 122060220809414) (lf 3244351)) (node (lf 113811198828687) (lf 828761849185206420) (lf 14967038111) (lf 13087506460)) (node (lf 6715326495144419672198) (lf 581699) (lf 68726792429613) (lf 123159664394326)) (node (lf 18143888220177) (lf 1679437) (lf 16846282975) (lf 18143888220177))) (node (node (lf 10134610055) (lf 7315267629) (lf 1558297154291458074) (lf 3244369)) (node (lf 1234000593027235859) (lf 101717107875993) (lf 1053968771944571074) (lf 13422362659)) (node (lf 828746454143238280) (lf 125907840311429) (lf 1958063) (lf 138553901154406)) (node (lf 8264866511433774596240) (lf 15906480269) (lf 3514795) (lf 8264866511433774596240))) (node (node (lf 92919001325703) (lf 11879702695) (lf 139103322218715) (lf 3195245)) (node (lf 10537312403) (lf 16845856923) (lf 1071984270166999238) (lf 13087703092)) (node (lf 85837127663781805736280084) (lf 127007486173319) (lf 129757943038128) (lf 85837127663781805736280084)) (node (lf 1026915284316102788) (lf 53331750395977) (lf 3473689) (lf 1026915284316102788))) (node (node (lf 24740957921293) (lf 1450153) (lf 53332690034719) (lf 136349106503696)) (node (lf 47830836387863) (lf 16980091037) (lf 16712016101) (lf 13423370312)) (node (lf 86441664369572614550798350) (lf 1044945627757707400) (lf 16712007864) (lf 86441664369572614550798350)) (node (lf 127005875364007) (lf 8265082710607389065360) (lf 3162411) (lf 127005875364007)))) (node (node (node (lf 11074117765) (lf 385069) (lf 999917328870719638) (lf 3178821)) (node (lf 44533509398543) (lf 101167352135846) (lf 6510338141) (lf 92369580261406)) (node (lf 13745439023113) (lf 1859779) (lf 15906676909) (lf 138552827412566)) (node (lf 88521357631633) (lf 6241755205) (lf 1949918) (lf 88521357631633))) (node (node (lf 13356032135) (lf 15906250925) (lf 14832853147) (lf 3539291)) (node (lf 12013723795) (lf 16711622837) (lf 13134568226422339960868) (lf 15435874339)) (node (lf 17044376608787) (lf 56630151028807) (lf 16040714415) (lf 16913358972)) (node (lf 55528894308389) (lf 5302181903) (lf 3178765) (lf 55528894308389))) (node (node (lf 110510650499205) (lf 16040452239) (lf 139103053766813) (lf 3285391)) (node (lf 99516071190661) (lf 68723570810909) (lf 1908841) (lf 136351522422836)) (node (lf 121508719730837) (lf 8486466154191170060422) (lf 1859795) (lf 121508719730837)) (node (lf 30239724216359) (lf 14027448521) (lf 3391773) (lf 30239724216359))) (node (node (lf 112709673787525) (lf 12148170899) (lf 123710025195679) (lf 98966247473176)) (node (lf 118207768879251) (lf 1432179320012849198) (lf 128108474212521) (lf 15302418532)) (node (lf 122606218043535) (lf 745549) (lf 16980599003) (lf 122606218043535)) (node (lf 1384489) (lf 14698602707) (lf 3326251) (lf 1384489))))) (node (node (node (node (lf 1597573) (lf 10920940892388331913224) (lf 14094467220) (lf 3473717)) (node (lf 112711552966797) (lf 169328817643540) (lf 123710025097375) (lf 125354526933016)) (node (lf 100615985488019) (lf 12685025441) (lf 893035) (lf 16912449603)) (node (lf 1318945) (lf 1794253) (lf 8389501021) (lf 1318945))) (node (node (lf 4764852231) (lf 1532077) (lf 66526426882073) (lf 3408201)) (node (lf 7674638247921714299016) (lf 12416639157) (lf 123710025113761) (lf 126454441230366)) (node (lf 10330573015638421454856) (lf 125907840344261) (lf 139104127590573) (lf 138553498501216)) (node (lf 15100813471) (lf 14832771277) (lf 3195139) (lf 15100813471))) (node (node (lf 40133852209157) (lf 15906349229) (lf 9224371956933029675162) (lf 3490145)) (node (lf 15944596496389) (lf 16711622809) (lf 1044961022799544484) (lf 13087604776)) (node (lf 10404369013426366930962) (lf 118211393167559) (lf 16040927409) (lf 10404369013426366930962)) (node (lf 125905692598437) (lf 16040714439) (lf 3260687) (lf 125905692598437))) (node (node (lf 110512261243017) (lf 1369121227842879504) (lf 123709890863261) (lf 3219847)) (node (lf 12147925125) (lf 16980091067) (lf 57731139051561) (lf 117659958689846)) (node (lf 8117414157133615890572) (lf 99135754527527676485861384) (lf 991319) (lf 8117414157133615890572)) (node (lf 88859811120685952352403462) (lf 14027432137) (lf 3162407) (lf 88859811120685952352403462)))) (node (node (node (lf 106662426886276) (lf 97318121808009) (lf 12617996333166656798742) (lf 3244349)) (node (lf 87420906365063) (lf 103916265447589) (lf 14967070879) (lf 138548666662936)) (node (lf 118208171532423) (lf 12349472928) (lf 2056427) (lf 126457259802696)) (node (lf 18144022437905) (lf 1794243) (lf 139105000063164) (lf 18144022437905))) (node (node (lf 10134560903) (lf 3288703013) (lf 66526426767385) (lf 3195211)) (node (lf 1543675923) (lf 12416639145) (lf 123709957996704) (lf 12080021539)) (node (lf 101715094446217) (lf 125907571875973) (lf 16040911055) (lf 138553766936676)) (node (lf 10805780625) (lf 15906480325) (lf 3293443) (lf 10805780625))) (node (node (lf 40134926082057) (lf 3288719399) (lf 68725987057741) (lf 3457381)) (node (lf 99516071190675) (lf 1414164371881811994) (lf 131407277777095) (lf 136350717116456)) (node (lf 120407060603027) (lf 118210990497927) (lf 1071986469257216176) (lf 120407060603027)) (node (lf 125905692565637) (lf 1712209) (lf 3375385) (lf 125905692565637))) (node (node (lf 7379454317793297612932) (lf 1450159) (lf 139103053652125) (lf 86871082516496)) (node (lf 47830433718291) (lf 16980091061) (lf 16712016103) (lf 15772074038)) (node (lf 52228882882575) (lf 1044949476249747652) (lf 712759) (lf 52228882882575)) (node (lf 100616656707719) (lf 15101206729) (lf 3457321) (lf 100616656707719)))) (node (node (node (lf 10000343173) (lf 8560118009301034123428) (lf 122060220809366) (lf 3277119)) (node (lf 927828394321764486) (lf 846776247694688404) (lf 14966972575) (lf 123155772080156)) (node (lf 7895918115861830975622) (lf 1614019) (lf 13429788191944845393964) (lf 126458199326806)) (node (lf 53328528777241) (lf 5436448837) (lf 16779165918) (lf 53328528777241))) (node (node (lf 11208351879) (lf 7315234829) (lf 14967087323) (lf 3359063)) (node (lf 10134659219) (lf 136901614297241) (lf 1603340847951945796) (lf 14362001443)) (node (lf 828750302635278472) (lf 15369543813) (lf 16040714415) (lf 16643981419)) (node (lf 303139) (lf 8707854109071898083468) (lf 3547567) (lf 303139))) (node (node (lf 110511187370119) (lf 16040468655) (lf 123709890977949) (lf 3244397)) (node (lf 12147925139) (lf 1548349) (lf 1071984270166999206) (lf 117659824472116)) (node (lf 85837127663781805736230924) (lf 127008023044231) (lf 2056419) (lf 85837127663781805736230924)) (node (lf 1026919682362613892) (lf 53331750363153) (lf 3490073) (lf 1026919682362613892))) (node (node (lf 9887797121270329483268) (lf 1450129) (lf 53332690001951) (lf 138548129792016)) (node (lf 47830433718279) (lf 139100905971885) (lf 15638241481) (lf 14362894422)) (node (lf 86441664369572614550765582) (lf 1044949476249747592) (lf 2039992) (lf 86441664369572614550765582)) (node (lf 127005875298439) (lf 1761491) (lf 3244331) (lf 127005875298439)))) (node (node (node (lf 13221601413) (lf 483373) (lf 66526963769431) (lf 3195205)) (node (lf 44533509398541) (lf 101167352135830) (lf 6510321745) (lf 100066161770526)) (node (lf 10330320810210796666888) (lf 1613893) (lf 16980484301) (lf 125359358771296)) (node (lf 10805829789) (lf 7315497029) (lf 16779165918) (lf 10805829789))) (node (node (lf 1122313) (lf 12684992677) (lf 14967070931) (lf 3318163)) (node (lf 7748434236364146507923) (lf 101716973658265) (lf 130307766132901) (lf 1925155)) (node (lf 32437673631771) (lf 56630687899719) (lf 16040960233) (lf 138555109113976)) (node (lf 55528088969221) (lf 14027448519) (lf 3244301) (lf 55528088969221))) (node (node (lf 92919001325701) (lf 1071953480082833550) (lf 15101305037) (lf 3482023)) (node (lf 10268876933) (lf 11658900734477227950124) (lf 57731273498697) (lf 138550545711156)) (node (lf 6936696433977169445004) (lf 8486466157489704943750) (lf 1859763) (lf 6936696433977169445004)) (node (lf 56628003282983) (lf 15101206735) (lf 3490077) (lf 56628003282983))) (node (node (lf 112710479126669) (lf 12550856883) (lf 123710025162959) (lf 100065759117336)) (node (lf 118208171548823) (lf 1432179320012849182) (lf 16712016073) (lf 15435874371)) (node (lf 720663361889681550) (lf 745551) (lf 16980598971) (lf 720663361889681550)) (node (lf 26940786663461) (lf 14430134419) (lf 3178801) (lf 26940786663461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19323a0c279053d 0x18dc207464d8cd2 0x108409385cf0b76 0xaec14945bb88ee) (w 0x1d1624884148e87 0x165a31bc66b0c6d 0x8c19c47478ab2 0x163420184050a32)) (q (w 0x16323a4c3f90afa 0x3fc20b474b8af6 0x39c19684068e9b 0x1d4606482868e9f) (w 0x16422eec6690bb9 0x38420247538af6 0x1c940d386a88eab 0x1d6629a825e8eaf))) (q (q (w 0x1b3a3adc2c70af1 0x12a23aec2c70586 0xbbc3a9475f87de 0x1d8e29685988ec3) (w 0x1a9c35587658af6 0x140e28185788ecf 0x191a3b4c4fd0985 0xd3420c46478c92)) (q (w 0x19ec162868c8ed7 0xc94201475d8eba 0x1dbe2bd858e8edb 0x128a2d6c5ad0b8d) (w 0x8b2219c4330862 0xc9420545c784e2 0x1dce1f784b08ee3 0x177a3bac5190b25)))) (q (q (q (w 0x18fc31845b58b6a 0x177e11183810bf6 0x17ee06b827d0525 0x3a318c0d7001d) (w 0x68c1874777869e 0x88c2d985fc8ef3 0x1dee1fb84048bfb 0x10123a6c4950e99)) (q (w 0x19a4302477d88da 0x1c16382800e8eff 0x1e06237851f0b25 0x1dda3c1c6490c11) (w 0x158415047778632 0x1e1e23087528f0b 0x53e200814f088d 0x3660d480d90271))) (q (q (w 0x55a200c6a1001d 0x9d410c46a188a2 0x39c31847898a02 0x1e2e23587708c63) (w 0x15ca3c6c3f7082d 0x19a42f644d389a6 0xcac263478f8c0a 0x191433186288f23)) (q (w 0x1e4e2bd85968c53 0x42fb86610b51 0xba417b822c8cc3 0x53422e84468f2b) (w 0x1e5e0de84ba88bb 0x158a2d8c5b30b61 0x148c1c945b384fe 0xc642a9854d077e))))) (q (q (q (q (w 0x154c11e854a8f33 0x1e6e2a5852b047b 0x16ea3cec5830459 0x16dc2ec45bb81ea) (w 0x1e7e0cf830e8bb3 0x16a62d585a90001 0xc222d5c5d10251 0xea429547a184aa)) (q (w 0xa423d1c54d0aa6 0x16dc2f947a584f2 0x16de2db860a8be7 0x88a305c6610445) (w 0xb8c11645f78bee 0x181433485d08cc3 0x189e32686268c0b 0x18aa3d3c23f0525))) (q (q (w 0x1ea62ea862b8cbe 0x168e2d285a30001 0x17542d2c65f0bdd 0x1e76287879c8bdf) (w 0x174a2ddc1910b75 0x15ec2cc45d38cc6 0x1eae15986e68cc7 0x15d23d6c337098d)) (q (w 0x139c1014575855a 0x1e0c14347af837a 0x17742e847838bae 0x1ea409345dd82aa) (w 0x1ec619b840a8f53 0x1eba3d9c0c10811 0x52405f47b5809e 0x96404c47b781aa)))) (q (q (q (w 0x1ee603381388133 0xa4c330c2eb0cc1 0x1ef618f840a8f77 0x15323dfc3f7080d) (w 0x19823e0c5530752 0x1f0e187830b04da 0x45a2bcc4f50af1 0x8b23e2c0050006)) (q (w 0x11fc20a47c78a76 0x1f2e1fb84188f93 0xe43e6c10b0e09 0x1f46240859a8f9f) (w 0x1f4e177873d0cc1 0x1f5617282f10459 0xa4230fc6670c3d 0x1f5e113827b03aa))) (q (q (w 0x1e9405b80210e09 0x18c23ecc2790526 0x12cc26b46318632 0x4e400c82948fb7) (w 0x38414a47dd81ba 0x1f861f284b08fbf 0x12ba3f1c3df095d 0x11fc25747e58906)) (q (w 0x134414e47e787be 0x197c32744d18b32 0x4dc00b81328c9f 0x1fae00d84068fd3) (w 0x164a3f6c1f50539 0x52c0b147ef88c2 0x1fc60d8813282c7 0x101a3f9c5190b1d)))))) (q (q (q (q (q (w 0x155c2cc47f581c2 0xfdc3fa47f789b6 0x1fee12b85988ff3 0x154a3fec27d0529) (w 0x23ffc4f707de 0x1341b345b18b62 0x200e13786609003 0x7e2402c08f0155)) (q (w 0x166414e85350a5a 0x20260e88294900f 0x15ec2cc825b0539 0xbdc174822d1017) (w 0x1e9e3d3829485d3 0x462406c481082d 0xba2407c0050006 0x1e742cc42e984f2))) (q (q (w 0x204e19581d49023 0x1c4240ac295080e 0x69c1874425884a 0x20662308404902f) (w 0x206e17982e70459 0x896112822b05f1 0x95e40d82570cc5 0x135217cc55b0b31)) (q (w 0x186c2f2481d8966 0x166c29a879c8bcb 0x200c185481f8b3a 0x155c2644803861e) (w 0x9e413e81189043 0x26601b80989047 0xd6a1afc31906bd 0xc7425a435b8632)))) (q (q (q (w 0xd6618c8358896b 0xd7219cc3170671 0x1424295435d8632 0x14ae15387408a13) (w 0x79a28bc5070a2d 0xc541a241e78372 0xc8e1898322862b 0x1e6206cc2bb01b1)) (q (w 0xe3c3a442298452 0x16be2d78000868b 0xaa000c5a70001 0x173405a402b8b72) (w 0x169e2fa8222816b 0xb3a111c5f90445 0x18b41c042cf8c1a 0x173631783808b73))) (q (q (w 0x10d21c0c6330701 0x19ac2f144358c7a 0xae335802a8bc7 0x172205ac6690169) (w 0x19242e545c98cbe 0x175e32485d68b97 0x184a2f0c61b0bc1 0x19942e145f58cca)) (q (w 0x179e33285e68b87 0x16e22d3c6650b4d 0x199c32a45b98cca 0x633380008bf3) (w 0x88a2e6c6670b99 0x18fc31042238cba 0x16be31f85ae8c1b 0x1702308c6190c21))))) (q (q (q (q (w 0xe2400745c18c32 0xc6e18d800e8713 0x3a18bc317001d 0xc6400746138d66) (w 0xc7618e800e8633 0x3a1c2c385001d 0x1b1c007438f871e 0x186e37e800e8c33)) (q (w 0x3a310c6f5001d 0x1bdc007462d8e12 0x18ce371800e8c5f 0x3a31ec701001d) (w 0x1be4007463f8d02 0x195636a800e8c93 0xe4a007c695001d 0x1c1c9400d801a))) (q (q (w 0x2e0058392800f 0xa221a2c3870689 0x6f41424393837a 0x13dc19583788cbb) (w 0x752332c3ef0cbf 0x199e14a87a70032 0x1c12334c77f0cb9 0x1ce4003800b001a)) (q (w 0x40407d87048cd7 0x1a5612385908d03 0x1532359c1cb0ff9 0xa522a6c4f30a5a) (w 0xf7c25446c78392 0xfec18b46d5890a 0xc3a371c40b0eaa 0xa4212bc30b04ae)))) (q (q (q (w 0xa463eb827b0042 0x77e0ef81e50c15 0xa4a0f2c57b0b35 0x1062148c27b0522) (w 0x31c094460b8ab2 0x12341fe845c818f 0x42405f445d8afa 0x34c0a4827d07fe)) (q (w 0x426088829e81a7 0x1dba0a4c279054e 0x1bec25b848d8a22 0x88418046f58626) (w 0xa9c3d242ff85fe 0x1bde245866a8603 0x1be633181e50792 0x12dc25c81bf0645))) (q (q (w 0x1be41d985908df7 0x1d1237cc57b0ede 0x11a43b646fd868e 0x1ec02e80ac8e03) (w 0x14e02988048e13 0x1d2602080f1024d 0x1e660db84b90d75 0x1be23ebc04f024d)) (q (w 0x7c19c46f985de 0x3940b384090762 0x1c2402987048763 0x1c2622d866a80a7) (w 0x1f323fec0c1080d 0x14843b747cd8226 0x20960608128900b 0x1802413c19f0619))))))) (q (q (q (q (q (q (w 0x20a613385170bf2 0x145a415c2350732 0xe64416c5b90ca6 0x80a417c507046a) (w 0x141c4164831808a 0x169c2ff482d846a 0x8d428b483384ce 0xc8c2d886228a2f)) (q (w 0xa4a189c313002a 0x123241ac279054e 0x14b43c9448d85de 0x4443c648378dda) (w 0x5600a81289073 0xc2441dc2eb103d 0x42c316483d854e 0x80a41fc74f0226))) (q (q (w 0x1bca420c1b9036e 0x5243b34837906e 0xa62422c8371087 0x1bea3e9c2a70fa6) (w 0x196c18a851706ca 0x6fc2d886230c4a 0x13c19143158402 0x5602280148c4b)) (q (w 0x4a409380af0b61 0x1a6a057c201037e 0x20da34dc2ef05da 0x15a41308565107a) (w 0x211241bc5a108e6 0x12543b348458aca 0xc323b3c8450aca 0x9840cb81870d36)))) (q (q (q (w 0x211e24a86aa908b 0x145a424c3970645 0x14b42a9484b8732 0x16842b48766909b) (w 0x213e02782028ecf 0x196c2d180af1061 0x3b400048318ca6 0x6fc429c12710a3)) (q (w 0x145c1cf84bb0402 0x8d413386010bf2 0x17643a486430c9a 0x214430045f98c96) (w 0x8040df8267024e 0x19342fc84b9045e 0x192c2ec87490c86 0x1c1c17786f48bf3))) (q (q (w 0x1bcc177876e8deb 0x80409480c10fa6 0x145c1cf84bb0376 0x193432585d90a22) (w 0x1d94376439f8c86 0x20943e948518de6 0x12e40dd82010fa7 0x5dc0768831073e)) (q (w 0x934128824f04a6 0x19342f285f30bf2 0x192c2ec87490c86 0x1b0c2468798873f) (w 0x190c32686f5073e 0x12363a48852873f 0xf4417e808d02ed 0x17e605a88490286))))) (q (q (q (q (w 0x21240b883d10119 0x407685f90162 0x1e922fcc61f0322 0x10d2321c2a705de) (w 0x17fc41985b9028a 0x190c39d45b984ce 0xee41dd802a8c87 0x17e407886430b72)) (q (w 0x17442e785d90bc6 0x17fc2fa85c3091a 0x6fc1cb82670c02 0x6ec117820103fe) (w 0x64441584b9096e 0x2be3a480ae8057 0x5dc07680f10b51 0x6fc05785cf0bc6))) (q (q (w 0x49a057c6570cb6 0x542d180ed0c4a 0x1142d440158e92 0x5dc10180ed01e2) (w 0x173c2ea85e30b4a 0x183405784bb002a 0x212c32986590cae 0x3ac29540158732)) (q (w 0x173c2f18177015f 0x12e40dd82010fa6 0x9441278253002a 0x128c37a802b049a) (w 0x99a015c191073e 0x1f4c246824d0c02 0x6ec1178201037e 0xe5e1dd808c849b)))) (q (q (q (w 0x99c10f82fd02ee 0xe6630a85c50c06 0x185c133821f05f9 0x2342e185ad0bfe) (w 0x2c40b981710776 0x48c02283990b52 0xf62058c749024e 0x5d21bec37f06fa)) (q (w 0x55c1be8147072e 0x80c17e804f023a 0x79c10f82330462 0x180c31a85eb04ce) (w 0x16bc30a85c50bb6 0xa8210fc0ed0b52 0x11410181db054e 0x9e405880eb043e))) (q (q (w 0x1da058c74910a2 0xdf40a381570736 0x176c307863505be 0x47407685a90b7e) (w 0x5dc0ba804f008a 0x94412782530406 0x9340588221043a 0x2c63a488510506)) (q (w 0x47638387650dfd 0x17cc2f285e10161 0x128c01586510bb2 0x214408e8191073e) (w 0x1b0c3b286bc8057 0xae21685650056 0x3ac2b2852b10a1 0x2c632585d9024e)))))) (q (q (q (q (q (w 0x1c005800d0c65 0x79421b83b30922 0x1bbc17787530ede 0x5b421a411d8de6) (w 0x49a00ac82f002a 0xbf2057c11d015e 0x5c416682230c2e 0x1874424414782ee)) (q (w 0x3c400a85a3096e 0x6fc321814701da 0x5608e81bb03fe 0x194c21a81450b4d) (w 0x12e4283884b105e 0x19342f186f5002a 0x2bc2e885cf0bb2 0x128c1eb809d07a6))) (q (q (w 0x1240c8842d0162 0x56015826304ca 0x1b0c17782a70611 0x15a4130811d002a) (w 0x562d088370ece 0xae1ce83a10979 0xa7204ec2351051 0x2c613c80af854e)) (q (w 0x141c28b85fd0cb5 0x5c63b0873a82db 0x5d6153869b0531 0x22418a80b50182) (w 0x1e416780a105fe 0x17d430885c105c2 0x194c32d844d0862 0x145c0b6882d013a)))) (q (q (q (w 0x80411781bb0506 0x1e6326811d037e 0xd92050c8430239 0x170c191808d004e) (w 0x99c30085ff0c3e 0x10cc0a185de804f 0x3040618174811b 0x22418a808d016a)) (q (w 0x12dc0508147004e 0x18ac322856500f2 0x175c32685e30b92 0x17442e785d50ba6) (w 0x11240b8842d024e 0x6fc100822f0376 0x14ac08e4027823a 0x944129817680f3))) (q (q (w 0xe741d084b6811b 0x1594050808d004e 0x17442e7864d0bc6 0x10b403c80eb024e) (w 0x9e2b4849f0402 0xd94300861f0df5 0x22c1de809d04ce 0x1594050808d028e)) (q (w 0x19342f1862b093e 0x49c2e885cf0baa 0x5c4216807901d6 0x1672045c37b0892) (w 0x15a404540b58a5a 0x9e1178201004e 0x12404481e70405 0x194c0a3809d0bce))))) (q (q (q (q (w 0x28411a8517011a 0x169401585650972 0x173c2ea864d0bc6 0xae22481710ba2) (w 0xac09180c10ef5 0x1e2015c449085a 0x1274013802b01d6 0x9e00a88450ad2)) (q (w 0x1c1a015c7610d85 0x112401580270ec2 0xfdc2044015802a 0xae0278364804f) (w 0xd9a044c025062d 0x168400a408b87ae 0x34005861a802b 0x198c0f283c9000e))) (q (q (w 0x1dbc3a9851f08b2 0x1cac2d0872f05de 0x20e200ac015013b 0x169410240c3892a) (w 0xa7409381db0baa 0x17b432684ba8287 0x5b60cf8152828f 0x5c61fb80e50811)) (q (w 0x1e607580f300f1 0x1c4c3a083f7107d 0xc220bac2a705de 0x20d401081d50472) (w 0x47415381750602 0x101c1d6847082eb 0x7f42b4817482ef 0x14cc3c941758b42)))) (q (q (q (w 0x202c0fc41bb8922 0x14ac05886ab0226 0x133413c82a70292 0x2862b480a1023a) (w 0x1e40a140b183fa 0x47203cc2a704f2 0x13c05880790ad2 0x5421685a102ea)) (q (w 0x1e617b8804802b 0x282058c2910459 0x540c881fd0b42 0x6040ac80a8802b) (w 0x23c005849307c6 0x9cc186408f821e 0x272050c19f103e 0x135a00ac01509ca))) (q (q (w 0x207a04ec53103ea 0x18ba087c83d04e6 0x1c6400680070016 0x4742998598823b) (w 0x1dbc1d981e5086e 0x1c7417787610af6 0x14a00ac0150b42 0x155c2cf4143833a)) (q (w 0xd34296814989aa 0x35c3d3881482b3 0x10620bac74f04fa 0xdc20c0c34f0226) (w 0xbc33583e7064a 0x1bf420a84190916 0x2c20cec34f07ee 0x14143e040b18f2a)))))))) (q (q (q (q (q (q (q (w 0x1f64330830703ea 0x1244403866b0b2a 0x200c14e81130916 0x9e4153852b021e) (w 0x3cc3d441bf8e72 0x15b439941ff86ce 0x167410ec52d0403 0x6fc110c6f1043f)) (q (w 0x5438d847303fa 0x175431583668447 0x3cc33a812707ae 0xec418f86a90356) (w 0xfdc1768171104e 0x10ac22484510d32 0x11ac1d841718e22 0x12e2118c2ed0356))) (q (q (w 0x8be3268235045e 0x18040b981450b99 0x8bc419826705f6 0x128c1eb83d107aa) (w 0x174c2f18645011a 0x3cc09385d10b9e 0x125410f408d8856 0x9840b8808d0d52)) (q (w 0x139c38187370d82 0x1bc4388804f0e5a 0x2042046c1fd037e 0x136a0a2c27304de) (w 0x155c2c0866b06a6 0x5ce40f85970a46 0xecc2cc85590805 0x122c248866b075e)))) (q (q (q (w 0xf3c399855102e6 0x81425181db03c6 0x17542e985a50c8a 0x5ce273821d028a) (w 0x3cc35484950b39 0x5140b88173024e 0x139c215808d043a 0x1bc4388804f0e5a)) (q (w 0x1cfa046c1fd037e 0x1c6c111808d0df2 0x39441a408d802a 0x11a4335417185da) (w 0x804278815882e7 0xdc400b866682b3 0x1f3c335832907ce 0xa7424584910826))) (q (q (w 0x9e4153810f0a56 0x13c429687c0837f 0x8040f1c52d028a 0x56424584910cd6) (w 0x1c6c0fe81bf0de2 0xdda046c08d002a 0x19aa0acc4f1069a 0x1c220dfc3dd07ce)) (q (w 0xbb41fb83b10462 0xe2403d80a8840b 0x116c047809107c6 0xfdc1d882050462) (w 0x9dc06982ed0e72 0x23c1f88052811f 0x1aa433a80d304ee 0x65c0c8819b0d32))))) (q (q (q (q (w 0x5438d808d030e 0x14e1568576802b 0x101420383ad0671 0x23e00280d7011b) (w 0xce2069c57f0b1d 0x101c1d68205800e 0x155c26b421d880a 0x87e277852d0b2e)) (q (w 0x87c29684d30291 0x51c420414989de 0x13bc2b94147836e 0x88e2eb811e843f) (w 0x8b2118c5ef024d 0xa52119c27304de 0xaf42bb42358ab6 0x94624a881e849b))) (q (q (w 0x12d2129c3f70e9d 0x35c20342678a1a 0xb3e1ff831a859b 0x1e6a00ac24d0029) (w 0x14d42cc42df8a66 0x147c234874a85c3 0x22e025808a85ef 0xbee216842b0e21)) (q (w 0xa7217ec3af0671 0x122c20a42ff83d2 0xc561e3835a8603 0x104c1ac4329899e) (w 0x12ba1a6c03b078a 0x26a1b3c48707b6 0xd7a1bbc3cb006a 0x14642c6437b878a)))) (q (q (q (w 0x6c2b087f486fb 0x414099437f8fba 0xe662968144872f 0x15521cec03306b5) (w 0x150c3b7439f8a36 0x198c29a881b0612 0x4143c284188743 0xee602b831a8763)) (q (w 0x105c1ddc3c506b5 0xbc09c43bd8832 0xcb440943d38266 0xa543d381d487ab) (w 0xbe617c829c87b3 0x7e21edc1f50a76 0x11b43a944318072 0xfdc201443385ea))) (q (q (w 0x11361958402886b 0x582246c25503f1 0x12ba0bdc17902f6 0x12cc2b1449387de) (w 0x100c0118404893b 0x12d60d884aa8047 0xa64149827d0111 0x12de29a859c8113)) (q (w 0x12f6071832d0815 0x133629c834909a9 0x1d32267c52d0b2d 0x12142ce44d387ee) (w 0x4ca283c53309cb 0x14643b7450d8346 0x150e2b486e08a2f 0x164a2cfc24303a5)))))) (q (q (q (q (q (w 0x19c09a45a785ea 0x16be29c84da8b5b 0xa622dcc2f50b21 0x101a2e0c1cb0572) (w 0xe6442645c38656 0x1736244859c8b8b 0x174e29984970b39 0x140a179c2f30b1d)) (q (w 0xf8425742c98592 0x163e2db86508a07 0x16de20b83c50831 0x15da2edc4ff0ae5) (w 0xeb420342c7858e 0x5dc20245df880a 0x178e162857682ef 0x102a2f2c3530e89))) (q (q (w 0xfdc20a45e788be 0x105401d84168bd7 0x10622f9c3f70bdf 0x6b425545f58072) (w 0xa3e14784c48bf3 0x17f628c851f0671 0x17fe02a82c30431 0xde2300c3f70e01)) (q (w 0x14cc2ce460387ba 0xd461a883748c1b 0x2032307c5590bdd 0xfdc226461187ee) (w 0x185e1fb87548c2b 0x1876070832b0815 0x2fa30fc56d0dfd 0x3f4067827d07fe)))) (q (q (q (w 0x189624084a8817f 0xfec202463587de 0x19161fb876a8c87 0x34a135c26b061d) (w 0xfec2e140d38a32 0x195e23d84aa8ca7 0x19661e083c30b39 0x163232dc3f70f91)) (q (w 0xea4201869b8ab2 0x6c425746ef874a 0xb0616085768deb 0x1be60d684630961) (w 0x150c381821f0c3d 0xe9c37745438dc2 0x1b861ff876a8c3f 0x2b2377c0db0ef5))) (q (q (w 0x14cc33146fb80fe 0x1c061ee85528dff 0xf7427b832b06dd 0x7f42824707868e) (w 0x1c661ad84148e13 0x177c238838b086e 0x1cee1fb86fc8e57 0x1d2640d857b05c1)) (q (w 0x1e323a6c3fd082d 0x15742614767820a 0x131c2cf84c28ed7 0x194a3c2c55d0b3f) (w 0x1184201465381a2 0xc401983b08f2b 0x72c06782948763 0xe0c1ef82de819f))))) (q (q (q (q (w 0x105c1ab82ce85bf 0x9a42e342cf8836 0xf1c019835e8b8f 0x74a3ccc36f06f2) (w 0x1314261823f004a 0x14643ba858d0aae 0x2c006863e847f 0xc02345c68b000e)) (q (w 0x117c3b6430187fa 0x13c19f85ba8edb 0x1e9608284188f37 0x6e60db81b9109d) (w 0x14aa363c0e70d8d 0x1ae23e7c29d0072 0x1fcc05847d38b42 0x1afc174880b00f2))) (q (q (w 0x184a058c57b04f2 0x7bc06b87d98d8e 0x1f7615482790542 0x2dc14e80390fb1) (w 0x1f6615482790fba 0xaa413c86bf0f75 0x9e415482ff0fb2 0xbfe2ac85988553)) (q (w 0x1f6a3ddc5650d79 0xaa405847d983ea 0x14c2b386c08163 0x1ae4240810e8553) (w 0x1adc02986c10b42 0xec409b40538552 0x14c05886c28553 0x158414a4053854e)))) (q (q (q (w 0x2c00686128163 0xfdc2e14613800e 0x9342b486c08d73 0x1ee2029c0530d62) (w 0x5d23edc1b101c2 0x14b43d1417587f6 0x20160ca81288fbb 0x202e26b83c706b1)) (q (w 0x1c0237cc3ef0df1 0x9fc14e47018a66 0x20462ac8408901b 0x15da3dec0c10f79) (w 0xf0425848138566 0x15bc40986b0902b 0x1ac2412c5670d82 0x6e433c82b70ada))) (q (q (w 0x1ff20dcc6070b4a 0x6e40a38289063e 0x1aec35a86bd009e 0x13d427f84ef0cf2) (w 0x15dc2b982c709ba 0x6dc2f186ad07ee 0x209435b80530d5e 0x51e35f861280a7)) (q (w 0x1dba0dbc0fd0dc1 0x122c40d81470a3e 0x198c0f285350a66 0x51e41286b70d7e) (w 0x6e628f83e90aa9 0x1b0a15bc2f50f01 0x14b43dd4147828e 0x209435b84810b3a))))))) (q (q (q (q (q (q (w 0x1b043e980530d82 0xdda029c14700a6 0xfdc2db414782fa 0x33e15f80ce82fb) (w 0x22a1a2c4590689 0xe3416f408b8856 0xdde153880285bf 0x33a1c6c0e10dc5)) (q (w 0xfec04740cf84fa 0x8fe27a823e811f 0x12ee144858f0975 0x177c01284c10671) (w 0xc6a260c0e10fea 0x158400c866700aa 0x159c2b587328c27 0x1ab62bd85628cf3))) (q (q (w 0x1982357c3fd0839 0x6c409c46b1896e 0x19840f6872a8d6b 0xc1c1c8880f042a) (w 0x8c09a81770346 0x9e402f80030272 0x72414c82ed05de 0x1b1c2b0874f01c2)) (q (w 0x11c420441ed8576 0xe141c783170d6f 0x10dc19c84088d77 0x1aea35ec499070e) (w 0x1ada309c0e10c26 0x15a437346b78672 0x15bc38d46bf8ace 0x1afc361c6f10d83)))) (q (q (q (w 0xe0c1c586b68d7f 0xfe429e84988d6f 0x1b1e2b185990b36 0x1b1a35bc6b70d79) (w 0x20ec35b85590aba 0x1ade33082ed05de 0x192235ec1eb0429 0x33c04740fb81f6)) (q (w 0x3841e987b90c92 0x5dc21b86b0819f 0xfec1c6829305de 0x1c8c070800904fa) (w 0xaec0f680cf0352 0x19841838758871b 0x171c18446b18e46 0x1ac4149827b0dc3))) (q (q (w 0xe401a80cf0e46 0xaec0708055026a 0xd60f6838d0c92 0xce416487390dc1) (w 0x158413d85df080e 0xaec07085c10526 0x15741fb86c6819f 0x8b428084c10ab2)) (q (w 0x4e40d182c10e72 0xbac15d80e10426 0x7b4067828d05c6 0x8642ff86128593) (w 0xbb417781ed0576 0x83c09c438d8396 0x19c04744c1860e 0x13040e58219071a))))) (q (q (q (q (w 0x1e8a1c6c0e10576 0x1ce42e0c22d04b6 0xb24260838d0eb6 0xbac15d80e10396) (w 0x7b406782e305de 0x171c35e822c8593 0x5dc35d839100aa 0xa54260c56104fa)) (q (w 0xbbc17182ed0592 0xaec07080cf05d6 0xbb426040cf83da 0xa5417582ef05c6) (w 0x7b415d80e10532 0x130618d86ba8593 0xfec0bb83910b81 0x7b417782e30982))) (q (q (w 0x83410481c30396 0x82c09a803901b2 0x82615d80e10592 0xa4c04487f91045) (w 0x4d40d180390412 0xaec070820b0272 0x1543c442098592 0x177c20383170672)) (q (w 0x384149856104fa 0xb240e581ed0576 0x1cf435b420b8412 0x7b408187890b42) (w 0x33c177828d006a 0x4d409c81a30396 0x824105838d0426 0xd615d80e10592)))) (q (q (q (w 0xd42608789011d 0xbbc176838d0426 0xb240e582090416 0xd615d80e103da) (w 0x33e33781990d21 0x33c0c681930cd9 0x136c28587c6819f 0x66640a84aa8327)) (q (w 0x12b20e5c4810839 0x23a0f6c3e908ce 0x106a104c0d70d66 0x77a017c02f0066) (w 0x14c2d141df80a6 0x602980008417 0x16a2106c0530b61 0x14c2fb421380a6))) (q (q (w 0xe3602988328593 0x1262029c0530625 0xf5c33b4313886e 0x54c0b243918e26) (w 0x13060028021003a 0x90e12182390a9d 0x34003800b0c91 0x8341c0454f8e46)) (q (w 0x10dc1e4868a8703 0x1d841d9881f0cc6 0x1e603c82ef0ede 0xdc22d1c1ab0619) (w 0xac414f45a9874e 0x17062b081050b63 0x20222fbc1cf0995 0xdc22ffc0dd0556)))))) (q (q (q (q (q (w 0xdc6196840b002e 0x81a309c4eb09ad 0x414150466d837a 0x1a460c781268cdf) (w 0x1ac60d88481095d 0x1ace2f983f70e31 0x142e285850f0b31 0x143e14e8431053d)) (q (w 0x9e429584310539 0x1ade3ed80348863 0x12c235dc4490f79 0xac41cb46bd8366) (w 0x3f40688134872f 0x9e415587de8d8f 0x1b8e1fb87948dc3 0x1b9e23083f70045))) (q (q (w 0x4c2391c1050545 0x17d2098c419073a 0xf41ad439d807a 0x10c615384308beb) (w 0x1eda395c0c50701 0x1ce61fd8281020e 0x78616481e10425 0x132a39ec0e30f61)) (q (w 0x136a1b4c36d06d2 0x14b42e6436d8826 0x81c12781e68b9b 0xbc440f41e78406) (w 0x15c31640a18142 0x1d6e15882a28eb3 0x1e633e80790d1d 0xb220f3c5e903cd)))) (q (q (q (w 0x14b440e426384c6 0x99413145e989d6 0x146427b84ca84c7 0xa1616c828484cb) (w 0x184e259852d0c25 0x130a33ec2b10539 0x13ac26147618aae 0x149e29381d28f03)) (q (w 0x8b23c0c4b30f01 0x142c3d1422d8a16 0x198628586608f13 0xdda3d1c50b0fa9) (w 0x142c40d43778a16 0xba628582e88f63 0x1a3dbc50b0f85 0x142c00540078a16))) (q (q (w 0x36285800c8017 0x81210ec50b0439 0x142c1d042058a16 0x8ce28582328743) (w 0x95a3ddc50b1005 0x142c2e342578a16 0x1ef628587dc8b8f 0x1952285c50b0e91)) (q (w 0x343164655800e 0x34005863c8e93 0x2c32a47c3800e 0x14742654655801a) (w 0x18623e3c4f9038e 0x1d2230cc007001a 0x12623a4c0070016 0xf260f286630792))))) (q (q (q (q (w 0x1f4e1f785010aa5 0x76230cc00b0c31 0x76610a821909f2 0xc3227cc5190ec1) (w 0x41c38247618466 0x202c26c4107821a 0x1a0634087408fab 0xf861f083eb0cd5)) (q (w 0x15421f5c4870cd5 0x123c33545378a6e 0x17c02a862c8e83 0x146c19384ca8fb7) (w 0x11ec242866a8fbb 0x125e24b87408fbf 0x1e8c17885350f11 0xde41df835e8e83))) (q (q (w 0x181409147fd86ea 0x202e1f484b09007 0x1bb2407c3e70aa9 0x19aa40ac56b0ade) (w 0x136a40dc45508ca 0x151c0a244db86b2 0xa743d0850e828b 0xaf415986d28a1f)) (q (w 0x13ee27d85728567 0x19aa092c6050249 0x149c2634547886e 0x74426345278986) (w 0xf5c251432f865e 0x79421b83c88da7 0x2c31043c98ea6 0xa2a310c00d000e)))) (q (q (q (w 0x34c11947a18c0a 0x208e290822c81a7 0x209627784f10e21 0x166a414c4e10971) (w 0x147c33185330a8e 0x151e2bd876f0b22 0x163229fc53f0cc5 0x49a237c52508de)) (q (w 0x7d4152482b8082 0x1f6629d87d8905b 0x54a417c07f076d 0x97426d44438886) (w 0x1aba26dc0950126 0x9e42ff46af8916 0x1f7627b87dc8bff 0x1ada3cbc4e10f2d))) (q (q (w 0x13c426646b78576 0x136e12c84da899b 0x208a3a0c2f50e81 0x15fe2c885930afe) (w 0xfaa411c55b0549 0x17fc34043eb88fa 0xfac25642ab8556 0x1c18e43eb8342)) (q (w 0xe4a340c00b001a 0x200c14448318efe 0x11a430c40ef81de 0xfec3be428988b2) (w 0x20c42d5477d81aa 0x1eb4010840a8b57 0x1a543a54831866e 0x38c0b346958af6))))))))) (q (q (q (q (q (q (q (q (w 0x2440c2474b80f6 0x13b43c84091890e 0x7d441141858966 0x5ce22c81729067) (w 0xce241ac3af0805 0x3543824837874a 0x109621384249073 0xcc4005800d062d)) (q (w 0xc6c204483b866e 0x2c0038205001a 0x600081e6840b 0x320f3c0f71055) (w 0xe1c24c482b829e 0x37c324483d8706 0xc5c3ca483f81a2 0x1c00688418636))) (q (q (w 0x6641a283e90016 0x210e23087730962 0xa2a422c3390f29 0x1dac2e1478f8f1e) (w 0x1dae28c832b09ee 0x212622c83f90805 0xf222a3c50b0a8d 0xf2624d840d0a16)) (q (w 0x212e13a82c30611 0x213e13a82b90611 0x214633a804b0e21 0xbf2356c27f0d59) (w 0x1e0c0914853800a 0x123c2b587c290ab 0xbdc3b281e50ba6 0x3a420443c98792)))) (q (q (q (w 0x34003800b0636 0x15ca292c5251076 0x200c1c947c389ea 0x4a2401c0c9032e) (w 0x215e06487a18f42 0xd922dcc46d0b71 0xebc20547a98f52 0x1d4e2858752875f)) (q (w 0x118422c86ff0a9d 0x3a222cc2f70ea6 0x6c44214859801a 0xf261e484589087) (w 0xfa4102800710b1 0x1dcc2588199068a 0x210c23082f5060a 0x11662c7828a840b))) (q (q (w 0xb9c3d882330a6d 0x163e23d84ce8a6f 0x15fa3a1c0e10e85 0x108c341457f8f62) (w 0x8c4224423884e 0x14f4272468388c2 0x211605b80e88a7b 0x5921f2c3e50951)) (q (w 0x155c147416d82da 0xdf42bc8775047e 0x1a0a11fc4f50a32 0x1fbc2c8851f0ab2) (w 0x1e52102c461040a 0x118441d85250d36 0x11bc005831a851f 0x1e543be873d0ab2))))) (q (q (q (q (w 0xa3e230883b051e 0xe4a063c045018d 0xcac1b9405380a6 0x1c18d437389fa) (w 0x149606f878488df 0x15e61bc803306dd 0x1a086c10d0549 0x103a34dc3dd07ce)) (q (w 0x43207bc0f70686 0x120420a410d83ee 0x1354114822c8687 0x155c2c08583013a) (w 0x27629683990b32 0x8a63e885590685 0x1dba3bec0e71011 0xba62ba82e90a7e))) (q (q (w 0x782297c52f1039 0x149420141dd83ba 0xe8c03b41e18816 0x205c171823280ef) (w 0xfbc1a243a38616 0xa921a2c4550952 0x11e41a24455807a 0x12a623d859a868b)) (q (w 0x13c3d7824f040d 0x124348424f837a 0x140e23f85028a4b 0x45229fc60b0b19) (w 0xd4c26a45758006 0x6cc055458d8a72 0x101c21c84708c17 0xf430944398816)))) (q (q (q (w 0x15842ef46138bd2 0x1e7416884d08d23 0xc3c185823b045a 0x9fc119423b87b6) (w 0x1244245865485a3 0x134627a859e87b7 0x4143b383bb0831 0xd6c20e43bb87ee)) (q (w 0x16742ac85330b3f 0x117c3f046558b36 0x107608a841c8ecf 0x12aa3cac3a70955) (w 0x202623c87e188a6 0xd6c40bc3c70b39 0xc64114481d8902 0x216623184028453))) (q (q (w 0x17ba42dc47f0bdd 0xf2439f447988f2 0x1af61f986bc90bb 0x1f3a42fc0df080d) (w 0x81a3e7c279054e 0xd4c29742078462 0x218619587848a5f 0x170a136c26d0f45)) (q (w 0x9fc116486190c2 0xf1441d4863853e 0xfdc1678419086e 0x13c11887ae859f) (w 0x11ac22d80068463 0x1f261a987c8878b 0xa2a432c45f1015 0x54a433c0c905ba)))))) (q (q (q (q (q (w 0xfec1664153887a 0xb6616c81dc859b 0x12ea154c2b10551 0x10ac3eb44bb837a) (w 0xcb6196885e8faf 0xc6242fc45b0809 0x203a434c0210172 0xe2c238480f8a46)) (q (w 0xcc42f3486b8706 0x21b612e809a8bcf 0x3a22d4c35f0b51 0x2114046486f8006) (w 0x21ce23185f890e3 0xd0a43ac4810b39 0x12042ac860f0652 0x21d424085730b36))) (q (q (w 0x18a440048758bb6 0x15dc36e46298946 0x21de3d1830c9003 0x2004159856f0dad) (w 0x125405048798dba 0x13bc3e083da8143 0x52629681490732 0xc3a168c2d10611)) (q (w 0x15b436d43db8352 0x1b7440082b30292 0x14c43c4414990f2 0x1e8a159c7a305e2) (w 0x1e7c0cf830b04de 0xc3c136830a89df 0xc2e1f3839e84db 0x34e13787b101a5)))) (q (q (q (w 0x2e420b84410ac5 0x2f42b140b9816e 0x1014203843b059e 0x2f625983f70172) (w 0x20ec167c51b0f01 0x2f600280bc873f 0xd621e6c3cd10d9 0x1b621acc5e90c26)) (q (w 0x1d1c3a246138b42 0x1d1e1e183bf0db3 0x168a1dcc0610771 0x13ac29745a384ee) (w 0x1e061ab84188a5f 0xa86140810b0541 0xdce02c834b06e5 0xc623cfc0df0fd5))) (q (q (w 0x17ac2f9878d016e 0x2006004886e8fd7 0x1dea436c337004d 0x21be1fb80230fd6) (w 0x154c2cb85830b8d 0xa9404c817e8b8f 0xc8a04cc27f0296 0x3c410940118022)) (q (w 0x1e742b140ed81da 0x8ac259827907f6 0x35c14b422b844e 0x8b40e684c5048e) (w 0x8ac13c84b303ea 0x9e405b82a48647 0x91c14b43238646 0x8b2123c1cd098a))))) (q (q (q (q (w 0x8ac19182470fb2 0xc5a115c2790966 0xc640e884c70f5a 0x12cc26b84d503ee) (w 0x1c2a115c52d0456 0x109438d8423085e 0x8ae275822a848f 0x16ba14bc83b0985)) (q (w 0x20020fbc1f706aa 0xfe4203840308b6 0xd560d985028647 0x84a211c0c91009) (w 0x1062063c0c703ce 0x117c33541e786b6 0x8dc03b441988a6 0x8de08d824680ef))) (q (q (w 0xf92048c1a50121 0x160425441a588be 0xf961fe8478848f 0x1d1a185c4f70615) (w 0x40415444798922 0xaa624886d88203 0x3ba254c4e10975 0x16dc09840ef818a)) (q (w 0xd7640e835c8263 0x163a167c327059d 0x95426b44c58b02 0x1b4212ac5570f3a) (w 0x18ca263c71309d2 0x135618c831b0f4a 0x26004810b0b3d 0x192226bc2dd0ea1)))) (q (q (q (w 0x17ba281c0fd0206 0x354321458f8902 0x120c3ca87e48b3f 0x16be1e486d08907) (w 0x18222f7c47d0fc1 0x12040d242238446 0x19b6273866c8c87 0x111a36cc3370f7d)) (q (w 0x11320a6c14d08ae 0x1f6a223c3f908a6 0x1d6222bc0670412 0x123c2cd474780c2) (w 0x115c35a47518b02 0x4d222bc2bf006a 0x15bc37947598fb6 0x1b23cac0310546))) (q (q (w 0x1df43ca862d0ca6 0x4cc0d781350cce 0x131c1c886288f2b 0xc7c22480570e26) (w 0x1e7c3fa87550c5a 0x11dc3ca856104fa 0x6bc0d186770d56 0x1b440998135030e)) (q (w 0x115c3f88727083e 0x9f6160873e8347 0x10dc2cd41a38346 0x10dc21d859a8723) (w 0x159c13e441f82ee 0x40c07e862c84fb 0xfe42298754898f 0xaec22b83d88ac3))))))) (q (q (q (q (q (q (w 0x1a442f3840b0666 0x1f8a1ecc0e108be 0xf643a484850362 0x1c721ecc7270ac2) (w 0x4e41bf84c704fa 0xdfe15d80e10266 0x4d42d681750e8d 0xba22bc2bb01c2)) (q (w 0x6c0bb806d086e 0x1c7430b87f907ee 0x126c0d781a90346 0x38409a837f07b2) (w 0x1d6200dc4570576 0x6c07082bf0412 0xfdc20f401b88ae 0x36413e871d0c2e))) (q (q (w 0x4b41ec849b01c2 0x2c200dc37f0036 0xbe070879f0032 0x68e12483b50a11) (w 0x23208ac0050229 0x1492104c3f70fd6 0x643c842498bb2 0x52213ec55d0f0a)) (q (w 0x69c3b941498ae2 0x1b742b386d6857f 0x13ac04e437f8292 0x8b43ce85b2876b) (w 0x1674240861287b3 0x1d9436f81490dba 0x103a1bfc37f0a5a 0x159436d440f81ea)))) (q (q (q (w 0x5260a486dd06fe 0xdfe13a84f31099 0xbbc06982910465 0xaec3dd40d384ea) (w 0x114c242811c8523 0xa440a4441f895e 0x66432b811c8523 0x114c08e44579016)) (q (w 0x107a263c3df074e 0x107e22b84c708be 0x1c5a22bc6610291 0x1c743b284c78aca) (w 0x107e20f87150b42 0x79421b84690239 0x1712234c7530dfe 0x472278c3ef09e2))) (q (q (w 0x12142ac8551106a 0x2d42cc84a7094a 0x1c5c262852d0732 0x1c742d087150aca) (w 0x52208ec41f08d2 0x216c005441f85de 0xb4c11643e587ca 0x129e24886f685a7)) (q (w 0x5222b0c1030f01 0x9340a442c18582 0xace18182b2849b 0xc0e26b86050845) (w 0x87c372856d0e1d 0x47a2d6c5db1026 0x11f40a6418f831e 0x122c0a78776829b))))) (q (q (q (q (w 0x122c3a6414f8b02 0x16ce22f877088fb 0x1efa1a5c34b06dd 0xf2c0bf45c58112) (w 0xa9c0a4417f8306 0x179e240881e8307 0x1422168c2d10a1d 0xd1c32d450f8766)) (q (w 0x91c0d28006868f 0x131a0d2c3470902 0x9cc40743478ace 0xdc40f1835e898f) (w 0xc1f7838308be 0x141c00341a5834a 0x18f20d2c1a5048e 0x3427883718aca))) (q (q (w 0x181612385070016 0x18121bbc3770291 0x42c1c24605834a 0x21143e781168217) (w 0x16cc15f81b1016e 0x184e37c845f0ece 0x182a314c10f0291 0xfec3b6460b84ee)) (q (w 0x16cc0d8852b01d2 0x190c30986f90ece 0x1c2a0d2c1a50c0a 0x18822d9c1a50ace) (w 0xd742f54605848e 0x181423f87c906bb 0x18921f2c3f707ca 0x16cc1f283e908be)))) (q (q (q (w 0x183c1ae41a5834a 0xd7624087d1016a 0x1c4a11dc23b0139 0xe743ad43e58b42) (w 0xeee1fb81050776 0x52223fc5050f11 0x1594387417182e2 0x214c0b645b38eca)) (q (w 0x156422282d50812 0x1e8c0b1416582ca 0x58e0cf826f0466 0x69438685b307c9) (w 0x213c1cc848c85ab 0x4ac0bb43e58612 0x20f402e810a8257 0x13dc0d18509014e))) (q (q (w 0x6d41f885530aa2 0x5e42ac84410256 0x1eec087852b100e 0xbac1768279054e) (w 0x7cc0f482e30466 0xa74330825b04b2 0xa7202ec279054e 0x69402e87cf07ca)) (q (w 0x52413c82a705aa 0xbbc069830880bb 0x1760a482a700ba 0x1c52069c3c908d1) (w 0x32c395410b8792 0x14e41a982a8821f 0x54e0a9815e834b 0x7b4233808502f5)))))) (q (q (q (q (q (w 0x2160a681a1000e 0x5220a6c53909c9 0xb6c16c415f8b8a 0x59a0bdc29b0a86) (w 0xfe442f416d82da 0x38607081488343 0x11ba072c0e50291 0x13c2d541ed8016)) (q (w 0xa9e092839284b3 0xa9a154c0cb008a 0x3140bd42a7809e 0x3cc0c882a70462) (w 0xaa43eb85d10cd2 0x21520bdc0f30322 0xa242c842a98312 0x12542e986b28513))) (q (q (w 0xb6627f82d5843e 0x1e3410485f30229 0x13fc27a811b0536 0x1b4c338411585b2) (w 0xc3434981ab0b12 0x176416b82dd0c96 0x304368812310aa 0x524215819105ee)) (q (w 0x1a743658619043a 0x12042458491057a 0x13d41fb857705b2 0x11cc0a285ad09fe) (w 0x8242b586c88413 0x1b32104c21f0d9a 0x52216cc21f0ad6 0x3cc10442db85da)))) (q (q (q (w 0x19ec2b988130d8a 0x82624a869d058e 0x1b1216cc2d90d91 0x15cc33d8813022a) (w 0x45616c82c70412 0x14da104c2bd0291 0x8fc10242d987c6 0xaf42d6836108c2)) (q (w 0x1d141e38792840b 0x142c144423f8922 0x5da11fc3f7047e 0x1432144c5590b02) (w 0x15ec11f40ff81fe 0x45436785a10da2 0x1b242d085ae847f 0x8fe08a86cf047e))) (q (q (w 0xaf60d582770df5 0x1b22176c559080d 0xd7408a86cf0ace 0x1b32177c23f0d96) (w 0x1b2c17784f10aca 0x45608a86cf047e 0x1aca0f0c32b03c1 0x52211fc38b0916)) (q (w 0x11e435842bb8576 0xd4e081864485df 0x5220e1c1c30291 0xa4c0a44295852a) (w 0xab615681488527 0x522171c2e30291 0xa640a442eb85d6 0x3a614180e88533))))) (q (q (q (q (w 0x52206bc0d70291 0x39c0a440dd81ba 0xae615c814881cf 0x5220e4c1c90291) (w 0xa340a4427984f2 0x9ee13d8148851b 0x5220e6c1cd0291 0xa0c16541d183a2)) (q (w 0x74e14181d28597 0x5220ebc28303ad 0x3640a4435d8eaa 0x101e295814881b3) (w 0x522220c7f50291 0x1e9c0a444458ff2 0x11a63db814888cf 0x522112c2830449))) (q (q (w 0x23c0a4446f8cce 0x5d60ba8148811f 0x52223cc74f0291 0x1eec0a44015802a) (w 0x139630e8148891b 0x522044c0890291 0xa0c3c240bf817e 0x94e129814889e3)) (q (w 0x52227fc6170291 0x18c40a44035806a 0x14ae35b81488a1b 0x522218c4310291) (w 0xa0c0ec45378bfe 0x149e141852683b3 0x522155c2ab0291 0x1d0c0a4432f865e)))) (q (q (q (w 0xa3e141828e8a73 0x5221d1c3a30291 0xa0c26842e985d2 0x150e141884489a3) (w 0x522166c2cd0291 0xa0c43845918bf6 0x16be3e781488b57 0xc8a115c22b0291)) (q (w 0xa0c40043238506 0x17163be81488b67 0x522057c0af0291 0x8d40a4401b8036) (w 0x9f6141827c846b 0x522058c0b10291 0x1b840a4402f805e 0x5261f281488be7))) (q (q (w 0x7821f2c28310c1 0x12c21141e18506 0x13d427c87f28097 0x1c5c2b687aa8507) (w 0x166a211c577043e 0x9ec2b142ed85da 0x10f40a844f98b06 0x17ee183825e887b)) (q (w 0x150a2ffc4bd1071 0x1cec00646058046 0x184e31a845f08a6 0x2c00383190685) (w 0x114c22f86130e76 0xa421a1c3f70c6a 0x122c2cb4613835e 0xda420a46178b02)))))))) (q (q (q (q (q (q (q (w 0x1b9c2fe86e286d3 0x522fec3430fde 0x54c0b346198456 0x12d20a9c22705e2) (w 0x12d624086b1074e 0xc9c28d84f70985 0x18761378308864f 0x188611687fb0611)) (q (w 0x18c627b869b06f1 0x47431ac4230e35 0xac442582d08c87 0xe8e0d383a285a3) (w 0x197a32bc0db0b85 0x11c232dc6530772 0x13dc0f0465f874e 0xe9c1ee81ec83c3))) (q (q (w 0x78432d865307f2 0xea41df81ec83c3 0xcac27e876906ea 0x194c1dc83f90aba) (w 0xf2431a43b98cb6 0x7861dc81e089fb 0x7b41e183c10b2d 0x196c0f084e5074e)) (q (w 0x786329855907f2 0xc621a8c4ed06a1 0xee61bc836f00ae 0xc741ba806709a1) (w 0x110432983190e0a 0x13dc0f0832d0656 0xf0e33c86348783 0xd441ba834f09f6)))) (q (q (q (w 0xcac27b83c100ae 0xdd41a783468783 0xf0427b805706a2 0x19c29340578656) (w 0xe3c18e837508e2 0xe9c1f780570632 0x113419684f70772 0x194c0f084410cae)) (q (w 0x146414b40578656 0x207a0f0c4710d02 0x5c034832b0f8e 0x7841fc84370b86) (w 0xe9c1f783f107ba 0x15c195837506de 0x21a424e435189ee 0xee61fc843b0b86))) (q (q (w 0xd7c0c282cf08e2 0x10341e483c190d6 0x782220c49b06a2 0x13dc19586011092) (w 0x9d40e9444d8e0e 0x1f7418584c70042 0x14742fb449d89ee 0x10dc23e881f0a86)) (q (w 0x1ae4226849d08e2 0x126c27b80570656 0x42a220c441023a 0xf041a8410b88c2) (w 0xc62085c4410216 0x6142668019001a 0xfbc2e343c18966 0x12bc05285528883))))) (q (q (q (q (w 0x15c2208069014b 0x13dc1f7879906f6 0x111c22f83c10656 0xf061a8810b0cca) (w 0x18c00b827d0b85 0x19941e0827d8656 0x74a085c4f70216 0x1f741858239041e)) (q (w 0x150c3c6843708e2 0x113435c84f704fa 0x8e6085834300ae 0x2de35c80b70f19) (w 0xf0626585410c2d 0x10dc05b838f0042 0x113411c83790cbe 0xcac08586b90686))) (q (q (w 0xf041bc40b789ee 0xcac00b80210c62 0x105a00bc6b909ee 0x1ae402b80170a86) (w 0x127435c401787ee 0xd0c226843708e2 0xb3c1af4017802e 0x83c3e9410b8706)) (q (w 0x21ac1e3824303a6 0x1ff41af836b04fa 0x5c1a884f70656 0x10641dc81e0841f) (w 0x42c27b820f0692 0xf2400b80b706a2 0x2de00b80b70e36 0xf1c05285c700d1)))) (q (q (q (w 0xd7c1b5827d10d6 0x61413287fd06f6 0x13dc02b832b016e 0x5e2ed801706a2) (w 0x164193866508e1 0x170c3b583e50aba 0x5c00185b30646 0x5e27b80570656)) (q (w 0x15741fd883101d1 0xcac00b84030816 0x2a00bc4f700ae 0xc6c19380590c06) (w 0x167c2ae83f909e2 0x13dc19584030e7a 0xf741b940a5802e 0xfec0f684f10636))) (q (q (w 0xd2a05bc4f70656 0xc42085c00b07ba 0xfc42a480690422 0xdd41b787910986) (w 0x5740ad8319063a 0x15c05b85c301aa 0x294235845b0216 0x1a619584f7002e)) (q (w 0x116c034827d0c61 0x13dc1958017014a 0x42c1978388802f 0x170c0d0855d03da) (w 0xb3427b80e50f16 0x782034c32b002e 0xc6c1b7840307de 0x13dc18c83850712)))))) (q (q (q (q (q (w 0x1a41958017059a 0x42c1f3857880d3 0xcbc2ae8478814b 0xcac0528068816f) (w 0x1a627b8017016e 0x150426581cd103d 0x100c21d84370b2e 0x1a41c7857907f2)) (q (w 0x13dc00b82cd016e 0xfe40f640178656 0x3e442a406987f6 0x2de01d8454814b) (w 0x9e421881f3015d 0xb7406480a481ab 0xab417440a5832e 0x56e2df80768217))) (q (q (w 0x15d2069c34301a5 0xb0c08a415d800a 0x1544194853e830b 0x150c30f851f0372) (w 0xbd4137866b0b66 0x17f42bf83451032 0x34c40d86e707ee 0x68627e88430dfe)) (q (w 0x6842bb85e30409 0x141429887b08343 0x12c418381b90aa2 0x119428f859307d2) (w 0xbd400680e88373 0x17f4404881910ca 0x73642186e707ee 0x1ac2a8825b03b1)))) (q (q (q (w 0x6e441b82fd045a 0xc1418385b30d06 0xa3c35e82e705ea 0x17f40e68819068a) (w 0x47437186e707ee 0x11841e486951086 0x1bfc06981a10ae2 0x1ac20f878680d7)) (q (w 0x32c02287a080d7 0x6862f1811481a7 0xc5c281834f0f95 0x14ac0ba84790686) (w 0x6e61fb84450576 0x8d420f839108e1 0x9404486b501b2 0xaec04680030f3e))) (q (q (w 0x11141d683f701c2 0x36632181b909fe 0xb6c171843d017d 0x111427f8089062e) (w 0x22607082bb01fe 0x40c09a80330f95 0x362019c0e10576 0x11140198089066e)) (q (w 0x86c08a40d98c86 0x6e616d829881ff 0x101a0e6c2350b31 0x168406c41d9820a) (w 0x384019815e83c3 0x6c20f815f8576 0x2220f0c64303c2 0x40c38240338066))))) (q (q (q (q (w 0xbac40f408981fa 0x18405881e683db 0x37400181350032 0x18609682908033) (w 0x17ea096c23505c1 0x7ec13385630b2a 0x4b40e481d1051a 0x18409c81af012e)) (q (w 0xc06e80190822 0x7b424a84910066 0x6622b81d90576 0xb6c24d82890b31) (w 0x115c00c853b083e 0xbfc3c0403381ba 0x2fc0198089070a 0x125424584a702a2))) (q (q (w 0x6429d82e305b6 0x14ec2ce82c108ae 0x190c06c84570032 0x66321815f03c2) (w 0xc22019c55b0525 0x14e415d827b0466 0xaec0ba811880c3 0xaec1d18019081a)) (q (w 0x6c43dc83d30266 0xaec23440978576 0xf4c03640bf8362 0x6c415d86b5005e) (w 0x115a017c097017e 0xbc0d882bb04d6 0x5c1fa402f80c2 0x1e243e085530cb2)))) (q (q (q (w 0xbac22b86130a6a 0x8cc0178061083e 0xd72036c06105c6 0x19641898499087e) (w 0x142425f81cc812f 0x12dc41e80970aa2 0x6420684570a6a 0xbc030841f05d6)) (q (w 0x8cc15d877900da 0x2c2017c06105c6 0x1b6205840507aa 0x1a8c34b818b0ce5) (w 0x3ec2034097819e 0x9e433e40b18b5e 0x96c3c440bf805e 0x15c41758505017e))) (q (q (w 0xb8c1198035083e 0x18422b87ed06c2 0xbc02e82790576 0x17429b80b080bb) (w 0x107c00d85a1005e 0x21ac2d4401b80c2 0xf5421c846f01aa 0x1034388805700da)) (q (w 0xd416d841f0032 0x115c3f682eb0be6 0xbc13c82bb00c2 0x11fa00cc2c10036) (w 0x107c11985350556 0xb0401a82e305d6 0xaec03084570fda 0xd8400d802f04f2))))))) (q (q (q (q (q (q (w 0x6c41bb40198032 0x45200cc019005e 0x38400c401b80aa 0x6f43c7866c8033) (w 0x168417b86f2805f 0x2c3ad86f10dd2 0xb1c23e839d0b6e 0x4dc0d884d50206)) (q (w 0xd636384d50206 0xb1c01a85610401 0x154a01ac0350ad2 0x14b41ac8399077e) (w 0x153a02ac4eb0bd2 0x15e29784eb0f82 0xfdc2b0883f0439 0xd8421781a50d0a))) (q (q (w 0x185c02b821f0e4a 0x133a02ec52d0732 0x186248858d0aae 0xdfc27983a90a9e) (w 0x14b430b83990a9a 0x1c942b486e880db 0x1fb422b40b1843e 0x6d205fc1830612)) (q (w 0x33e187829f020a 0x33c15888570d09 0xb5c1788697012e 0x75c26081b4812f) (w 0xc34184824b0562 0xfb4339804d012e 0x148c2a883a70756 0x25e38f8115037a)))) (q (q (q (w 0xf640fa836d0549 0x156c2c180bf012e 0x166405885570ab2 0x1c3402e839900ae) (w 0x1b40d2854f03c6 0x2d424a852d0c2e 0x15c2b3871480af 0x1c8a02bc21f0e4a)) (q (w 0x9cc125405d8562 0x25e29082f280db 0x99c03486ad0459 0x2c63b2851f0a6a) (w 0x15b435f821f0e2d 0x15a426a40bf8536 0x3561e480cf8c5e 0x186c06482590229))) (q (q (w 0xe841418209058a 0xc5c2d6842b0a16 0x18b44208649032e 0x2c42b4863281b3) (w 0x142c33185170ede 0x25c00780d90e0a 0x18b41c4857b0866 0x1c1406a862c812f)) (q (w 0xe2404b868b058e 0x45204bc385071e 0x15bc05f40b18a02 0x1e600c8078817f) (w 0x182a06ac21f0d65 0xe0c1cf40d987e6 0x3861f682bc81bb 0x9b207dc4e7049d))))) (q (q (q (q (w 0x9e405741038356 0x261ff8008815f 0x5ea05cc0bb0171 0x5940b340bb8856) (w 0x119c16980328233 0x9c408a40338ab6 0x4ce0e28114825b 0x45209ac1c30229)) (q (w 0x9d408a413784d2 0x54627981148273 0x4520afc2af0229 0x19408a41658572) (w 0x19e033811480cb 0x45202fc05f0229 0x14408a405b80b6 0x16602c811480a3))) (q (q (w 0x4520b3c1c90229 0x7a408a4175856a 0x62e0f5811482f7 0x4520d2c1f10229) (w 0x18c08a41c3838e 0x7160f7811480c7 0x4520e3c2170229 0x86408a41c9842a)) (q (w 0x7360fe81f8822b 0x74a0e8c1fd03a9 0x7f40eb41d383fa 0x1be0fe806e83ab) (w 0x3a20ebc1fd0595 0x25a0ecc7bf10b2 0x8a432441e18b42 0x13d438281e783c2)))) (q (q (q (w 0xdc418c85e883d3 0x7ac2b9870483d7 0x4e408a41e983d2 0x7b60d284d883d7) (w 0x33a0f7c1e10c91 0xb1c38240cf8ace 0xc5c0ec40cf819e 0x18ca0ecc3f7019e)) (q (w 0x87c31e88130ada 0x6940af82a283e3 0x7c40f0870483e7 0x7840ec864883c3) (w 0x664034840283b3 0xc5c23181ad10ca 0x100407a82a880d3 0x76431784270912))) (q (q (w 0xb74067863f0192 0x15bc3194097812e 0x25c38241999026 0x18bc034800f0332) (w 0x3a4176400f83b2 0x33c18b800f10e6 0x1a60af830e801f 0x3c0f740978272)) (q (w 0x6660cc8704801f 0x3e0ec862f001e 0x1c1208bc179022d 0x7a431741d98342) (w 0x21d432441e18332 0x18fc0f081d9002a 0x1c140cc862f019e 0x6660f380cf801e)))))) (q (q (q (q (q (w 0x33c0cc85670c5d 0x7660af81ea8333 0xc220f0c1750cdd 0x4dc11641e782ca) (w 0xcfc2074137825a 0x7a6388871b046e 0xfdc19980e30811 0x6940af829c83d7)) (q (w 0x7c611281cc83df 0x74a083c0e3020d 0x13241db8241003a 0x6e607281b8803b) (w 0x1fa408080cd0331 0x41415881a9072e 0x40600d8034819b 0x74e0e281130545))) (q (q (w 0x12f20fcc0d10331 0x116c0a741fb878a 0x53e39d81fb0602 0x18320a9c08302a5) (w 0x176c39241fb8922 0x137c25d81a083fb 0x100c18f883b0e3e 0x153c2ef846b0182)) (q (w 0xfdc10f87210922 0x17ac40b80d4840b 0x87c11f870d040a 0x1c8206ac725049a) (w 0x16c202bc0570aca 0x15642ad85810256 0x8161f680a68257 0xac400183b10069)))) (q (q (q (w 0x614080403587ee 0x4da080c00307ee 0x5d40f0811504fe 0x5d61fb83bc822b) (w 0x9fc151817b0459 0x4941454185853e 0x14540e084b8824b 0x78606081768383)) (q (w 0x9e42d781490539 0xe40e641498306 0x8cc139880d10c6 0x826184861d0272) (w 0x11ac107c83b004d 0x115c0bd80ae8423 0x85624581e4815f 0x3210bc15f0411))) (q (q (w 0x6ec0cc82f7042a 0x85417b80068433 0xf2408e82190376 0x794245800a842b) (w 0x47410a81bb05ee 0x57c0e9411d8792 0x2c40e281d883a7 0x15a4379405980b2)) (q (w 0x8b409a80fe838b 0x712018c18b0062 0x155c2c0849903ee 0x5a42968599016a) (w 0x1fdc1fb839c8317 0x62e296818b06ae 0x16642ad810d0389 0x436296818b0d56))))) (q (q (q (q (w 0x4340c5c5650e69 0x43602b811d0b42 0x1d220ecc5670c85 0x7de29681e30c2e) (w 0x856389873b0316 0x1eca0bbc48b02ed 0x154409483a7074a 0x1e742f885230bae)) (q (w 0x7d402781910406 0x208c0de868f03b6 0xe6427484070b62 0x16642ad83b50e5e) (w 0x76c11842198a5a 0x1fdc30c819103b7 0x3ac08284130d1e 0x124442387490432))) (q (q (w 0x10341da80b50e5e 0x714296861707ee 0x7c210ac2150316 0x1bcc168805d019a) (w 0x1cec0fb87350ada 0x10a403c868f0e26 0x16840ec8215085a 0x1e60868057023a)) (q (w 0xb842cc852d0399 0x17408285b10ab6 0x14d40bd82f880bb 0x16840a8818a819b) (w 0x71404e818a820b 0x168408e8079020a 0x89430e405780ae 0x7e00f811880f3)))) (q (q (q (w 0x152c2a88709026d 0x12042c78718820b 0x213411e8254821b 0xcd441041198a5a) (w 0x165a08ec529039e 0xf1c286853d0066 0xfdc2f5810d0b1e 0x205c08640338902)) (q (w 0x43624083f70bd6 0x2c007413780ae 0xbbc11f8007001a 0x6b443b418b896a) (w 0x4de09b8346838b 0x662018c031038d 0x1e006800b000e 0x4e442687c107be))) (q (q (w 0x2e29684c502a2 0x117c1f488350aa1 0x15642c180070466 0x14b42628763029a) (w 0x72a006c057026e 0x4740078113016e 0x179c29185550e12 0x1f4400485590ab6)) (q (w 0x141c00383e90902 0x146c3844009848e 0x8cc29a87c10aa2 0x52417180af08ae) (w 0x44e4328006815f 0x12ac1ef8453000d 0x4760d886f510ca 0x120c2f787e7000d)))))))))) (q (q (q (q (q (w 0x20240894137834e 0x38c04241138fce 0x157c2ae800f054a 0x136c04a80930aae) (w 0x71429881f504be 0x11ec00340858e72 0x24e3b38493090a 0x3402b834303b1)) (q (w 0x6c02f800e801b 0x183c18a8414801f 0x6e2cd859d0ab2 0xff41ad882b0839) (w 0x15e1c583870b02 0x17e10b80cd0f45 0x70c28e836901fd 0x1c24583fd103e))) (q (q (w 0x2c409c87010616 0x1d444078006812b 0x1552066c70104a2 0xfc403280a70346) (w 0x33404a809b036a 0x19605881390e02 0x1c1f8848f0369 0x1e243e085530ffe)) (q (w 0x123422b8535096e 0xb6c20f80190e02 0xfa4003409585d6 0x133c2ab81190b1a) (w 0x7b2066c4c50902 0x1f5208cc1ef0abe 0x69415181190076 0xee0f7855f02be)))) (q (q (q (w 0x14b430b8061000d 0x14b40a887c100c3 0x160400341198272 0x52624085070b36) (w 0x2bc2f382730011 0x91c283800707d2 0x1742e081808013 0x536071886c815f)) (q (w 0x3320c0c15d0b55 0x16c05340cd82a2 0xd0c066810c834f 0x6e05a801a819b) (w 0x3a086c0db0bbd 0x5440d281150542 0x45617a85a2801f 0x5fa0d2c17b0f61))) (q (q (w 0xadc3b080070296 0x70e0cf82f508ba 0x71e0f282f7094d 0xfdc0688561019d) (w 0x1c13380b881a3 0x17fc3c5866a8173 0xfdc0ce86fd029e 0x14bc06e866a833b)) (q (w 0x6f422c879681bb 0x185419280b88397 0x150c07481750b6e 0x10d43bd80230b66) (w 0x101205cc21f07ee 0x131411f40e98c0a 0x1b541f783e9000e 0x127c0ff41758c4a))))) (q (q (w 0x61c12c86eb0d4a 0x154429a87a3061a 0xbf441b80a1028a 0x176c215804f09ba) (w 0xc7c3e185ad0ae6 0x2e40118813086a 0xfdc224877b0182 0xcf41a0810e828b)) (q (w 0x5160a281a0821f 0x20ec26e84bb0d0d 0x124418f80c10ae6 0x10d43bd81a10916) (w 0x516224814510de 0x51405c85db01a9 0xbec12c40d58892 0x1458e22)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,402911604467305548626650698080924291088388),(3,14631420108),(4,74961887331809042307145769),(5,15503990824),(6,121),(7,69823399011459476964679720),(8,1459208065542299657),(10,8412152194057900466201),(11,1876169),(12,1253428),(13,14899929288),(14,4787215711312213236697871264686121),(15,41709335863394957172044573948503031941),(17,14765670533),(19,120960709066900),(21,812120101089506725772310945817),(23,250085953045702788528489005064),(24,574460400068223070638363279400),(25,8486515702033475371060),(26,118209782161543),(29,8560329699376321978408),(37,84628054328772926913060881),(40,79723788034088),(41,6247232244784897351993365612347398),(42,127008962691272),(43,313096668106818813329494530969756731900038),(44,110513200619560),(45,79723788017704),(46,968374535467352105),(47,1035929081647177768),(48,127558852731084),(49,110510113595432),(50,343041848601403721113432669283983756935208),(51,110511187370024),(52,100617126412328),(53,2072801),(54,1062952877763625100),(55,7379382251952721133609),(59,1207024624592855044),(60,1135008272912449589),(66,4685793756146125160323163824037941),(68,9150553418602596302968),(69,99135754568056224505602065),(70,1026936177184374916),(71,125357748543540),(72,1013423726283374737),(73,15101141152),(74,8560194577642531717172),(75,12282232872),(76,510087820219872651512143593616),(78,15571148983),(80,14429708445),(82,309514329519489523862856769561),(87,968384433085423657),(88,15638011944),(90,1892574),(91,109413689344135),(92,9187469458833348427829),(93,20771337619650504671431755893536186393),(94,1040457422702567571),(95,1753143),(97,14429905055),(99,65968618583419216146528560072083316754),(102,15101255720),(103,80273342496888),(104,8523364120096337330296),(105,217895582757060687011158106117),(106,75263897380713178826776629),(107,10000425012),(108,123704790073480),(110,9150625517982573060216),(112,112710479126664),(114,10537312308),(115,10000310324),(116,8117513234126059266101),(118,14647012049144898576388),(119,26599578003701240913141779),(123,103366958029716727928135687),(125,89464237222577361268318233),(127,8560118009300698333224),(128,118207768748072),(129,12349317265),(130,614090199279714842849350058170),(131,74960153040596649077022840),(132,968375087236792479),(133,139104932519988),(134,115462479519897),(135,17614360255191490793514664174337335317),(137,15101255840),(138,16979828881),(139,67405510375142237202956422),(140,15503908904),(142,15101313177),(146,217895582757038162965036171272),(149,76171587910153572852138137),(150,11879686184),(152,569517405582612531626422485140),(153,95118829854760),(154,95118829191208),(155,15101255839),(156,1450024),(161,5030552625516973389041000359534712),(162,41210124648389260778446407303438737428),(163,122607224676495),(164,15101255884),(166,1031445275376590981),(167,120410953293981),(168,15638257704),(169,52291945368091361583186053),(172,1040449725382860936),(173,1783485376896278532),(174,819742003801809029),(175,12416639016),(177,990889235472162964),(178,12415565864),(179,90718635196456),(182,544759510679549845812714553484),(184,12282208308),(185,1139547059999326328),(186,15101296855),(187,76170591781487588383359124),(189,100617059360808),(190,14430101654),(191,932333094467485846),(192,4624909384902087023604233170772021),(193,12416639028),(194,828762948294066216),(197,8486515702033475117109),(199,84625951183758698876117000),(201,8523413684433733386406),(204,9798992004),(206,9150575970688949264504),(208,2039848),(209,138554371768461),(210,1139514621855850536),(211,62870636526974683537514536),(219,1040449724912705683),(220,101166076895284),(221,16980304079),(223,1117012568382709880),(224,13134644787616005136429),(225,1139528913896317078),(226,123706870710429),(227,139104865673336),(228,6789194543930004275240),(229,31133566403657354145243156),(232,1026915284114505769),(233,118209782013992),(234,1026911433608568873),(235,9150418326556760252457),(237,3387412494296826102484646412623894),(238,2150098843603716459575852614696964),(239,2150190453584585897409895756611588),(240,9298167939327006572565),(241,15503827145),(243,103365904597032),(244,6937198167393267421107041014636569),(245,990910129280098437),(249,127005875159080),(252,84122639843460),(253,1761487),(254,123158792175712),(256,136354877866039),(258,7563957783479456989320),(259,2109588490735310581555671108599816),(260,126456455168183),(261,1751936540138848260),(262,1842008532686258180),(263,8449599697538193670292),(264,69219046921740840957354132),(265,1787965337157812228),(267,126456455159848),(270,8412697197792869286036),(271,2040039),(272,136354341503096),(273,11400231966485950660616),(277,127008962437172),(278,12483674284),(279,1878058225996537901),(280,2048741269480584687254327867416598),(281,1523889),(283,1117010368754556953),(285,127005942538400),(287,126458535796936),(292,130869466784905209873350673),(294,2039860),(296,14429814943),(297,118210989957172),(299,16980050080),(300,250090486997141685455447859220),(305,14610298719827592028177),(307,15436906723),(316,12282388532),(322,1387177408666705956),(329,846777896961998900),(330,828760198978109492),(331,8707908163813708087502),(332,846777896022474804),(339,250090486997141685454978072596),(340,217895582757015647166123917332),(345,76170886965428710171680925),(347,16980222109),(351,123709823721631),(355,2039961),(356,1783483730447679532),(362,136903627702431),(364,1139540461989896337),(365,12684861492),(367,1135034664748851407),(368,2048175),(373,12684992564),(379,2072781),(381,1117002665260949529),(382,1067478469435760772),(385,37782178728620859437752328),(406,115462211051653),(412,1026932878649892996),(417,15101255881),(422,122608969900183),(425,1040449724912705671),(426,123709488226449),(431,1035945575865442438),(435,1013423729102028959),(443,12282232884),(446,139105000005852),(448,262470492037476332790507159556),(454,3910970979345934680080),(457,1387164214124421140),(460,1892529),(465,123707407458356),(471,130306893521044),(474,15504023735),(477,1035946125218472089),(481,136354878636152),(484,2072663),(486,131402243891334),(493,101166882201753),(496,9150598490336890331256),(501,614086269680406192556596240504),(515,12282150964),(524,1117016417478754424),(529,16711860310),(530,1117002664724062233),(545,1004404982089474194),(555,12685000756),(563,828760199582089268),(582,12349341748),(585,123709957939360),(587,1117015316825890936),(595,1117015317564457080),(596,3800484180133484503060),(603,1818799),(617,14429708441),(619,1387177408263856153),(621,69823804974946434722029711),(631,12349333661),(636,124258908332084),(645,2072765),(647,1135037413527888044),(658,84628054184645643940839441),(675,16980574328),(688,1040449725516685447),(700,1044949476249731207),(712,103366442246196),(721,12617752721),(722,3481897),(723,139104060407965),(726,2039880),(727,12282028084),(730,3514653),(731,118211594543254),(732,16980590749),(733,3579060201952221798408),(738,1031425481684066356),(740,3481873),(741,3514641),(742,15503990943),(745,1695903),(747,3514649),(748,3547417),(749,2040009),(750,84930433299070833855250452),(752,3547421),(754,127008023134415),(762,1035941177416278183),(764,123709958095005),(776,15101255830),(779,15973703895),(782,12617973935),(784,1126003273419391148),(787,2924873),(788,14899666996),(789,3481929),(795,3383639),(802,127008023060630),(803,3514721),(806,3416421),(807,3481957),(810,8486502191234592981126),(814,1387164214594281513),(820,1878056573977665577),(821,1117012568181407864),(822,89464237222577361335427080),(848,703187724824897537175839735820),(855,120410953269398),(861,6241689621),(862,15101296785),(863,16644751542),(864,136353804124215),(865,136353804632184),(867,968375085223272584),(876,125908510998661),(887,120960708747417),(892,15101141149),(896,127557242003632),(898,1116972980930379896),(900,9150634525732254580777),(924,100615985537171),(925,14430101705),(928,1044960470560538781),(933,8117414157133615865989),(936,1794207),(939,1116981226327769118),(942,101712878960664),(943,123709958095049),(945,2048231),(954,139103590645948),(959,3416373),(961,154485410668564),(966,14899929238),(971,13134545706772720951337),(973,31133418915280303409061913),(976,217895582757038166813528195080),(977,12685000861),(980,2109588500407897883215809248149512),(983,89464237222577360865640456),(984,16980091054),(986,89464237222577360865640473),(990,9298203975272059240620),(992,130857454641328),(993,2040037),(994,963857191877664901),(998,9150553435095270719608),(1003,84628386370159656816549910),(1007,1117016417612955768),(1019,130857387475110),(1025,250093207633638140582176170006),(1028,123709756727456),(1032,138003474841748),(1033,2039991),(1034,15436529751),(1039,1818796),(1041,138000991568022),(1042,128108607766600),(1043,103365905473693),(1044,13134568225872583925796),(1046,1040432131183337622),(1047,71334740861516989099909265),(1049,1130530512345358486),(1053,125908712800453),(1064,9150485859658302169097),(1070,136347764326487),(1074,15101173920),(1075,11363757328497979400217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5820e6c0d5038d 0x1d2c03d82e50886 0x1ee07180050356 0x5b20b0c5890f41) (w 0xbc4041821700ae 0x464050881f044e 0x129a001c003000a 0x674071800303d6)) (q (w 0x73439f84510d32 0xe06a84490e4a 0x85c002c56d0de1 0x15e08c873305e2) (w 0x1bc40af87cd0309 0x1a6400180570ada 0x1c940e6873f08a2 0xe06a81190e66))) (q (q (w 0x195202bc1d70611 0xed420d855b016e 0x53402b87cd0b36 0x207c13982f1033a) (w 0x7ac0ea806c80af 0x14cc33580870a46 0x15c2cd859d0b02 0x1e0a02bc81f05e2)) (q (w 0x83c06081290b12 0x674388804f05f6 0x28435481910892 0x2036c4510d32) (w 0x1754014810f0b4a 0x13c3eb82310f52 0x20e06280cb037a 0x1c0c00086690bd9)))) (q (q (q (w 0x189c0154087837a 0x3c4043810f1052 0x3142c385890106 0x6f405d81610196) (w 0x1c0c39b806d0e5a 0x13c17d844b089e 0x644224819d0e22 0x114434c80a10d52)) (q (w 0x2a4016806e8057 0x9dc03d80e100fe 0xf3c1eb86750356 0x129c24584910056) (w 0x67438880a100ae 0x114434c868d0006 0x112439281cd0e7e 0xe643e0402b81aa))) (q (q (w 0x1ccc016c52d00c2 0x1c4401584dd09c6 0x114434c8003033a 0x35439281cd0e7e) (w 0x3a430840038892 0x17e4001844907ee 0xe00184490902 0x7e2015c82f0ce9)) (q (w 0xfdc20280230202 0x2242db40578892 0x15f401184031076 0x186224837d0ab2) (w 0x34418f84a90e65 0x101401184030182 0x1cb4001844907ee 0xc39f805700c2))))) (q (q (q (q (w 0x114437786988047 0xc22487250046 0x37c068818a8047 0x101401180030686) (w 0xc163844907ee 0x8e03180fe8007 0x15e15181a50611 0x15a030c15f0222)) (q (w 0xb6202bc13902be 0x9401381730b16 0x1ec40bd81c90042 0x1f3402d815f0272) (w 0x57c09c830900ae 0x95c09c8061036a 0x125400d402182be 0x6c05880228037))) (q (q (w 0x5ec067822d0266 0x424151828104fe 0x57c09c811103a6 0xfb404d81a68037) (w 0x9142538491019e 0xa7c0c286550502 0xfb403e80a68047 0x19aa012c4a7028e)) (q (w 0x91429983cd040a 0x166c40f859d0b02 0x8c3e6805b004a 0x74c03c8065036a) (w 0x4e400d80690412 0x15b4378802102be 0x1a00dc1190e66 0x1a010c46b08b6)))) (q (q (q (w 0x67439d814f08d6 0x9608c82008047 0x1bc40af811900bd 0xce200dc01b004a) (w 0x169c01385b9003e 0xadc23682f50eea 0x75c08881c2803f 0x1cfa012c19f04ae)) (q (w 0x17443bf81c709ae 0x65c388804f0252 0xe5400840278192 0x1ccc25386230f2e) (w 0x2cc0ac878d041a 0x48c0aa83f101d6 0x193c2eb85b50cea 0x182401f80490082))) (q (q (w 0x219c3d080d30c0e 0xc00b872d037a 0xb741b080c90e06 0x6c01381c70e7e) (w 0x1a3434c8725032e 0x9e10086f08023 0x15e06184950441 0x3b40b582630145)) (q (w 0x4fc0248073023e 0x80c00981de80b7 0x1ccc27081cb0382 0x1cdc08f80eb0c8a) (w 0x5c39681bd0e06 0x16f403b88288027 0x1040ac820b0e66 0xfc4009803f008a)))))) (q (q (q (q (q (w 0x4fc09e805b0cea 0x5540ab80570d52 0x169432785d70b6a 0x219c30386090b92) (w 0xc0e3873f05ba 0x3240cb87030e6e 0x1cb40de84a10d32 0x1c9400882fb002e)) (q (w 0x512008c01b0d1a 0x1aa4060872d0322 0x9400f846d0eea 0x6c392868d05ea) (w 0x11ac00e40138022 0x20ec14b80070a8a 0x16742ab85810a66 0x6c40f851d0b36))) (q (q (w 0xf5c015401d8022 0x11ac28d8331079e 0x7423984a70946 0x64417d87110006) (w 0x1a3400880a10d52 0x762ec864b0e4a 0x1dfc00e83930e59 0x13c17d81290ba2)) (q (w 0x1aa40c8801b0e22 0x1c9434680110142 0x166c2fa8822803f 0x122c10840258836) (w 0xed40fd8025094e 0x1f5c07580f30de2 0x644388801b003a 0x1a3400880a10d52)))) (q (q (q (w 0xa41b2401d8e4a 0xe3416483d70426 0x3ec33687b5045e 0x1dfc2d2862b050a) (w 0x6f402785d10baa 0x5bc251402589ce 0x17c42e586470146 0x43a014c3d70cda)) (q (w 0xd94251832108ea 0x18ac32380010116 0xa1430386090b4a 0x13c1eb802904c6) (w 0x139c0de80c50322 0x32c07680f10176 0xb8441987088003 0x9dc2d187a30e82))) (q (q (w 0x1f5c07580010cea 0x1cb405d86f1004a 0x30406580c5003a 0x2843548191003e) (w 0x1cdc00180130e7e 0x1c44008801b0e06 0x6346872505f6 0x600080230021)) (q (w 0x202420c83e10961 0xa1a008c1b306aa 0x4e16e80c90446 0x4a00dc049031d) (w 0x334000401381e6 0x6b40098698803b 0x4dc08986a9030e 0x4035873f0d1a))))) (q (q (q (q (w 0x1a3400e804f0de2 0x55c04f805a8027 0x17242eb85b502aa 0xbc43386070c12) (w 0xb74064804f037a 0x1cb41da8008803f 0x6b433a8699003e 0x44c00886a9030e)) (q (w 0x1c0c39b8003026e 0x4035873f0d1a 0xd0c3888013003a 0x2f406740018002) (w 0x4606f86d88013 0x404363832d0331 0x22009c06707ee 0xfdc2b080dd0022))) (q (q (w 0x1d403981dc8013 0x4bc1d983ae8023 0x6bc1f680ad0aa2 0x13400887ae803b) (w 0x6bc00e830e8023 0x4f409f80110cea 0x1cdc350815500e2 0x16d430385a50e06)) (q (w 0x63416e865d0c12 0x185c354800703c2 0x14b41cc84d30bca 0xc1fb80090e5a) (w 0x1cfc39286990002 0x1bc40138119038e 0xeec00040038e22 0x3c01a805c8013)))) (q (q (q (w 0xc00082b10012 0xc0d881128007 0x400980038002 0x26000811b0eba) (w 0xc00480af0009 0x1c12002c7330002 0x6dc1a983f7065a 0xe0008003000a)) (q (w 0x3f40448153103d 0xfdc0868131094e 0x405081a901b6 0x8c00140058006) (w 0x185c3354005800a 0xfdc29685e5021a 0x60008003000a 0x117c00340038342))) (q (q (w 0x1bcc2b68734800b 0x6043c64009843e 0x44c0d680b9094a 0x1a007c3f7026e) (w 0x1a9a008c1bb05ee 0x1cc439486ed0176 0x8740ae817c8027 0x87c11f83f7011a)) (q (w 0x1a7c0c88258803b 0x24009856d0dd6 0x19fa004c21f0856 0x30400486890ada) (w 0xb544098011003a 0xc10f87c3047e 0x1c82001c0010b5a 0x204c00786e90ada))))))) (q (q (q (q (q (q (w 0x400187c3043e 0x416380010bb6 0x442e871a8003 0x2606482a88007) (w 0x3e1c183df07d5 0x542008c0010785 0x13bc413874103ae 0x29434c80550732)) (q (w 0x1cfc34682370de2 0x4e000871b0792 0x156410e80c1054d 0x1d442cc872d02a2) (w 0x1542e9852d013a 0x411b87110026 0x262009c0110d1a 0x8cc0b1800f020e))) (q (q (w 0x4042846304ee 0x4c2e68724801f 0x15439640138022 0x65c3d0801d837a) (w 0x1cfc11b80c905ba 0x13c000871b0792 0x136a00fc68d0e22 0x7d4416825f0abe)) (q (w 0x67c18687a30a62 0x52c0bf80988047 0x960cf82770466 0x7cc00f86990046) (w 0x3e437880eb0022 0x438d868d0026 0x6542ee804a803f 0x12b433a813b0892)))) (q (q (q (w 0xf7c243809102fe 0x19d2011c68d0192 0x106435e868d0606 0x3c34c82dd0046) (w 0x1cfc04b804f0022 0x7c392875700d6 0x3ac11b871102d2 0x1a3400980f90de2)) (q (w 0x24a007c0010e36 0xc32009c7250eae 0x4e40cf84ef0566 0x1a6400b8361104a) (w 0xf2439f86f1014a 0x438d868d0842 0x7c0eb84ee803f 0x1bc421080a50d32))) (q (q (w 0x1c6c1e4873f0d1a 0x5a401380130002 0xc941b74013801e 0x1d441af81bf0cd6) (w 0x16405880010ba6 0x1a8200fc013001e 0x12441480c702b6 0x34c32785d70b6a)) (q (w 0xb7430386090f42 0x65c07780c910ce 0x1c0c0018421037a 0x1ccc34680010e36) (w 0x3ac1034023803e 0x19d40cd8049004a 0x1e82012c26104ee 0x19d4060819b0092))))) (q (q (q (q (w 0x6fc19281431022 0x1d4424b85990042 0x1e8c25b85350ba6 0x1084012830d05ae) (w 0x1384000871b0d1a 0x67c00b872d037a 0x1cb401186990e72 0x1ccc009800f002e)) (q (w 0x209404e401f803e 0x3c009801f06c2 0xafc1b384188027 0x3c00987250eae) (w 0xf441c0400f82d2 0x128c0a0813d0736 0xb74228815502ae 0x10c02383c90e7e))) (q (q (w 0x1cdc38180c90242 0x1a340c8842101ea 0x1c6c00786a908ee 0x436040138002) (w 0x128c35d8362803f 0x19d442883d70242 0x57c08140218e22 0x4c34c801f0de2)) (q (w 0x18ac32080210f36 0x18e431b85d90bc2 0x1ccc19f81e90c76 0x1a340c8842101ea) (w 0x1c6c00786a908ee 0x1afa009c0010e22 0x54401d80218002 0x1cb2011c0010026)))) (q (q (q (w 0x15429687f703b6 0x8c02785bb0676 0x108407a87110026 0x3c354868d0322) (w 0xc22009c0010e36 0x16043b140238e82 0x2c40f187010cd6 0x9600881390026)) (q (w 0x9e21080f51005 0x45432882490ce9 0x11b42d385111052 0x3dc28980528053) (w 0x193431b87971052 0x6f42e885cf0efe 0x154412e87a28057 0x2ac0d182770b46))) (q (q (w 0xfc413b81ab015a 0x49c292803f0cea 0x1a64014873f0056 0x1cb40de80ef004e) (w 0x108407a8733002e 0x1aa423b868d0322 0xd84000871b001e 0x8a013c0250026)) (q (w 0x29434c80170732 0x1a3421086f103ae 0x4c1b08825004a 0x1c6c01383c90e7e) (w 0x9c412809d0002 0x22009c01306c2 0x2c008400985ba 0x1bc2011c0130e4a)))))) (q (q (q (q (q (w 0x7409240258ade 0x1aa407a80c905ba 0x1cfc000871b001e 0x13c009872500d6) (w 0x4434687110046 0xa941a68192803b 0x156c2c182f103ea 0x2d418681c50aae)) (q (w 0x84008852d0b32 0x1c9400e8699035a 0x4600883990026 0x3d400486f90d31) (w 0x438d800f0d52 0x1c94035873f0d1a 0x1062004c0110026 0x6cc35e84930796))) (q (q (w 0x6c01f867501b2 0x219c30485d7023e 0x3240c48023037a 0x5c37c872d0d32) (w 0x1ac39f8009084a 0x1aa407a80130e4a 0x1a34000871b001e 0x2415880248013)) (q (w 0x1c6a007c0010e36 0x4e00080118ad6 0x1bc411d812b0ec5 0x1ccc1cc83db003e) (w 0x126c2c280090026 0x472001c003001e 0x240d888650fbe 0x108a001c0030e4a)))) (q (q (q (w 0x87c40a80030002 0x87c40a40018006 0xc40980008013 0xe1f680068003) (w 0x1e1b7857906bd 0x12000c00d0001 0x5c3af82df08a6 0x400c40058162)) (q (w 0x3c006868c801f 0x40b281b88027 0x1ccc275802c802f 0x15bc006871b0ada) (w 0xa7c2e287cc8033 0x1bc413c871b0306 0x15ac0008019001a 0x64378822b0e66))) (q (q (w 0x93200cc001001a 0x6600c801b8002 0xa4a00ec0010529 0x40c1401f8002) (w 0x8e00082ea8043 0x392013c0010531 0x406b40298002 0xb600080e68057)) (q (w 0x115a017c00104f1 0x420340358002 0xfe00083768077 0x23a020c00108cd) (w 0x431440438002 0x560008014808b 0x94a023c0010919 0x408540498002))))) (q (q (q (q (w 0x13600085908097 0x5c2027c0010b5d 0x416d40538002 0x15e00083a280ab) (w 0x59202cc00109f1 0x40b3405b8002 0x17e000813480bb 0x252030c00103cd)) (q (w 0x401840638002 0x600080328063 0xa00fc055003d 0x662001c0a707c6) (w 0x72015c02b005a 0x722019c02d00ba 0x19602d812d00be 0x19e285813900c1))) (q (q (w 0x664016805d004d 0x7e014801e804f 0x742013c04d004d 0x3c34640298082) (w 0xb60108056801f 0x7600c80290039 0x182003c325000d 0x16c09c80b100c6)) (q (w 0x1882014c00d0e22 0x15400b855b00be 0x18200bc05b003e 0x7e09c82510046) (w 0x106c0018081094d 0xf401c80370d5e 0x1874028822d00ca 0x16409c805b004e)))) (q (q (q (w 0x641fb811904ce 0xbf428784028007 0x129c01983ed020a 0x14d4170881f0ab6) (w 0x6d400180350046 0x99c02c8017003e 0x46c1fb81c70232 0x6402d8047001e)) (q (w 0x17c01880268007 0x5443de82270046 0x1c6c033856b0e66 0x3402d81390006) (w 0xa400c83610936 0x1f7c24280068007 0xd0c00280b107de 0x4008400580ce))) (q (q (w 0x16c0058733000a 0x684001800d0e4a 0xe2d680128003 0x1600080190029) (w 0xc002840d017d 0x7f400685db0de2 0x1243e24007801a 0x11c0158179003a)) (q (w 0x8401d804f008a 0x1c005c001005e 0x1c42003c0030236 0x1c008c00d0b5a) (w 0xd0c2ed86be800f 0xc08d800b000e 0x12c2a340038022 0x3400d800e800f)))))))) (q (q (q (w 0x1400480248017 0x6c3924005801a 0x16005800d000a 0x13c022802b02ed) (w 0x1e00383f700a6 0x11401f8043022d 0x64003803b009e 0x14005811b001a)) (q (w 0x522001c00306c2 0x1b0a002c17508be 0xc002800d0036 0x12043e2801c800b) (w 0x13c022802d0056 0xbc08d80210076 0xc00580050002 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h59 h64 h81 h95 h96 h106 h108 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1001,(R u121 Z2109 121),Z3546⟩,⟨Z289,(R u121 Z1277 121),(R u127 Z2414 127),Z3927⟩,⟨Z546,(R (R Z1578 u32 32) u63 63),(R u120 Z2692 120),Z4090⟩,⟨Z772,(R u37 (R Z1888 u5 5) 37),(R u127 (R u121 Z3143 121) 127),Z772⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1050 21),Z2230,Z3639⟩,⟨Z375,(R Z1391 u123 123),(R u64 Z2452 64),Z3968⟩,⟨Z587,Z1724,(R u120 Z2794 120),Z4134⟩,⟨Z807,(R u37 Z1913 37),(R u64 Z3276 64),Z807⟩⟩,⟨⟨Z149,(R u85 Z1108 85),(R u101 Z2316 101),Z3758⟩,⟨Z459,Z1436,Z2583,Z4011⟩,⟨Z622,Z1775,(R u120 Z2888 120),Z622⟩,⟨Z901,(R u101 Z1986 101),Z3380,Z901⟩⟩,⟨⟨Z182,Z1182,(R u106 Z2367 106),Z3854⟩,⟨(R u106 Z501 106),(R Z1526 u32 32),Z2651,Z4051⟩,⟨Z719,Z1818,(R u121 Z2944 121),Z719⟩,⟨Z944,Z2046,Z3458,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1016,(R (R u106 Z2168 106) u122 122),Z3569⟩,⟨Z305,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u127 Z2418 127),Z3933⟩,⟨Z551,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u101 (R u85 Z2736 85) 101),Z4100⟩,⟨Z778,(R u101 Z1894 101),(R u64 Z3174 64),Z778⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1064 85),Z2240,Z3654⟩,⟨Z403,Z1422,(R (R Z2482 u108 108) u128 128),Z3978⟩,⟨(R Z591 u28 28),Z1751,Z2798,Z4141⟩,⟨(R u96 Z815 96),(R u101 Z1934 101),Z3321,(R u96 Z815 96)⟩⟩,⟨⟨Z158,(R u85 Z1112 85),Z2329,Z3763⟩,⟨Z471,Z1440,(R Z2592 u122 122),Z4024⟩,⟨Z645,Z1797,(R u120 Z2901 120),Z645⟩,⟨Z923,(R u101 Z1998 101),Z3395,Z923⟩⟩,⟨⟨Z188,(R u96 Z1213 96),(R u106 Z2372 106),Z3875⟩,⟨Z506,Z1533,Z2667,Z4056⟩,⟨Z724,Z1848,(R u59 (R u57 Z3003 57) 59),Z724⟩,⟨Z967,(R u120 Z2051 120),Z3500,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1029,Z2209,Z3604⟩,⟨Z335,(R Z1336 u122 122),(R u127 Z2425 127),Z3940⟩,⟨Z557,(R (R u96 Z1658 96) u128 128),Z2753,Z4111⟩,⟨Z784,(R u101 Z1901 101),(R (R Z3207 u122 122) u128 128),Z784⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1078 21),(R u37 Z2285 37),Z3668⟩,⟨(R u1 Z411 1),(R u96 Z1426 96),(R (R Z2487 u108 108) u128 128),Z3985⟩,⟨(R Z613 u108 108),(R u106 Z1755 106),(R u120 Z2839 120),Z4148⟩,⟨(R u96 Z822 96),(R u101 Z1938 101),Z3327,(R u96 Z822 96)⟩⟩,⟨⟨Z173,(R u21 Z1131 21),Z2345,Z3783⟩,⟨(R u106 Z489 106),(R u85 Z1478 85),Z2627,Z4032⟩,⟨(R Z668 u69 69),Z1801,(R (R u120 Z2909 120) u128 128),(R Z668 u69 69)⟩,⟨Z929,Z2016,Z3433,Z929⟩⟩,⟨⟨Z247,(R u96 Z1219 96),Z2379,Z3900⟩,⟨Z517,(R u96 Z1540 96),(R u120 Z2679 120),Z4062⟩,⟨Z746,(R Z1866 u108 108),Z3052,Z746⟩,⟨Z971,(R u120 Z2056 120),Z3514,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1040,(R (R Z2220 u108 108) u123 123),Z3613⟩,⟨(R Z349 u69 69),(R Z1340 u122 122),Z2430,Z3958⟩,⟨Z564,(R u101 (R u65 Z1698 65) 101),(R u120 Z2790 120),Z4128⟩,⟨Z792,(R u37 Z1908 37),(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128),Z792⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1103 85),(R u101 Z2307 101),Z3721⟩,⟨(R u65 Z440 65),(R u96 Z1431 96),(R (R Z2563 u49 49) u58 58),Z3999⟩,⟨(R Z617 u108 108),Z1761,(R u127 Z2849 127),Z4157⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),Z3340,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z177,(R u85 Z1167 85),(R u106 Z2361 106),Z3816⟩,⟨Z497,Z1507,(R Z2644 u123 123),Z4041⟩,⟨Z706,Z1813,(R u121 Z2940 121),Z706⟩,⟨(R Z934 u81 81),(R Z2034 u56 56),Z3439,(R Z934 u81 81)⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1265 121),Z2409,Z3920⟩,⟨Z522,Z1551,(R u120 Z2686 120),Z4086⟩,⟨Z757,(R Z1870 u108 108),(R (R (R Z3104 u108 108) u122 122) u128 128),Z757⟩,⟨(R Z985 u81 81),(R u121 (R u106 Z2096 106) 121),Z3522,(R Z985 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1013 u28 28),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3547⟩,⟨Z290,Z1288,Z2415,Z3928⟩,⟨Z547,(R u96 Z1643 96),Z2693,Z4097⟩,⟨(R Z773 u95 95),(R u101 Z1889 101),(R u127 (R u121 Z3144 121) 127),(R Z773 u95 95)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 (R Z1059 u5 5) 21),Z2231,Z3641⟩,⟨Z378,(R (R Z1392 u95 95) u123 123),Z2457,Z3972⟩,⟨(R Z588 u28 28),(R Z1734 u42 42),(R u120 Z2795 120),Z4136⟩,⟨(R u96 Z809 96),(R u37 Z1915 37),Z3317,(R u96 Z809 96)⟩⟩,⟨⟨Z150,(R u85 Z1109 85),(R u101 Z2317 101),Z3759⟩,⟨Z460,(R u96 Z1437 96),(R Z2588 u122 122),Z4013⟩,⟨Z630,Z1785,(R u120 Z2889 120),Z630⟩,⟨Z920,(R u101 Z1987 101),Z3382,Z920⟩⟩,⟨⟨Z183,Z1188,(R u106 Z2368 106),Z3861⟩,⟨(R u106 Z503 106),(R u96 Z1527 96),Z2657,Z4052⟩,⟨Z720,Z1840,(R (R (R u121 Z2945 121) u122 122) u123 123),Z720⟩,⟨Z945,(R u120 Z2047 120),Z3460,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1018,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3570⟩,⟨Z309,(R (R Z1314 u28 28) u58 58),(R u127 Z2420 127),Z3935⟩,⟨Z554,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u101 (R u85 Z2742 85) 101),Z4104⟩,⟨Z779,(R u101 Z1895 101),Z3204,Z779⟩⟩,⟨⟨Z113,(R u85 Z1066 85),Z2241,Z3656⟩,⟨Z404,Z1423,(R (R Z2484 u108 108) u128 128),Z3979⟩,⟨Z592,(R u106 Z1752 106),Z2804,Z4143⟩,⟨(R u96 Z817 96),(R u101 Z1935 101),Z3322,(R u96 Z817 96)⟩⟩,⟨⟨Z159,Z1128,Z2332,Z3764⟩,⟨Z473,Z1444,(R Z2593 u122 122),Z4025⟩,⟨Z647,Z1798,(R (R u120 Z2906 120) u128 128),Z647⟩,⟨Z924,(R u101 Z1999 101),Z3397,Z924⟩⟩,⟨⟨Z189,(R u120 Z1215 120),(R u106 Z2373 106),Z3881⟩,⟨Z512,(R u96 Z1537 96),(R u120 Z2674 120),Z4057⟩,⟨Z735,Z1851,(R u59 (R u57 Z3013 57) 59),Z735⟩,⟨Z968,Z2052,Z3505,Z968⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1031,Z2214,Z3606⟩,⟨Z343,(R Z1337 u122 122),Z2426,Z3943⟩,⟨Z558,(R u37 (R u1 Z1666 1) 37),Z2770,Z4112⟩,⟨Z786,(R u101 (R Z1904 u69 69) 101),(R (R Z3210 u122 122) u128 128),Z786⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1079 21),(R u37 Z2291 37),Z3670⟩,⟨(R u1 Z417 1),(R u96 Z1427 96),(R u121 Z2516 121),Z3990⟩,⟨(R Z614 u108 108),(R u106 Z1756 106),(R u127 (R u120 Z2840 120) 127),Z4151⟩,⟨(R u96 Z823 96),(R u101 Z1939 101),Z3328,(R u96 Z823 96)⟩⟩,⟨⟨Z174,(R u21 Z1132 21),(R u106 Z2356 106),Z3810⟩,⟨Z491,(R u85 Z1482 85),Z2630,Z4034⟩,⟨(R Z670 u69 69),Z1808,(R (R u120 Z2910 120) u128 128),(R Z670 u69 69)⟩,⟨(R Z930 u81 81),Z2020,Z3434,(R Z930 u81 81)⟩⟩,⟨⟨Z258,(R u120 (R u96 Z1223 96) 120),Z2382,Z3909⟩,⟨Z518,(R u96 Z1541 96),(R u120 Z2680 120),Z4063⟩,⟨Z747,Z1867,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z747⟩,⟨Z979,(R u120 Z2057 120),Z3515,Z979⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1041,(R (R Z2221 u108 108) u123 123),Z3620⟩,⟨(R Z352 u69 69),Z1341,Z2435,Z3959⟩,⟨Z565,(R u101 (R u65 Z1703 65) 101),(R u120 Z2791 120),Z4130⟩,⟨Z795,(R u37 Z1909 37),(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128),Z795⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1104 85),(R u101 Z2310 101),Z3724⟩,⟨(R u65 Z441 65),(R u96 Z1432 96),(R (R Z2565 u49 49) u58 58),Z4001⟩,⟨Z618,Z1765,(R u127 Z2850 127),Z4158⟩,⟨Z883,(R u37 Z1962 37),Z3341,Z883⟩⟩,⟨⟨Z179,(R u85 Z1168 85),(R u106 Z2362 106),Z3817⟩,⟨(R u106 Z498 106),Z1518,(R Z2646 u123 123),Z4043⟩,⟨Z710,Z1814,(R u121 Z2941 121),Z710⟩,⟨Z936,Z2042,Z3445,Z936⟩⟩,⟨⟨Z284,(R u121 Z1268 121),(R u127 Z2411 127),Z3922⟩,⟨Z541,Z1565,Z2687,Z4087⟩,⟨Z763,(R u37 Z1873 37),(R u127 (R u121 Z3132 121) 127),Z763⟩,⟨(R Z986 u81 81),(R u121 (R u106 Z2100 106) 121),Z3524,(R Z986 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1014 u28 28),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3564⟩,⟨Z291,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u127 Z2416 127),Z3931⟩,⟨Z548,(R u96 Z1644 96),Z2697,Z4098⟩,⟨(R Z775 u95 95),(R u101 Z1890 101),Z3158,(R Z775 u95 95)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1060 85),Z2232,Z3651⟩,⟨Z396,(R (R Z1393 u95 95) u123 123),Z2465,Z3973⟩,⟨(R Z589 u28 28),(R u106 Z1749 106),Z2796,Z4138⟩,⟨Z812,(R u101 Z1932 101),Z3318,Z812⟩⟩,⟨⟨Z155,(R u85 Z1110 85),(R u101 Z2322 101),Z3760⟩,⟨Z462,(R u96 Z1438 96),(R Z2589 u122 122),Z4018⟩,⟨Z634,Z1791,(R u120 Z2891 120),Z634⟩,⟨Z921,(R u101 Z1995 101),Z3385,Z921⟩⟩,⟨⟨Z186,Z1194,Z2369,Z3866⟩,⟨(R u106 Z504 106),(R u96 Z1529 96),Z2662,Z4053⟩,⟨Z722,Z1843,(R u59 (R u57 Z3001 57) 59),Z722⟩,⟨Z946,Z2048,Z3467,Z946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1019,Z2170,Z3595⟩,⟨(R Z323 u5 5),Z1319,Z2421,Z3937⟩,⟨Z555,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u101 (R u85 Z2745 85) 101),Z4105⟩,⟨Z781,(R u101 Z1896 101),(R (R Z3205 u122 122) u128 128),Z781⟩⟩,⟨⟨(R u65 Z115 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2242,Z3661⟩,⟨Z405,Z1424,(R Z2485 u128 128),Z3981⟩,⟨Z596,(R u106 Z1753 106),(R u127 (R u120 Z2837 120) 127),Z4145⟩,⟨(R u96 Z819 96),(R u101 Z1936 101),Z3324,(R u96 Z819 96)⟩⟩,⟨⟨Z160,Z1129,Z2333,Z3776⟩,⟨Z486,(R u21 Z1461 21),Z2594,Z4027⟩,⟨Z648,Z1799,(R (R u120 Z2907 120) u128 128),Z648⟩,⟨Z927,(R u101 Z2000 101),Z3403,Z927⟩⟩,⟨⟨Z190,(R u96 Z1216 96),(R u106 Z2374 106),Z3896⟩,⟨Z513,(R u96 Z1538 96),Z2676,Z4058⟩,⟨Z736,Z1854,(R u59 (R u57 Z3014 57) 59),Z736⟩,⟨Z969,(R u120 Z2053 120),Z3509,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1036,(R (R Z2217 u108 108) u123 123),Z3609⟩,⟨Z346,(R Z1338 u122 122),(R u127 Z2427 127),Z3948⟩,⟨Z559,(R u37 (R u1 Z1672 1) 37),Z2771,Z4124⟩,⟨Z788,Z1905,(R u127 Z3251 127),Z788⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1080 21),(R (R Z2299 u41 41) u61 61),Z3691⟩,⟨(R (R Z429 u25 25) u41 41),Z1428,(R Z2537 u81 81),Z3993⟩,⟨(R Z615 u108 108),Z1757,(R u127 (R u120 Z2841 120) 127),Z4152⟩,⟨Z825,(R u101 Z1941 101),Z3337,Z825⟩⟩,⟨⟨Z175,(R u85 Z1156 85),Z2358,Z3811⟩,⟨(R u106 Z492 106),(R u85 Z1493 85),(R Z2641 u123 123),Z4037⟩,⟨Z694,Z1810,(R (R u120 Z2911 120) u128 128),Z694⟩,⟨(R Z932 u81 81),Z2022,Z3436,(R Z932 u81 81)⟩⟩,⟨⟨Z261,(R u120 (R u96 Z1226 96) 120),Z2386,Z3915⟩,⟨Z519,(R u96 Z1542 96),(R u120 Z2684 120),Z4080⟩,⟨Z748,(R Z1868 u108 108),(R (R (R Z3100 u122 122) u123 123) u128 128),Z748⟩,⟨Z980,Z2059,Z3517,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1044 21),(R Z2222 u123 123),Z3632⟩,⟨Z363,(R (R Z1389 u95 95) u123 123),(R u64 Z2438 64),Z3963⟩,⟨Z567,(R u101 (R u65 Z1704 65) 101),(R u120 Z2792 120),Z4131⟩,⟨Z805,(R u37 Z1910 37),(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128),Z805⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1106 85),(R u101 Z2311 101),Z3741⟩,⟨(R u65 Z446 65),(R u96 Z1433 96),(R Z2567 u58 58),Z4003⟩,⟨Z619,Z1771,(R u127 Z2852 127),Z4159⟩,⟨Z898,(R u37 Z1971 37),Z3372,Z898⟩⟩,⟨⟨Z180,(R u85 Z1171 85),Z2365,Z3823⟩,⟨Z499,Z1519,Z2647,Z4047⟩,⟨Z716,Z1815,(R u121 Z2942 121),Z716⟩,⟨Z941,(R u120 Z2043 120),Z3452,Z941⟩⟩,⟨⟨Z286,(R u121 Z1271 121),Z2412,Z3923⟩,⟨Z542,(R (R Z1575 u32 32) u63 63),Z2689,Z4088⟩,⟨Z768,(R u37 Z1875 37),(R u121 Z3137 121),Z768⟩,⟨Z989,(R u121 Z2102 121),Z3525,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1015 u28 28),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3568⟩,⟨Z293,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2417,Z3932⟩,⟨Z550,(R u96 Z1646 96),(R u37 (R u21 Z2710 21) 37),Z4099⟩,⟨Z777,(R u101 Z1891 101),(R u64 Z3172 64),Z777⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1062 85),Z2233,Z3653⟩,⟨Z402,(R u96 Z1421 96),Z2470,Z3974⟩,⟨(R Z590 u28 28),Z1750,Z2797,Z4139⟩,⟨(R u96 Z813 96),(R u101 Z1933 101),Z3319,(R u96 Z813 96)⟩⟩,⟨⟨Z156,(R u85 Z1111 85),Z2325,Z3762⟩,⟨Z470,(R u96 Z1439 96),(R Z2591 u122 122),Z4021⟩,⟨(R Z643 u5 5),Z1796,(R u120 Z2892 120),(R Z643 u5 5)⟩,⟨Z922,(R u101 Z1996 101),Z3386,Z922⟩⟩,⟨⟨Z187,(R (R Z1206 u32 32) u56 56),Z2370,Z3868⟩,⟨(R u106 Z505 106),(R u96 Z1530 96),Z2663,Z4055⟩,⟨Z723,Z1844,(R u59 (R u57 Z3002 57) 59),Z723⟩,⟨Z962,(R u120 Z2049 120),Z3498,Z962⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1027,(R Z2192 u41 41),Z3601⟩,⟨Z331,Z1325,(R u127 Z2424 127),Z3938⟩,⟨Z556,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u101 (R u85 Z2746 85) 101),Z4107⟩,⟨Z782,(R u101 Z1898 101),(R (R Z3206 u122 122) u128 128),Z782⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1077 21),Z2243,Z3663⟩,⟨(R u1 Z408 1),(R u96 Z1425 96),(R (R Z2486 u108 108) u128 128),Z3983⟩,⟨Z605,Z1754,(R u120 Z2838 120),Z4146⟩,⟨(R u96 Z820 96),(R u101 Z1937 101),Z3325,(R u96 Z820 96)⟩⟩,⟨⟨Z161,(R u21 Z1130 21),Z2343,Z3780⟩,⟨Z488,(R (R Z1470 u25 25) u61 61),Z2626,Z4031⟩,⟨Z651,Z1800,(R u120 Z2908 120),Z651⟩,⟨Z928,Z2011,Z3432,Z928⟩⟩,⟨⟨Z191,(R u120 (R u96 Z1217 96) 120),Z2375,Z3897⟩,⟨Z516,(R u96 Z1539 96),(R u120 Z2678 120),Z4060⟩,⟨Z742,(R Z1865 u108 108),(R u59 (R u57 Z3015 57) 59),Z742⟩,⟨Z970,(R u120 Z2054 120),Z3512,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1037,(R (R Z2219 u108 108) u123 123),Z3610⟩,⟨(R Z348 u69 69),(R Z1339 u122 122),(R u127 Z2428 127),Z3952⟩,⟨Z560,(R u101 (R u65 Z1692 65) 101),(R Z2777 u56 56),Z4126⟩,⟨Z790,(R u37 Z1906 37),(R (R u127 (R Z3258 u123 123) 127) u128 128),Z790⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1086 21),(R u101 Z2304 101),Z3716⟩,⟨(R u65 Z434 65),Z1430,(R (R Z2562 u49 49) u58 58),Z3997⟩,⟨(R Z616 u108 108),(R u106 Z1758 106),(R u120 Z2842 120),Z4156⟩,⟨(R u21 (R u1 Z836 1) 21),Z1957,Z3339,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z176,(R u85 Z1159 85),Z2359,Z3813⟩,⟨(R u106 Z495 106),Z1500,(R Z2642 u123 123),Z4040⟩,⟨Z697,Z1811,(R u121 Z2939 121),Z697⟩,⟨(R Z933 u81 81),Z2029,Z3437,(R Z933 u81 81)⟩⟩,⟨⟨(R Z270 u5 5),(R u120 (R u96 Z1228 96) 120),Z2389,Z3916⟩,⟨Z521,Z1544,(R u120 Z2685 120),Z4084⟩,⟨Z749,(R Z1869 u108 108),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z749⟩,⟨Z982,(R u121 (R u106 Z2093 106) 121),Z3521,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u21 Z1046 21),Z2229,Z3633⟩,⟨Z369,(R (R Z1390 u95 95) u123 123),(R u64 Z2449 64),Z3965⟩,⟨(R Z586 u28 28),Z1712,(R u120 Z2793 120),Z4133⟩,⟨(R u96 Z806 96),(R u37 Z1911 37),(R u127 (R (R Z3263 u95 95) u123 123) 127),(R u96 Z806 96)⟩⟩,⟨⟨Z141,(R u85 Z1107 85),(R u101 Z2313 101),Z3756⟩,⟨Z455,Z1434,Z2580,Z4006⟩,⟨Z621,Z1773,(R u120 Z2886 120),Z4165⟩,⟨Z899,(R u101 Z1985 101),Z3375,Z899⟩⟩,⟨⟨Z181,(R Z1180 u95 95),(R u106 Z2366 106),Z3830⟩,⟨(R u106 Z500 106),(R Z1522 u32 32),Z2650,Z4048⟩,⟨Z718,Z1817,(R u121 Z2943 121),Z718⟩,⟨Z943,(R u120 Z2045 120),Z3456,Z943⟩⟩,⟨⟨Z288,(R u121 Z1274 121),Z2413,Z3924⟩,⟨Z545,(R (R Z1576 u32 32) u63 63),(R u120 Z2690 120),Z4089⟩,⟨(R Z771 u95 95),(R u37 Z1879 37),(R u121 Z3138 121),(R Z771 u95 95)⟩,⟨Z990,(R u121 Z2106 121),Z3545,Z990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
