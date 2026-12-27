import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s1864183 : Store4 := (node (node (node (node (node (lf 57349) (lf 991285) (lf 57349) (lf 57349)) (node (lf 7449600047) (lf 3195211) (lf 7449600047) (lf 7449600047)) (node (lf 181425459019852) (lf 92369580261406) (lf 181425459019852) (lf 181425459019852)) (lf 193520556802128)) (node (node (lf 29139004497941) (lf 140754267390142) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 3490145) (lf 1499191) (lf 1499191)) (node (lf 16040714383) (lf 100066832859176) (lf 16040714383) (lf 16040714383)) (lf 8121032807)) (node (node (lf 117658348617879) (lf 3547567) (lf 117658348617879) (lf 117658348617879)) (node (lf 833265998702641304) (lf 3375481) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14430134471) (lf 126456051843126) (lf 14430134471) (lf 14430134471)) (lf 136904835915945)) (node (node (lf 56628540153895) (lf 3506487) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228309023) (lf 100065759117336) (lf 4228309023) (lf 4228309023)) (lf 16980386013) (lf 1648379043718479918))) (node (node (node (lf 4630683653) (lf 2039929) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 3342667) (lf 7583703087) (lf 7583703087)) (node (lf 5436448837) (lf 136350046027806) (lf 5436448837) (lf 5436448837)) (lf 15571132612)) (node (node (lf 12147990677) (lf 17249050865) (lf 12147990677) (lf 12147990677)) (node (lf 12752191671) (lf 3457383) (lf 12752191671) (lf 12752191671)) (node (lf 6510223437) (lf 131952670539816) (lf 6510223437) (lf 6510223437)) (lf 8121032805)) (node (node (lf 153933305774088) (lf 3375385) (lf 153933305774088) (lf 153933305774088)) (node (lf 4094124061) (lf 3506553) (lf 4094124061) (lf 4094124061)) (node (lf 2040033) (lf 126458870415456) (lf 2040033) (lf 2040033)) (lf 136905372803241)) (node (node (lf 10920940892388331929636) (lf 3440961) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 21475344432) (lf 131951596797976) (lf 21475344432) (lf 21475344432)) (lf 53332690034775) (lf 16040911055))) (node (node (node (lf 2751537157) (lf 2072701) (lf 2751537157) (lf 2751537157)) (node (lf 7583703057) (lf 3539287) (lf 7583703057) (lf 7583703057)) (node (lf 15906611405) (lf 1753174) (lf 15906611405) (lf 15906611405)) (lf 1612345848116068390)) (node (node (lf 47830836387863) (lf 1157563659344281824) (lf 47830836387863) (lf 47830836387863)) (node (lf 12752183446) (lf 3211631) (lf 12752183446) (lf 12752183446)) (node (lf 1761491) (lf 123157382692916) (lf 1761491) (lf 1761491)) (lf 66528037642281)) (node (node (lf 103914654638229) (lf 3522841) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107765) (lf 3383707) (lf 8389107765) (lf 8389107765)) (node (lf 6376104027) (lf 131956697071716) (lf 6376104027) (lf 6376104027)) (lf 62129722662989)) (node (node (lf 101166882300040) (lf 3547567) (lf 101166882300040) (lf 101166882300040)) (node (lf 15369609413) (lf 92369446043676) (lf 15369609413) (lf 15369609413)) (lf 12913148743045081579550) (lf 13577312605488510992432))) (node (node (node (lf 1543675923) (lf 1153060609606779068) (lf 1543675923) (lf 1543675923)) (node (lf 12617973941) (lf 3318163) (lf 12617973941) (lf 12617973941)) (node (lf 6375989319) (lf 1966192) (lf 6375989319) (lf 6375989319)) (lf 1908841)) (node (node (lf 47830836371463) (lf 3326211) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107875993) (lf 3457393) (lf 101717107875993) (lf 101717107875993)) (node (lf 188022797295686) (lf 136351522422836) (lf 188022797295686) (lf 188022797295686)) (lf 136904835916005)) (node (node (lf 88521357631633) (lf 3522857) (lf 88521357631633) (lf 88521357631633)) (node (lf 16912982172) (lf 86871619387416) (lf 16912982172) (lf 16912982172)) (node (lf 53332555702301) (lf 136355548954736) (lf 53332555702301) (lf 53332555702301)) (lf 139104127590605)) (node (node (lf 163831125229612) (lf 3457353) (lf 163831125229612) (lf 163831125229612)) (node (lf 1477237857751449668) (lf 125354795368476) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 14966972575) (lf 9445818463007429755056)))) (node (node (node (node (lf 141838207991812) (lf 1024101) (lf 141838207991812) (lf 141838207991812)) (node (lf 1450033) (lf 3244363) (lf 1450033) (lf 1450033)) (node (lf 1695949) (lf 98966650126366) (lf 1695949) (lf 1695949)) (lf 1876069)) (node (node (lf 10182836931262867980292) (lf 140753462083774) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 3514795) (lf 34638307581975) (lf 34638307581975)) (node (lf 1712209) (lf 123156577386536) (lf 1712209) (lf 1712209)) (lf 7047274537)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 4228358203) (lf 3424633) (lf 4228358203) (lf 4228358203)) (node (lf 1843415) (lf 131953610063926) (lf 1843415) (lf 1843415)) (lf 136905372803301)) (node (node (lf 56627600613383) (lf 3522871) (lf 56627600613383) (lf 56627600613383)) (node (lf 11732412989545260630046) (lf 123155503644696) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16980353229) (lf 1648378493358686254))) (node (node (node (lf 4765048839) (lf 25233924200) (lf 4765048839) (lf 4765048839)) (node (lf 3288703017) (lf 3359063) (lf 3288703017) (lf 3288703017)) (node (lf 6241755205) (lf 1376296) (lf 6241755205) (lf 6241755205)) (lf 15839568068)) (node (node (lf 1237015) (lf 17249050849) (lf 1237015) (lf 1237015)) (node (lf 104465954168982) (lf 3506535) (lf 104465954168982) (lf 104465954168982)) (node (lf 62128917192781) (lf 136350717116456) (lf 62128917192781) (lf 62128917192781)) (lf 66527500738601)) (node (node (lf 10268893333) (lf 3424537) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 3539321) (lf 8389107771) (lf 8389107771)) (node (lf 1843353) (lf 131956428636256) (lf 1843353) (lf 1843353)) (lf 1080992019110461608)) (node (node (lf 10920940888539839889416) (lf 3473729) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 21475328048) (lf 136349643374616) (lf 21475328048) (lf 21475328048)) (lf 53332690001999) (lf 131957436235982))) (node (node (node (lf 1677860873) (lf 68726792364093) (lf 1677860873) (lf 1677860873)) (node (lf 132503030800529) (lf 3277149) (lf 132503030800529) (lf 132503030800529)) (node (lf 15906480269) (lf 1835104) (lf 15906480269) (lf 15906480269)) (lf 15973810407)) (node (node (lf 47830433718279) (lf 3227907) (lf 47830433718279) (lf 47830433718279)) (node (lf 101717107974313) (lf 3285391) (lf 101717107974313) (lf 101717107974313)) (node (lf 1794259) (lf 125356405981236) (lf 1794259) (lf 1794259)) (lf 7584161833)) (node (node (lf 8117414157133615890572) (lf 3309863) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094009373) (lf 85771570872336) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 136354743648356) (lf 1810525) (lf 1810525)) (lf 13429788191944442740780)) (node (node (lf 127555161366664) (lf 3178821) (lf 127555161366664) (lf 127555161366664)) (node (lf 1630279) (lf 98966515908636) (lf 1630279) (lf 1630279)) (lf 15101321423) (lf 13577312605488242360368))) (node (node (node (lf 1220629) (lf 1139548160517701820) (lf 1220629) (lf 1220629)) (node (lf 103366442524820) (lf 3375457) (lf 103366442524820) (lf 103366442524820)) (node (lf 7449862223) (lf 2031736) (lf 7449862223) (lf 7449862223)) (lf 7047274597)) (node (node (lf 47832447049751) (lf 3350935) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614297257) (lf 3482023) (lf 136901614297257) (lf 136901614297257)) (node (lf 188022797295638) (lf 138550545711156) (lf 188022797295638) (lf 188022797295638)) (lf 128108608659625)) (node (node (lf 88521223381137) (lf 3195179) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 1245208) (lf 1564735) (lf 1564735)) (lf 68725987057693) (lf 131957302001868)) (node (node (lf 7315267629) (lf 3490121) (lf 7315267629) (lf 7315267629)) (node (lf 1477237857080344584) (lf 126454307012636) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 1843297) (lf 2048210)))) (node (node (node (node (lf 1409359877) (lf 1024053) (lf 1409359877) (lf 1409359877)) (node (lf 3288719401) (lf 3260747) (lf 3288719401) (lf 3288719401)) (node (lf 1794255) (lf 125354929586206) (lf 1794255) (lf 1794255)) (lf 59930162274341)) (node (node (lf 10537345173) (lf 137454927200446) (lf 10537345173) (lf 10537345173)) (node (lf 170428463505430) (lf 3539297) (lf 170428463505430) (lf 170428463505430)) (node (lf 6510223439) (lf 125355600674856) (lf 6510223439) (lf 6510223439)) (lf 66528037642341)) (node (node (lf 153933305790484) (lf 3277077) (lf 153933305790484) (lf 153933305790484)) (node (lf 1548349) (lf 3449251) (lf 1548349) (lf 1548349)) (node (lf 2040023) (lf 136351656640566) (lf 2040023) (lf 2040023)) (lf 132506789388457)) (node (node (lf 10847144912193109417990) (lf 3211583) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12819292319) (lf 125354526933016) (lf 12819292319) (lf 12819292319)) (lf 16980353181) (lf 16175194343))) (node (node (node (lf 1122313) (lf 140754200363192) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 3473751) (lf 7583703085) (lf 7583703085)) (node (lf 7315628109) (lf 1474612) (lf 7315628109) (lf 7315628109)) (lf 1892455)) (node (node (lf 47830433718291) (lf 17249018097) (lf 47830433718291) (lf 47830433718291)) (node (lf 12349530262) (lf 3539303) (lf 12349530262) (lf 12349530262)) (node (lf 7584096337) (lf 138549740404776) (lf 7584096337) (lf 7584096337)) (lf 7047258153)) (node (node (lf 51131384569877) (lf 3473689) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074925) (lf 3187075) (lf 4094074925) (lf 4094074925)) (node (lf 2039961) (lf 136354475212896) (lf 2039961) (lf 2039961)) (lf 1941613)) (node (node (lf 10920940892388331929608) (lf 3506497) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1613893) (lf 86871887822876) (lf 1613893) (lf 1613893)) (lf 53332690001951) (lf 1974385))) (node (node (node (lf 2751668233) (lf 1153060609606910172) (lf 2751668233) (lf 2751668233)) (node (lf 1482805) (lf 3211615) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 1867876) (lf 1695823) (lf 1695823)) (lf 15571148998)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 3375473) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761367) (lf 126455917625396) (lf 1761367) (lf 1761367)) (lf 8121032745)) (node (node (lf 52231030431767) (lf 3457321) (lf 52231030431767) (lf 52231030431767)) (node (lf 139100905971869) (lf 1179664) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332555816989) (lf 131956831289446) (lf 53332555816989) (lf 53332555816989)) (lf 139104396091621)) (node (node (lf 127555698237576) (lf 3342661) (lf 127555698237576) (lf 127555698237576)) (node (lf 6912925767) (lf 100066027552796) (lf 6912925767) (lf 6912925767)) (lf 15101321375) (lf 13577312604388730732592))) (node (node (node (lf 15944596496403) (lf 140754267521246) (lf 15944596496403) (lf 15944596496403)) (node (lf 12349513876) (lf 3440993) (lf 12349513876) (lf 12349513876)) (node (lf 16040714439) (lf 2064508) (lf 16040714439) (lf 16040714439)) (lf 57731273498665)) (node (node (lf 84023517546408279781031942) (lf 3482023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973658265) (lf 3506545) (lf 101716973658265) (lf 101716973658265)) (node (lf 188022327394326) (lf 123157516910646) (lf 188022327394326) (lf 188022327394326)) (lf 136905372803303)) (node (node (lf 29139809902597) (lf 3309867) (lf 29139809902597) (lf 29139809902597)) (node (lf 4228341815) (lf 92369177608216) (lf 4228341815) (lf 4228341815)) (lf 12839492372788972978204) (lf 138554573168844)) (node (node (lf 3288719399) (lf 3539273) (lf 3288719399) (lf 3288719399)) (node (lf 1477237857751449608) (lf 136349911810076) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 193520556818524) (lf 1024121)))) (node (node (node (node (lf 2483200005) (lf 827445) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688745) (lf 3293515) (lf 62125695688745) (lf 62125695688745)) (node (lf 14631420108) (lf 131951999451166) (lf 14631420108) (lf 14631420108)) (lf 15839592677)) (node (node (lf 12147957909) (lf 17249050873) (lf 12147957909) (lf 12147957909)) (node (lf 170427993604118) (lf 3359079) (lf 170427993604118) (lf 170427993604118)) (node (lf 62128917192783) (lf 126455112319016) (lf 62128917192783) (lf 62128917192783)) (lf 62129454227497)) (node (node (lf 153933305790472) (lf 3277079) (lf 153933305790472) (lf 153933305790472)) (node (lf 4094124085) (lf 3473785) (lf 4094124085) (lf 4094124085)) (node (lf 1761433) (lf 125359358771296) (lf 1761433) (lf 1761433)) (lf 136904835899561)) (node (node (lf 1384489) (lf 3375425) (lf 1384489) (lf 1384489)) (node (lf 21475344444) (lf 126454038577176) (lf 21475344444) (lf 21475344444)) (lf 1826911) (lf 16175194319))) (node (node (node (lf 22541666164741) (lf 2072827) (lf 22541666164741) (lf 22541666164741)) (node (lf 7583703081) (lf 3490135) (lf 7583703081) (lf 7583703081)) (node (lf 15906480325) (lf 1490998) (lf 15906480325) (lf 15906480325)) (lf 1612349146718330950)) (node (node (lf 30238650343447) (lf 141304224751857) (lf 30238650343447) (lf 30238650343447)) (node (lf 104465954168982) (lf 3309933) (lf 104465954168982) (lf 104465954168982)) (node (lf 62128917192721) (lf 100067638165556) (lf 62128917192721) (lf 62128917192721)) (lf 8121098345)) (node (node (lf 103914386186389) (lf 3490073) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094074909) (lf 3219847) (lf 4094074909) (lf 4094074909)) (node (lf 136354475983000) (lf 126459138850916) (lf 136354475983000) (lf 136354475983000)) (lf 68727060930661)) (node (node (lf 10920940892388331913224) (lf 3522881) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1459221259950268420) (lf 1277980) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 52232909938719) (lf 13577312605488510992464))) (node (node (node (lf 92919001391241) (lf 1153060609606910140) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661720085) (lf 3293535) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376005711) (lf 1884262) (lf 6376005711) (lf 6376005711)) (lf 15973802182)) (node (node (lf 47830836371475) (lf 3260675) (lf 47830836371475) (lf 47830836371475)) (node (lf 136901614297269) (lf 3441009) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232641372183) (lf 131953475846196) (lf 52232641372183) (lf 52232641372183)) (lf 132506789404901)) (node (node (lf 8191210140627843104910) (lf 3506473) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685050012) (lf 125353990062096) (lf 12685050012) (lf 12685050012)) (node (lf 68725987057741) (lf 136354877866086) (lf 68725987057741) (lf 68725987057741)) (lf 139104396091597)) (node (node (lf 385069) (lf 3424585) (lf 385069) (lf 385069)) (node (lf 14362984647) (lf 123155772080156) (lf 14362984647) (lf 14362984647)) (lf 14967038111) (lf 9445818464107209818288))) (node (node (node (lf 15944596496389) (lf 140754267521214) (lf 15944596496389) (lf 15944596496389)) (node (lf 103366442524820) (lf 3473761) (lf 103366442524820) (lf 103366442524820)) (node (lf 16040845519) (lf 98967321215016) (lf 16040845519) (lf 16040845519)) (lf 7584161895)) (node (node (lf 100615985504407) (lf 3514795) (lf 100615985504407) (lf 100615985504407)) (node (lf 136901614280873) (lf 3539313) (lf 136901614280873) (lf 136901614280873)) (node (lf 1540282755446259734) (lf 125356540198966) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 132506789404841)) (node (node (lf 55528894308389) (lf 3359031) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228309039) (lf 98966247473176) (lf 4228309039) (lf 4228309039)) (lf 16980353243) (lf 1957999)) (node (node (lf 7449468967) (lf 3162443) (lf 7449468967) (lf 7449468967)) (node (lf 1477237857751433224) (lf 1294366) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 193520556818512) (lf 991333)))))
set_option maxRecDepth 65536 in
private def p1864183 : Prog := (q (q (q (q (q (q (q (q (w 0x4e21adc0e101cd 0x59417e435d81ea 0x92c162829c86bf 0x90c145813e8497) (w 0x5b4121c0470492 0xd8e168828a86c3 0xa3411e82a90321 0x68c030813f047b)) (q (w 0xb4412f428d81ea 0xaa601a804484bf 0x4ec1b2c3630491 0xda601d80a486cf) (w 0xa021b5c20f0429 0x83c10c436d859e 0xdc6168829a86df 0xa2a055c0e50155))) (q (q (w 0x4e609c828b86e2 0x9b4150c2a30541 0x85a1b9c17f06e3 0x8ac1b74375841e) (w 0xde601382f286ef 0xdee0a981cd0435 0xa1a1bec027066d 0x1e4080825d0532)) (q (w 0xe0606a821886ff 0xde21c1c0db01d1 0x83c1c04379804a 0x89c106438182ca) (w 0xe1e05f820c870b 0x9a613482c50585 0x1e2153c2d1054d 0x2b4187425d84ba)))) (q (q (q (w 0xb4613380e68587 0x9da1c4c20705c9 0x3f414e8277858a 0x872162c17f053b) (w 0x8ec11c438b841e 0x69c02f80688473 0xe36096817e8477 0xdc60be837101cd)) (q (w 0x60209cc13902f9 0x984053438f825a 0x1b2053c28f047e 0x9ec11f8257011e) (w 0x8fe0d9812d01fa 0x9ea130c03106c1 0x95e12b827b8546 0x602128c24104a1))) (q (q (w 0x8cc001428f8246 0x90412c4233846a 0x9061208262846b 0x96609681b301f9) (w 0x2dc04e4263802a 0x3ee00a80fa86c3 0x4020d6c1ad06a1 0xaec15c42838506)) (q (w 0x8ea1c8c29f0573 0xaec13c423b811e 0x1241c9c24d04f3 0x4f21cac01504b2) (w 0xaec12a40a7814e 0x4f215dc24d04ab 0xd9601a82a906ca 0x8921cbc20f043d))))) (q (q (q (q (w 0xa2c0bf439981ca 0xe4c023428b827e 0x4041b682948727 0x2dc106429582e2) (w 0x624087818686db 0x6260e681f0821f 0x6cc1cdc01500d9 0xe7e0dc8194873b)) (q (w 0x2b21d0c1750441 0x75410b43a38056 0x8e611c8002842f 0xe960d881ab06a1) (w 0x642137c27104dd 0x9bc074427181ea 0x2d401f80aa874f 0x9c60cd82708157))) (q (q (w 0x1e2001c2370005 0x9fc080407984b6 0x96e1408100846f 0x40213fc2850201) (w 0xa240804281850e 0x93e151824e8203 0x1e211bc2cd046d 0xb3c12d4079859e)) (q (w 0xe159800284b7 0xa5a13fc2b304fd 0xa6414042858532 0xa1e07083688503) (w 0x39a120c2410149 0x3d419a426984d2 0x7fc10083328513 0xa6606280ea852f)))) (q (q (q (w 0x882151c12d01fd 0x77c0f84221841e 0x7440f742b3839a 0xb3600f804883a3) (w 0xb3e0c0837b03e9 0x94402380a300d9 0xc123406d846a 0xabc0e9403d807a)) (q (w 0xc12240a38502 0x64603081908007 0x7d2088c1110431 0x3aa0e9c06f030a) (w 0x91610582cb04de 0x882123c11b03dd 0xc01142af81ca 0x8e12882ca8007))) (q (q (w 0x8cc149801d02b9 0x82a00ec28304fe 0x31407340238046 0x5407e436981b6) (w 0x12415d806e86f7 0xdbe114836e8577 0x9721d4c02b0161 0x602045c0850116)) (q (w 0x7940c9429d853a 0x5c20dec1bd0757 0x89c1ba417182a2 0x6b60d981ac875b) (w 0x3a21d7c2270441 0x5fa1d8c26f00da 0xbba125c0490496 0x80c18a43b38052)))))) (q (q (q (q (q (w 0x44608883ac8407 0xdaa1dac1db0759 0x2920ebc1d702c6 0x782017c02f01c2) (w 0xa8416441e18562 0xc940d2832886d7 0xede1b1835c834b 0xee60f983910301)) (q (w 0xca21ddc201063d 0x5b40bf43bd835e 0xf060dc8192877f 0x4f21e1c3630279) (w 0x90414843c5806a 0xa460d7820a8483 0x89210ac2290429 0x79410e4225841e))) (q (q (w 0xf1e0b2821a843b 0xf2616083630789 0x29a1e5c1d5030d 0x23c0f940a780c2) (w 0xf3e0b6817c879b 0x85610781d50429 0x2721e8c0d101cd 0xe821e9c0b70052)) (q (w 0x6bc1aa43a18456 0xd405243d58342 0x48609081ea814b 0x98600a80f504c1) (w 0x86a1ebc1670275 0x9140a981cd018a 0x244097818103ea 0x4be09681f28123)))) (q (q (q (w 0x3de0c9811d01ed 0x442089c11303b5 0xf2a088c227041e 0x44c029411d8386) (w 0xf6e115838a87b3 0x4f21eec0bb0419 0xf721efc0f5005a 0xd9c02243dd8392)) (q (w 0x63e07a818e86cf 0xe2a09ec0f50279 0x1ec05143e1844e 0x4ea03dc1ef03e6) (w 0xaba0b7c03102de 0xc402343e38456 0x20c09181f887cb 0x7e613f82928247))) (q (q (w 0x22a01cc0390275 0x22e07380eb01ba 0x64a059c0b30131 0xfc057427f836e) (w 0x3d41e1403f8172 0x25e04b80ea815f 0x3ba05cc153071d 0x602149c23904ea)) (q (w 0x3fe09480ff0216 0x8e21f3c08f03e9 0xe32016c02d0066 0x82a11cc2c90542) (w 0x45c0f9426984d2 0x5d41f1411b8236 0x1bc03e806482eb 0x5d4198406580d6))))) (q (q (q (q (w 0x1ae19783030676 0x1f61a180ab060d 0x1e002800700dd 0xcfc1a381750609) (w 0xe3615783068677 0xc6418b81e504fd 0x21c0fa41e5862a 0x26a043c1ef03c6)) (q (w 0x97213fc33d016a 0x44c10d43e381be 0x354107805306de 0x46408b80f880a7) (w 0x31c066825c8227 0x45e065837e818f 0x2b2065c0cb04d1 0x5d418040ad8082))) (q (q (w 0xc6a196c32d0642 0x6521b0c30d06c2 0xfa60e080f781ee 0xc221c8c39103e5) (w 0x832055c0ab02da 0x8f41e2420d8382 0x7540e28186847b 0xfae13782be878b)) (q (w 0x3a2088c1110769 0x83c1d043b587d6 0x2be05782488743 0x4f20f4c1e907b5) (w 0x9061d780db0482 0x7d2106c0bb0419 0x3741f141f58572 0xc240b382ae87b7)))) (q (q (q (w 0x47c11043e382da 0xe7a08fc20f043e 0xf2c18a439f81e6 0x6ae0cc830b0356) (w 0xc620d2c3a50349 0x6ae0d880670356 0xe5a0dbc1b7030d 0x5b41c6439783d6)) (q (w 0x54125438d82ce 0xe5e08f83968497 0x1400382570545 0x95e1b980ea800b) (w 0x27a1b9c0d5013d 0x63a04fc0d50052 0x12c05640d58336 0x39405083610586))) (q (q (w 0x12e05b80950152 0x61c15c82b30325 0x540dc8049049a 0xd5204ac08f0366) (w 0x9f2056c1b30346 0x79c083418f874e 0x59c0cdc2270716 0x18407a823c8567)) (q (w 0xc8c0d8834a86c3 0xe9e0da83bc874b 0x6da0d5c1ab0615 0x6a418a41b783aa) (w 0xfae1038352877b 0x81c18643ed8672 0x17c15d43ef862a 0x17e0d3808f002a))))))) (q (q (q (q (q (q (w 0xc120d3c20706a1 0x92c0b3816d055e 0xd2a02fc05f025a 0xe52125c3590292) (w 0xaee08e8319073e 0xaec08e80950495 0x256185831b07de 0x5fc06d8167075d)) (q (w 0x92e13782a101d2 0x77c0f982bf057a 0xf0404781b3025a 0x52408e82e305d2) (w 0xfbc04a82eb05ba 0x4761c8817e812b 0x540da80230091 0x6d60b282ee8047))) (q (q (w 0x2520f9c2070629 0x8e04a83bb0046 0x8c15dc20105bd 0x3c40c54023812a) (w 0x83418d409583b2 0x3c4113831a81e3 0xc32011c30f0046 0x972011c0230402)) (q (w 0xcda078c0c901a6 0xb241488297036e 0x8c10082a9049e 0x36c1eb83ae836f) (w 0x92412f8363014a 0xc6c01a8045006a 0x8e16d81b70046 0x1ba022c135029d)))) (q (q (q (w 0x5ec0224097812e 0x6de11c8290808b 0x93c12a826d012d 0x540d98047049a) (w 0x5d417641d9811e 0x80418d420d85ee 0x93e06d82688473 0x622106c20d05e9)) (q (w 0x8d404b41898102 0x4dc0bf409784de 0x25c13e82a504c6 0x54096808f03b2) (w 0xfa418580978366 0x52418981350632 0x8e11c8023037a 0x766148836b071d))) (q (q (w 0x8ca011c0230619 0x2400240398072 0x23c12b40058366 0x8c16d4009825a) (w 0x33c1af82188047 0x841b341b3818a 0x97c1434021806a 0x41c09981fa8467)) (q (w 0x8e60eb820f0267 0x35c0b2821503e5 0xbc401082dc81af 0xbb401082d883e7) (w 0xbec01082e684af 0x7cc12b803b051a 0x4140bc819a8043 0xee0eb820f0266))))) (q (q (q (q (w 0x29a07ec39301f9 0x53416e40a781ea 0x66e0a682da82f3 0x66c01a80a70615) (w 0x6f60de8316814f 0x12c18740a7814e 0x12e0538209026a 0x9c2053c1610429)) (q (w 0x7fc1a341f380c2 0x9760ff831484af 0x3d41b183a3027d 0xa1e1008330827f) (w 0xd42146c0610479 0x67c193429783fe 0x7a2056c0ad0652 0x68c1b0417382e6))) (q (q (w 0x22e078808a83d3 0xaa609481590301 0x22c06f808501d1 0xa8414781f6810b) (w 0x82c12282c90106 0x75408381e70356 0x3140b1815f02a6 0x9740ea8375042a)) (q (w 0x7fc192408b8626 0xdfc04081f081bf 0x6dc14b41078146 0x58e04c830c82bf) (w 0x9120d5c08b0631 0xc2c0d8c08f0362 0x8620fbc1ab018a 0xb24150820f0172)))) (q (q (q (w 0xe9c0d581f70416 0xe0c10f40b98116 0x9bc15c81f103be 0x23c10782cb058e) (w 0xd2c1d283230416 0x7dc1ba81cd0116 0x9c13f408b8172 0x39c04683da8173)) (q (w 0x22416741ab81d6 0xa040d580c501e2 0xaa40b581690357 0x86a0fbc12d036e) (w 0x3a406280f10312 0x4ac16740f1848a 0x91407880c50502 0x594014805281e3))) (q (q (w 0x4ec01b803880a7 0xe60fc815c806f 0x5760b283d9078d 0xcda007c00f0599) (w 0x8a4045407d80fa 0x3c20fcc17b0313 0xb2c137815302aa 0xb1c15c82c90542)) (q (w 0x5a408340f18416 0xb3c09380f102fa 0x3a406280d30192 0x23c10782110362) (w 0x9bc06f81ff06a2 0xae416482a10596 0x7e40d2820b058e 0x9402d815c8193)))))) (q (q (q (q (q (w 0xccc0668078804b 0x164071805304ca 0x5bc09d8305006a 0xbe4108817d0072) (w 0x14c199405b8186 0xa0418280c700b2 0xb9402d816902da 0x7340f88081004a)) (q (w 0x31416783c7024e 0x9bc04781b101d2 0xb5c16083630596 0xd4416382b90122) (w 0x83c10582c90542 0x69406f80c905f2 0x602012c1ff03f2 0x9409583e7021a))) (q (q (w 0xb2416382a10572 0x7e40d283510416 0x3ba012c0df03fe 0x4b412c80f90022) (w 0x78c03b80a280a7 0xac402980f5010e 0x1ec11b825b04e6 0xb2413d8053825a)) (q (w 0x16610582c70572 0xcdc1be80b50139 0x441db806500ba 0xa0c12980370002) (w 0x8541a183290502 0x554092816d06c6 0xf3c1df81b702a6 0xb2c11a816d0466)))) (q (q (q (w 0xb2415082a90582 0x80403e40018416 0xca4008c281010a 0xb2c1378025042a) (w 0x5f40aa81b70552 0xb24150817f024a 0x7dc19040378416 0x4b403d81df0732)) (q (w 0x60c10883290602 0xb2415082cb04de 0x83c10582c70572 0x4202dc025042a) (w 0x84410a805b00b2 0xb2c13780250306 0x82c16482a10552 0xdc0b4816b02ce))) (q (q (w 0xde11483188023 0x440a98181025a 0x940bd808b0002 0x610582c90542) (w 0x460bd80370115 0xf9c1854025836e 0x4b40c08039021a 0x940b581690422)) (q (w 0xae416482a10022 0x6000820b058e 0x4008c2090089 0x40fc83a68003) (w 0x760ac801c8003 0xedc18b81bf0755 0x57c10582c10002 0x54c10a8318804b))))) (q (q (q (q (w 0xb24150817d036e 0xdca012c0250416 0x6ec03a4037817a 0xbcc17d8017017a) (w 0x27c17c401785a6 0x16609681a6808b 0x77c18b80d50629 0x31407380db0446)) (q (w 0x8a4107821d06de 0x96c03f81e080b7 0xc5c18a80d504e2 0x16c0a981810252) (w 0x7b41078229043a 0x940b4816b02ce 0xb0415382cb04de 0x16e10582c90542))) (q (q (w 0x19609682a90355 0xd4403280bd0089 0x410781ff0666 0x9bc012816902d6) (w 0xae416482a10596 0x16c100820b058e 0x6040918244808b 0x8a410b8153018a)) (q (w 0x16e0ea820f042a 0x71402d836b0415 0x5c01b830c80b7 0xe408580f901ea) (w 0x83c108806506f2 0x9ec18c80910302 0xb2415082c70572 0x82c165826f00b6)))) (q (q (q (w 0x5ac0b480450402 0x5e1078001004a 0x16c00b812d0631 0xbfa00bc001008a) (w 0xfa012c02502da 0x4012830f01ca 0xb92008c011002e 0x684008401783fe)) (q (w 0xeac0ff834e804b 0x440cc8001078a 0x6bc18c4001804a 0xb92000c0010022) (w 0xb7417082e703e6 0x9600082568023 0xde0c480a704b9 0xa1a01cc0f501f5))) (q (q (w 0x3d40c8403f8002 0x11414c80b8808b 0x9bc047800105c6 0x82c16082a70596) (w 0x114021814e808b 0xd24191834b007e 0xdc1d38001026a 0x7fc19d403f8412)) (q (w 0x9441b0801507ca 0x52c16d820b0596 0xdc1d3800101be 0x52c15d4045807e) (w 0xcb401883c280b7 0x3d416082110792 0xd0c0ba830680cb 0x18c02e829280ef)))))))) (q (q (q (q (q (q (q (w 0x23c1ce806f00d6 0xdec1f2810900ee 0x1941b080150072 0x410880f507be) (w 0xb2c11a82510306 0xb2413d82c106c6 0xfc022805b0416 0xb7202dc037074e)) (q (w 0x52c174405d8296 0x58414c837680df 0x1de04782cb04de 0x176105805d00de) (w 0x11c077802d04e9 0xf94084820d001e 0xd8400a803906f6 0x94413d805d00ca))) (q (q (w 0x3d410582cb0592 0x16c1c081830002 0xfc01b83a7008a 0x82a007c03f0456) (w 0x3c193835500ee 0x3e01b83a7007e 0x5e00b814b0049 0xc3c05881750081)) (q (w 0xe60008312806f 0x4f201fc2db0296 0x4f2020c363006a 0x36c01b40318062) (w 0x4d405980c501ce 0x104018806b061e 0xe402180010422 0xb041b182cb04de)))) (q (q (q (w 0xfc00782010416 0x3c12e83c507aa 0x36c1d04001862e 0x3141ad82ff04d2) (w 0xddc10582cb04de 0xda007c02502c2 0x10c09a80c5049e 0x940b0800f06ee)) (q (w 0x4ca007c3bd002e 0xe404a820f02e6 0xd3a000c001001e 0x5341f6400f840e) (w 0x41f640178002 0x8d411d8358804b 0x7cc03082ad0452 0xd4c19583570672))) (q (q (w 0xde000831a8063 0xcd416f81e9063d 0x59415980208073 0x8e406b810506de) (w 0xe140e581d70076 0x5c01280a10182 0x8411380308043 0x8600b80390002)) (q (w 0x59c1b880cf0369 0xdbc06d838b02a6 0x8e406b811f03ce 0xd641f18008804b) (w 0x2600083450366 0x68c07a80590589 0x25c1ca4031802a 0xe24018838d0073))))) (q (q (q (q (w 0xc2c00483850182 0x17a004c20f01ea 0xc9c1a082e7012e 0x940e5800906aa) (w 0x261898021002e 0xfaa012c22705d5 0xd62018c001045e 0xc4113832b0072)) (q (w 0x5c00080f5004a 0xd32007c00f0012 0x4004800f044e 0x3e117803a8013) (w 0xb408081550271 0xedc124401f803e 0xce200fc01f0092 0x9841818001001e))) (q (q (w 0xaba007c2df063e 0x4b41628167044e 0x984181800f066e 0xa24197819d002a) (w 0xccc16f8331063e 0x840048339066a 0xfaa004c001002e 0x3e00480010292)) (q (w 0x2400781490671 0x5e419540098002 0x4fc06d82d0801f 0xda00bc0c50152) (w 0x7c12140218336 0xf8c16281250252 0x67400a828d068a 0xd341a9832b05fa)))) (q (q (q (w 0x241c080f50002 0x7e004804b0042 0x23c156824b0555 0xba41718011025a) (w 0xdb40a68001001e 0x902007c1cb0012 0x4b401a828b02ce 0x3d419183290642)) (q (w 0x5ac0b4801c8023 0x18c162829d000a 0x23c11f812d072a 0xa3419e834305ea) (w 0xdb40078011002a 0x7c05681cb006e 0x3d400482110702 0x2d400b809a801f))) (q (q (w 0x8a40074011804e 0x3e40c283e6802f 0x8d413d82b500d2 0x7cc15682ab054e) (w 0x7604780f500c2 0x4600080ab0021 0xea200ec01d0689 0x5418480fd01ca)) (q (w 0x7400882eb04c2 0xd4c1958359025a 0x407a8009069a 0x3c1138017015a) (w 0x52401b4009862e 0x59c08e40098012 0x83c10f822103be 0x5340258022801f)))))) (q (q (q (q (q (w 0xa8a008c009006e 0x954096808f03a6 0x14a00bc2b904f2 0x5c0bf811902d2) (w 0x3fc18c812d04c6 0x94413c82b9054a 0x84401a8047049a 0xe0a00ec015035a)) (q (w 0x23c00b800f04d6 0x741a1833f025a 0x262007c015035a 0x7613580eb018a) (w 0x23c00e80170629 0x5400780b70632 0xc2c01182db035a 0xc4c0048011006e))) (q (q (w 0x240a680368013 0xdc0a48037044e 0x46c0a882948013 0xc72007c17f0302) (w 0x4ac0e8401183fa 0x7e0578046803b 0xe5a010c2050639 0x960108023844e)) (q (w 0xc6a013c08f0615 0x7ea016c2db029a 0x400840318262 0xc201bc3110023) (w 0x440164031841e 0x440a383108023 0x3440b1401185b6 0x7f403d402d818a)))) (q (q (q (w 0x4340dd81eb022a 0xae41e681ef0616 0x6dc1488151058e 0x60c0cc81df03b2) (w 0xf201dc319025a 0x15400c81370016 0x1241cd800704c6 0x8d413b80e9008e)) (q (w 0xafc15b826f04a2 0x5404783cd023a 0xec18d81c70616 0x4b4008819903be) (w 0xec415f40078632 0x2e00a808f079a 0x35418e81570529 0x31407082a70222))) (q (q (w 0x3ac07482b502a2 0x7b4097811d0772 0x5c201dc315025a 0xf607083db050a) (w 0x44418e8157022d 0x54401e80e7018a 0xa8406a838f02fe 0x7b415a82bd054e)) (q (w 0xeb201ec315025a 0x73c18e802306d2 0x234044803d03de 0xc5409681ed0076) (w 0xbc14a403b862e 0x741c7817f02a2 0xa9c15c82a101aa 0x99c135826d04be))))) (q (q (q (q (w 0x40c08a81db0076 0x70418a831703d6 0x2c18581ed038e 0x77c0cc8011025a) (w 0x760a283108017 0x772017c3b5025d 0x71c1f08187021e 0x9ac0e781f48077)) (q (w 0x20c0e380e9062a 0x3f4006807100ea 0x4405d82c30056 0x63c131402b861e) (w 0x894118403d811e 0x36c0b381df0446 0xc60188310807f 0x44c1bf40018002))) (q (q (w 0x1c0c580dd01da 0x73c1118315030e 0x434000831d0462 0x7bc0468089039a) (w 0x7b406d803f025e 0x5440b3812d02f6 0xb2413d81d9036e 0x6bc10582c70572)) (q (w 0x91c1bf40078636 0x9a406581570426 0x23416382b902a2 0xb2c13780e90112) (w 0x418e403f8416 0x6dc0ec803f0003 0xba01fc12d035e 0x90418b402f804e)))) (q (q (q (w 0xc3c005803501ee 0xbfc11383e1055e 0x59c008813502da 0x2e01f831b0062) (w 0x704079803d0615 0xf60088193032e 0xbe0cc81c1005d 0x654107814103f5)) (q (w 0xf40ef802f01ee 0xc5c1ae80308083 0x5fc14d83630082 0xfc18d812d0016) (w 0x2fc01380e88017 0x9c01680e6804f 0xa9413783d1061a 0x2c18e803f0636))) (q (q (w 0xb61d9809c804f 0x3d401c802b0615 0xfc18d812d014a 0xf44133825f033e) (w 0x74005831d0022 0xc2a00ec03f0636 0x2fc188802b86c2 0xf4c0168145061e)) (q (w 0xbbc0cf801d061a 0x44013838f02b6 0xfc18d800b063a 0xbc0a280f68017) (w 0x2c18b803d03be 0x1a005c03f0636 0xa00ec00b028a 0x25c00280190066))))))) (q (q (q (q (q (w 0x124023838f009a 0x9ac126829f01d6 0xc5400a808f002e 0xfa40cc81b90616) (w 0xc5c00e831101ee 0xe00580070022 0x2dc05f802b061d 0x6c1b2830e800b)) (q (w 0xc34002809d0152 0x67c10280f50022 0x36c0038023063a 0xc0c681ed0016) (w 0x36c0128006800b 0xc0c681ed0016 0x48401d8202802f 0x364028804f00ae))) (q (q (w 0xc7405f8163013a 0x6340f680db0046 0x5dc00b830d0006 0x14188800b000e) (w 0xafc07f800e8033 0x23c036827d054a 0xbfc00c830b002a 0x67c008812d01c2)) (q (w 0xe00580050006 0xc18780b70151 0x36c0038017061a 0xa406c40038016) (w 0x161868163013a 0x1e00181490625 0xdc00181430625 0xc6a001c0070636)))) (q (q (q (w 0xc18c400783fa 0x6a40d081e48017 0xc0f2400f8006 0x560de800a8007) (w 0x5e1c382050619 0xc3200ac18d0029 0x2dc1864019817e 0x761b6830c8037)) (q (w 0xc4412e81450635 0x81c00d80048047 0x5418b81e9061e 0x1c0088023062a) (w 0x8c0338009063a 0x24c00982d4800f 0x724008800d00e6 0xc6c003830b0016))) (q (q (w 0xd400f400984ba 0x8c11683dd061e 0x1c185800b0022 0x97418d8015062e) (w 0x5c18540078012 0x3c18d822d0346 0x6641e5831d0006 0xe00381830016)) (q (w 0x1c0e183cb0041 0x8b400540098016 0x8f4030830a801b 0x1400e8019061e) (w 0xc4407a80110006 0x2c0e183cb028a 0x340038015062e 0x7f400040038012))))) (w 0x30636 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1864183 : (runProg 5 (evenMask 217) (s1864183,get4 s1864183 0) p1864183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h64 h81 h106 h108 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1864183 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u58 (R u57 Z2950 57) 58),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1144 21),Z3663,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3963,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨Z471,(R u127 (R Z3260 u123 123) 127),Z471,Z471⟩,⟨Z1341,Z3762,Z1341,Z1341⟩,⟨(R u101 Z2000 101),Z4018,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u36 Z2655 36)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3339,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1441 u96 96),Z3858,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u108 Z2198 108),Z4058,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z2682⟩,⟨⟨Z945,Z3578,Z945,Z945⟩,⟨(R u32 Z1559 32),Z3924,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u106 Z2367 106),(R (R Z2830 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3052,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1191 32),Z3670,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u37 Z1906 37),Z3978,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R (R (R Z2591 u82 82) u113 113) u122 122)⟩,⟨⟨(R u106 Z504 106),(R u127 Z3292 127),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),Z3789,(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩,⟨(R u36 Z2022 36),Z4030,(R u36 Z2022 36),(R u36 Z2022 36)⟩,(R u36 Z2661 36)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z3432,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1503 32),Z3863,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u108 (R u106 Z2261 106) 108),Z4134,(R u108 (R u106 Z2261 106) 108),(R u108 (R u106 Z2261 106) 108)⟩,Z2691⟩,⟨⟨(R Z1011 u28 28),Z3616,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3936,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,Z2383,(R u127 Z2849 127)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3158,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u32 Z1202 32),Z3724,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u101 Z1939 101),(R u81 Z3998 81),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z519,(R Z3316 u96 96),Z519,Z519⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),Z3820,(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,⟨(R u121 (R u106 Z2093 106) 121),Z4041,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩,Z2665⟩,⟨⟨Z709,Z3439,Z709,Z709⟩,⟨(R u32 Z1513 32),Z3881,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u37 Z2278 37),Z4144,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2765⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z3620,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u106 Z1755 106),Z3943,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z2408 u63 63),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z3207 u122 122),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z3756,(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨(R u37 Z1969 37),(R u81 Z4010 81),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2647⟩,⟨⟨Z530,Z3327,Z530,Z530⟩,⟨Z1428,Z3829,Z1428,Z1428⟩,⟨(R (R (R Z2191 u41 41) u44 44) u59 59),Z4047,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,Z2675⟩,⟨⟨Z805,Z3515,Z805,Z805⟩,⟨(R (R (R Z1550 u86 86) u93 93) u96 96),Z3919,(R (R (R Z1550 u86 86) u93 93) u96 96),(R (R (R Z1550 u86 86) u93 93) u96 96)⟩,⟨Z2344,Z4162,Z2344,Z2344⟩,Z2796⟩,⟨⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3656,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R u36 Z1839 36) u44 44),Z3953,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,(R u127 Z2428 127),Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u58 (R u57 Z2951 57) 58),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z1182,Z3665,Z1182,Z1182⟩,⟨(R u101 Z1889 101),Z3964,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2541⟩,⟨⟨(R Z484 u42 42),(R u127 (R Z3262 u123 123) 127),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1358,Z3763,Z1358,Z1358⟩,⟨Z2011,Z4025,Z2011,Z2011⟩,(R u36 Z2657 36)⟩,⟨⟨Z565,Z3341,Z565,Z565⟩,⟨(R u21 Z1449 21),Z3860,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 (R u106 Z2250 106) 108),Z4061,(R u108 (R u106 Z2250 106) 108),(R u108 (R u106 Z2250 106) 108)⟩,Z2684⟩,⟨⟨Z946,Z3579,Z946,Z946⟩,⟨(R Z1579 u63 63),Z3931,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u106 Z2372 106),(R (R Z2832 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1193 32),Z3716,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u37 Z1910 37),(R u81 Z3982 81),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R (R (R Z2592 u82 82) u113 113) u122 122)⟩,⟨⟨Z512,(R u127 Z3293 127),Z512,Z512⟩,⟨(R (R Z1390 u89 89) u123 123),Z3791,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2025,Z4031,Z2025,Z2025⟩,Z2662⟩,⟨⟨(R u108 Z595 108),Z3434,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u32 Z1504 32),Z3864,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u108 (R u106 Z2262 106) 108),Z4137,(R u108 (R u106 Z2262 106) 108),(R u108 (R u106 Z2262 106) 108)⟩,(R Z2696 u100 100)⟩,⟨⟨(R Z1013 u28 28),Z3617,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3937,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,Z2387,(R (R Z2855 u87 87) u117 117)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3178,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1227,Z3746,Z1227,Z1227⟩,⟨(R u101 Z1941 101),(R u81 Z4000 81),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R (R (R Z2642 u83 83) u113 113) u123 123)⟩,⟨⟨Z521,Z3321,Z521,Z521⟩,⟨Z1422,Z3823,Z1422,Z1422⟩,⟨(R u121 (R u106 Z2096 106) 121),Z4042,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩,(R u36 Z2666 36)⟩,⟨⟨Z723,Z3505,Z723,Z723⟩,⟨(R u32 Z1514 32),Z3896,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2329,Z4145,Z2329,Z2329⟩,(R Z2778 u53 53)⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z3632,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1765,Z3944,Z1765,Z1765⟩,(R u127 Z2416 127),(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z459,(R Z3209 u122 122),Z459,Z459⟩,⟨(R (R Z1337 u89 89) u122 122),Z3758,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u37 Z1972 37),(R u81 Z4012 81),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u36 Z2650 36)⟩,⟨⟨Z531,Z3328,Z531,Z531⟩,⟨Z1429,Z3830,Z1429,Z1429⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),Z4048,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,Z2677⟩,⟨⟨Z814,Z3519,Z814,Z814⟩,⟨Z1553,(R u81 Z3921 81),Z1553,Z1553⟩,Z2345,(R (R Z2802 u86 86) u117 117)⟩,⟨⟨(R u21 Z1080 21),Z3658,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R u36 Z1842 36) u44 44),Z3954,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,Z2435,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u58 (R u57 Z2953 57) 58),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1187 32),Z3666,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u101 Z1895 101),Z3973,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2560⟩,⟨⟨(R u106 Z498 106),(R u127 (R Z3263 u123 123) 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3764,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u36 Z2016 36),Z4026,(R u36 Z2016 36),(R u36 Z2016 36)⟩,Z2658⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z3417,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1500,Z3861,Z1500,Z1500⟩,⟨(R u108 (R u106 Z2252 106) 108),Z4062,(R u108 (R u106 Z2252 106) 108),(R u108 (R u106 Z2252 106) 108)⟩,Z2686⟩,⟨⟨(R Z962 u17 17),Z3608,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u127 Z1598 127),Z3932,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u106 Z2374 106),(R u127 Z2837 127)⟩⟩,⟨⟨⟨Z141,(R (R Z3100 u122 122) u123 123),Z141,Z141⟩,⟨(R u32 Z1197 32),Z3721,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u37 Z1913 37),(R u81 Z3984 81),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2594⟩,⟨⟨Z516,(R u127 Z3295 127),Z516,Z516⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),Z3792,(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩,⟨(R u36 Z2028 36),Z4032,(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u36 Z2663 36)⟩,⟨⟨Z690,Z3436,Z690,Z690⟩,⟨(R u32 Z1511 32),Z3866,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u108 (R u106 Z2265 106) 108),Z4138,(R u108 (R u106 Z2265 106) 108),(R u108 (R u106 Z2265 106) 108)⟩,Z2753⟩,⟨⟨(R Z1014 u28 28),Z3618,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1712,Z3940,Z1712,Z1712⟩,Z2389,Z2859⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3205 u122 122),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1288,Z3752,Z1288,Z1288⟩,⟨Z1958,(R u81 Z4002 81),Z1958,Z1958⟩,(R (R (R Z2644 u83 83) u113 113) u123 123)⟩,⟨⟨Z522,Z3322,Z522,Z522⟩,⟨Z1423,Z3826,Z1423,Z1423⟩,⟨Z2170,Z4043,Z2170,Z2170⟩,(R u36 Z2667 36)⟩,⟨⟨Z743,Z3512,Z743,Z743⟩,⟨Z1545,(R u81 Z3899 81),Z1545,Z1545⟩,⟨Z2333,Z4150,Z2333,Z2333⟩,Z2790⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z3641,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u36 Z1773 36),Z3945,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u127 Z2418 127),(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z460,(R u127 (R Z3258 u123 123) 127),Z460,Z460⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z3760,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R u101 Z1996 101),(R u81 Z4014 81),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2651⟩,⟨⟨Z538,Z3335,Z538,Z538⟩,⟨Z1434,Z3831,Z1434,Z1434⟩,⟨(R (R (R Z2194 u41 41) u44 44) u59 59),Z4056,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,Z2678⟩,⟨⟨Z897,Z3524,Z897,Z897⟩,⟨(R u32 Z1554 32),Z3922,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2354 u42 42),(R (R Z2803 u86 86) u117 117)⟩,⟨⟨(R u21 Z1130 21),Z3660,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R u36 Z1843 36) u44 44),Z3958,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),(R u58 (R u57 Z2947 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u58 (R u57 Z2955 57) 58),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1189,Z3668,Z1189,Z1189⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3977,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,(R (R (R Z2589 u82 82) u113 113) u122 122)⟩,⟨⟨(R u106 Z501 106),(R u127 Z3291 127),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z3784,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2019,Z4027,Z2019,Z2019⟩,Z2660⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z3427,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1501 32),Z3862,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u108 (R u106 Z2253 106) 108),Z4133,(R u108 (R u106 Z2253 106) 108),(R u108 (R u106 Z2253 106) 108)⟩,Z2688⟩,⟨⟨Z989,Z3614,Z989,Z989⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3933,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,Z2382,(R u127 Z2840 127)⟩⟩,⟨⟨⟨Z155,(R u127 (R u121 Z3132 121) 127),Z155,Z155⟩,⟨(R u32 Z1200 32),Z3722,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u101 Z1937 101),(R u81 Z3986 81),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z518,Z3301,Z518,Z518⟩,⟨(R (R Z1392 u83 83) u123 123),Z3816,(R (R Z1392 u83 83) u123 123),(R (R Z1392 u83 83) u123 123)⟩,⟨Z2031,Z4034,Z2031,Z2031⟩,(R u36 Z2664 36)⟩,⟨⟨Z703,Z3437,Z703,Z703⟩,⟨(R u32 Z1512 32),Z3868,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z4141,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z2764⟩,⟨⟨(R Z1015 u28 28),Z3619,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R Z1737 u33 33) u42 42),(R u81 Z3942 81),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,Z2395,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z184,(R Z3206 u122 122),Z184,Z184⟩,⟨Z1305,Z3755,Z1305,Z1305⟩,⟨(R u37 Z1960 37),(R u81 Z4004 81),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R (R Z2646 u83 83) u113 113) u123 123)⟩,⟨⟨Z525,Z3323,Z525,Z525⟩,⟨Z1424,Z3828,Z1424,Z1424⟩,⟨Z2188,Z4046,Z2188,Z2188⟩,Z2674⟩,⟨⟨Z774,Z3514,Z774,Z774⟩,⟨(R (R (R Z1547 u86 86) u93 93) u96 96),Z3910,(R (R (R Z1547 u86 86) u93 93) u96 96),(R (R (R Z1547 u86 86) u93 93) u96 96)⟩,⟨Z2343,Z4151,Z2343,Z2343⟩,Z2793⟩,⟨⟨(R u21 Z1044 21),Z3654,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3952,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,(R u127 Z2427 127),Z2909⟩⟩,⟨⟨⟨Z470,(R u127 (R Z3259 u123 123) 127),Z470,Z470⟩,⟨(R (R Z1340 u82 82) u122 122),Z3761,(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R u101 Z1998 101),Z4017,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u36 Z2653 36)⟩,⟨⟨Z544,Z3337,Z544,Z544⟩,⟨Z1435,Z3832,Z1435,Z1435⟩,⟨(R (R Z2195 u44 44) u59 59),Z4057,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z2680⟩,⟨⟨Z898,Z3572,Z898,Z898⟩,⟨(R u32 Z1558 32),Z3923,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u106 Z2361 106),Z2806⟩,⟨⟨(R u21 Z1142 21),Z3661,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R u36 Z1844 36) u44 44),(R u81 Z3962 81),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),(R u58 (R u57 Z2948 57) 58)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1864183 ok1864183)
