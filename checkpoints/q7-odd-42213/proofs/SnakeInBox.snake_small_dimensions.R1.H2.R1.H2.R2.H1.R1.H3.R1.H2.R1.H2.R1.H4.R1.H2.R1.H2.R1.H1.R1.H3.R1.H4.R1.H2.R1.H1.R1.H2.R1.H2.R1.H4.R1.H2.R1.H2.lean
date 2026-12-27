import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2691014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (lf 11611185285) (lf 1613961) (lf 110016824868412175078228012)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 16174948497) (lf 2056419)) (node (node (lf 7822230220957683957892) (lf 15302418532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 135251876954262) (lf 68725987057741) (lf 141304157438144)) (node (lf 8117414157133615939732) (lf 1581121) (lf 1053968771944571074) (lf 3342661))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 15503515783) (lf 1053962173398220994) (lf 7584211023)) (node (node (lf 7674638256168252850316) (lf 123155906297886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 12544308438262509879364) (lf 7852433461)) (node (node (lf 14429659287) (lf 15772319828) (lf 14429659287) (lf 14429659287)) (lf 16845889723) (lf 139103322218701) (lf 3178773)) (node (lf 8191210140627843104910) (lf 141300197728417) (lf 1892455) (lf 3375445))) (node (node (node (lf 4764917767) (lf 105562780467216) (lf 4764917767) (lf 4764917767)) (lf 127555161325704) (lf 5436465223) (lf 13577312605488510992432)) (node (node (lf 46730922074131) (lf 16107044899) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607917) (lf 14430134423) (lf 1007707)) (node (node (lf 10805780631) (lf 126459138850916) (lf 10805780631) (lf 10805780631)) (lf 106115557187741) (lf 53332690001951) (lf 3227943)) (node (lf 53330676293661) (lf 1613893) (lf 7584161893) (lf 3211615))) (node (node (node (lf 10268778631) (lf 13087473688) (lf 10268778631) (lf 10268778631)) (lf 4094042157) (lf 53331750412305) (lf 958547)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (lf 4094074901) (lf 6376104027) (lf 9445872513900345131228)) (node (lf 981886983952621714) (lf 9298010295745849426076) (lf 1008928926708973774) (lf 3506485)) (node (lf 123705863938201) (lf 14430101703) (lf 1007723) (lf 3457383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281669) (lf 745549) (lf 139104396091597)) (node (node (lf 96217938927759) (lf 126454307012636) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 6107603027) (lf 1859763)) (node (node (lf 47830836387863) (lf 1925187) (lf 47830836387863) (lf 47830836387863)) (lf 434201) (lf 68725718556701) (lf 3195139)) (node (lf 1302559) (lf 4362592305) (lf 107598678076773038304280644) (lf 3293511))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (lf 11879637157) (lf 6241755205) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 15771877406) (lf 1543675923) (lf 1543675923)) (lf 62125695688721) (lf 12544308438262509764628) (lf 16443547861)) (node (node (lf 10671546503) (lf 125358687682646) (lf 10671546503) (lf 10671546503)) (lf 68723570860085) (lf 139103053717661) (lf 3227927)) (node (lf 35736342749213) (lf 9445602264933595480224) (lf 13208364209916567371814) (lf 3490133))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (lf 483363) (lf 6375989319) (lf 141303419363561)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607889) (lf 15101255893) (lf 16846119099)) (node (node (lf 720660063086346376) (lf 138553766936676) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 6376087639) (lf 3162411)) (node (lf 53330676293649) (lf 11953940561512599404548) (lf 15638257893) (lf 3440993))) (node (node (node (lf 9731907717) (lf 125354526933016) (lf 9731907717) (lf 9731907717)) (lf 7315365933) (lf 12396716465226540220432) (lf 811091)) (node (node (lf 117108525703317) (lf 126456722931776) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 14832853147) (lf 9335178535360133824700)) (node (lf 51131384569883) (lf 4362592287) (lf 1585320401457348640) (lf 3277117)) (node (lf 123708011454617) (lf 14430036103) (lf 2056427) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 1026919682631049348) (lf 1679555) (lf 139104127590573)) (node (node (lf 927837190414786694) (lf 138548935098396) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702695) (lf 14430150867) (lf 1024117)) (node (node (lf 87421443301523) (lf 16107724912) (lf 87421443301523) (lf 87421443301523)) (lf 4228358203) (lf 123709890978005) (lf 3293443)) (node (lf 86441664369572614550798358) (lf 106115691421873) (lf 130307497681061) (lf 3244363))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (lf 15637815463) (lf 15906513101) (lf 131407143362735)) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 1761367) (lf 2023655)) (node (node (lf 7895918115861830975622) (lf 131955757547606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311917) (lf 9298167940976811344028) (lf 3522841)) (node (lf 53328528793625) (lf 565315) (lf 9076870068535266394278) (lf 3424599))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 14966989007) (lf 132507057660081)) (node (node (lf 46731190509573) (lf 125356405981236) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 15101255833) (lf 14020088513050675347516)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 106115557073053) (lf 52232641437727) (lf 3326251)) (node (lf 88521357598865) (lf 15369543813) (lf 16175145189) (lf 3309923))) (node (node (node (lf 10268844169) (lf 131951596797976) (lf 10268844169) (lf 10268844169)) (lf 11879686285) (lf 132506252353743) (lf 2056437)) (node (node (lf 99516339626117) (lf 138551351017536) (lf 99516339626117) (lf 99516339626117)) (lf 9002857884217955877012) (lf 68725987057755) (lf 210014909087806)) (node (lf 88521223397525) (lf 12953575611) (lf 15101304993) (lf 3309887)) (node (lf 319523) (lf 8486466157489704943750) (lf 62129722662957) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 11745419399) (lf 1794255) (lf 1957999)) (node (node (lf 44531361882121) (lf 10603749406) (lf 44531361882121) (lf 44531361882121)) (lf 12819226791) (lf 14430134419) (lf 8389566565)) (node (node (lf 10671562903) (lf 123159530176596) (lf 10671562903) (lf 10671562903)) (lf 12685107379) (lf 121510733455517) (lf 3449251)) (node (lf 122606218076303) (lf 141300197744817) (lf 8707908163813707907236) (lf 3178833))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 127555161342116) (lf 14832738445) (lf 62129856946281)) (node (node (lf 12013723795) (lf 15033172003) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 1540282755446358038) (lf 2056315)) (node (node (lf 2214797335) (lf 15033262176) (lf 2214797335) (lf 2214797335)) (lf 68723570745373) (lf 6510338139) (lf 3178789)) (node (lf 18143888220177) (lf 1614019) (lf 1908841) (lf 3391835))) (node (node (node (lf 13745036271623) (lf 10200834072) (lf 13745036271623) (lf 13745036271623)) (lf 1925307) (lf 14966972559) (lf 9445818464107209818288)) (node (node (lf 83418980840616371454885892) (lf 131953475846196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550824083) (lf 1745049) (lf 14020088509751603462204)) (node (node (lf 102815008776339) (lf 16913358972) (lf 102815008776339) (lf 102815008776339)) (lf 139100905971885) (lf 123710025195679) (lf 3277107)) (node (lf 123705863954577) (lf 56630687948871) (lf 1925227) (lf 3506533))) (node (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 14027432081) (lf 2056439)) (node (node (lf 6641530511650192507012) (lf 14362894422) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16577257623) (lf 68725718605853) (lf 141304224686273)) (node (lf 121506840682637) (lf 106115691307167) (lf 1859683) (lf 3178821)) (node (lf 55528894341157) (lf 1630345) (lf 68726792429613) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (lf 15369347237) (lf 1908945) (lf 139104396091621)) (node (node (lf 918828892453707908) (lf 117658213859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 8855446076609906966672) (lf 2056403)) (node (node (lf 7822230220957885309060) (lf 15435874371) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 135252682260630) (lf 68725987057693) (lf 141303352131776)) (node (lf 8117414157133615939724) (lf 4362592317) (lf 1876069) (lf 3162439))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (lf 11745419399) (lf 5436448837) (lf 7584210991)) (node (node (lf 7674638256168252850312) (lf 125354929586206) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 12544200348022960848916) (lf 16980549861)) (node (node (lf 10671546515) (lf 131955623329876) (lf 10671546515) (lf 10671546515)) (lf 9224227824150620029082) (lf 139103322218653) (lf 3227925)) (node (lf 8191210140627843072142) (lf 869299194305052832) (lf 61029942616135) (lf 3391829))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (lf 368675) (lf 6376005711) (lf 13577312605488242360368)) (node (node (lf 46731190509587) (lf 16912449571) (lf 46731190509587) (lf 46731190509587)) (lf 12953460881) (lf 14967038151) (lf 1007675)) (node (node (lf 10268893321) (lf 15301697636) (lf 10268893321) (lf 10268893321)) (lf 139101174472891) (lf 6510338127) (lf 3260711)) (node (lf 35736342700049) (lf 55531042086981) (lf 1621357445551800420) (lf 3318163))) (node (node (node (lf 1122439) (lf 116558433779736) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 62128917192781) (lf 1007715)) (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 93091568025196665124454420) (lf 104576584825608357357961242) (lf 9445872513900345131196)) (node (lf 1286173) (lf 1564735) (lf 1843297) (lf 3522869)) (node (lf 106113677893777) (lf 15503843527) (lf 1941739) (lf 3506535)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 745551) (lf 139104396091565)) (node (node (lf 113810124972175) (lf 10469859356) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 5704933395) (lf 1728691)) (node (node (lf 47830433718279) (lf 1597547) (lf 47830433718279) (lf 47830433718279)) (lf 532505) (lf 68725718491165) (lf 3227907)) (node (lf 34636831121435) (lf 4362592289) (lf 107598678076773038304280612) (lf 3342663))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (lf 11208532105) (lf 7315497029) (lf 132507192058063)) (node (node (lf 3422724115) (lf 131951999451166) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 14832803989) (lf 16443547829)) (node (node (lf 118208171532423) (lf 126458199326806) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860061) (lf 139103053652125) (lf 3277079)) (node (lf 53328528793629) (lf 1153027620231053472) (lf 13208337187768711561254) (lf 3539285))) (node (node (node (lf 10134610055) (lf 125353990062096) (lf 10134610055) (lf 10134610055)) (lf 876603) (lf 7449731143) (lf 141303419363505)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 1761493) (lf 2072701)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 52232909938719) (lf 3195179)) (node (lf 88521357631641) (lf 15369609413) (lf 16175145191) (lf 3473761))) (node (node (node (lf 10268778629) (lf 126454038577176) (lf 10268778629) (lf 10268778629)) (lf 90673421238059478307602444) (lf 15101206735) (lf 679987)) (node (node (lf 99516071190661) (lf 12885778496) (lf 99516071190661) (lf 99516071190661)) (lf 1098981675319574692) (lf 9224371956933029675162) (lf 9445872510601273245884)) (node (lf 51129505521685) (lf 4228341791) (lf 1585320401457250336) (lf 3309885)) (node (lf 8264866511433774596240) (lf 15503777927) (lf 1941613) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 10603487262) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819243183) (lf 14698586323) (lf 958565)) (node (node (lf 10268893331) (lf 16912449603) (lf 10268893331) (lf 10268893331)) (lf 4094124083) (lf 139103322218715) (lf 3326211)) (node (lf 86441664369572614550798350) (lf 106115691421857) (lf 130307497435301) (lf 3260747))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (lf 11879620745) (lf 15906480325) (lf 1080995317913600174)) (node (node (lf 12013707411) (lf 1597475) (lf 12013707411) (lf 12013707411)) (lf 11879702673) (lf 47834326425623) (lf 2023639)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 9298167940976408625308) (lf 3326235)) (node (lf 35736342749201) (lf 581699) (lf 9076843046387410583718) (lf 3473751))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 1761433) (lf 14020088513050675216444)) (node (node (lf 120407194837147) (lf 16107044971) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 6376054815) (lf 3522861)) (node (lf 106113677910169) (lf 125908377247941) (lf 16175145189) (lf 3391845))) (node (node (node (lf 1187977) (lf 138548666662936) (lf 1187977) (lf 1187977)) (lf 15906250925) (lf 123709085573265) (lf 2007267)) (node (node (lf 117108525670533) (lf 14227767363) (lf 117108525670533) (lf 117108525670533)) (lf 1098981675319459988) (lf 53332555816989) (lf 210014908956734)) (node (lf 103914654638235) (lf 106115691405471) (lf 141302345474257) (lf 3350935)) (node (lf 417827) (lf 14027382981) (lf 68727060930637) (lf 3342703)))) (node (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (lf 15503581351) (lf 1925327) (lf 7584211047)) (node (node (lf 114910844559501) (lf 13087522846) (lf 114910844559501) (lf 114910844559501)) (lf 11745419407) (lf 14698569875) (lf 8389566549)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 12685107355) (lf 139103053766813) (lf 3514795)) (node (lf 7010483411371519295630) (lf 141300197744801) (lf 9003056068993060733092) (lf 3211601))) (node (node (node (lf 2617319431) (lf 86871082516496) (lf 2617319431) (lf 2617319431)) (lf 1044931881714614408) (lf 15906480269) (lf 62129856946257)) (node (node (lf 14161207443) (lf 15301640227) (lf 14161207443) (lf 14161207443)) (lf 12953460909) (lf 1540278906820018198) (lf 1024123)) (node (node (lf 2214797333) (lf 15772418144) (lf 2214797333) (lf 2214797333)) (lf 95507501207548606221221916) (lf 53332690034719) (lf 3227941)) (node (lf 53328528777241) (lf 1630403) (lf 62129454243941) (lf 3440987))) (node (node (node (lf 13745036271621) (lf 98966247473176) (lf 13745036271621) (lf 13745036271621)) (lf 128655344124076) (lf 16040714383) (lf 9445818464106941382832)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 1843353) (lf 141304224653533)) (node (node (lf 120409073901723) (lf 138554572243056) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971869) (lf 123710025097375) (lf 3309875)) (node (lf 123708011454623) (lf 56630687883271) (lf 893035) (lf 3359079))) (node (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 132506252353741) (lf 2023651)) (node (node (lf 7822122132367603810436) (lf 15033172035) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465551376534) (lf 53332555767885) (lf 141304224555201)) (node (lf 121506572181645) (lf 12819325087) (lf 6913040483) (lf 3227973)) (node (lf 55528357404677) (lf 1712325) (lf 110016824881924623630630988) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (lf 12148056197) (lf 1712265) (lf 132507057823949)) (node (node (lf 17043571204103) (lf 123155772080156) (lf 17043571204103) (lf 17043571204103)) (lf 3288719399) (lf 1728595) (lf 2056371)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 1107989973884518550) (lf 68725718556749) (lf 3162371)) (node (lf 8117414155484147122316) (lf 35738356260913) (lf 59930162520133) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (lf 15503581351) (lf 6241787981) (lf 7449927759)) (node (node (lf 7674638256168252833928) (lf 126454441230366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 12544308438262509879316) (lf 16980549845)) (node (node (lf 118208171532435) (lf 138552693194836) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 139103053717709) (lf 3326229)) (node (lf 8191210140077751713934) (lf 1153027620231151792) (lf 61029808365639) (lf 3424597))) (node (node (node (lf 10134560903) (lf 116557896908816) (lf 10134560903) (lf 10134560903)) (lf 876589) (lf 7449747535) (lf 13577312604388730732592)) (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (lf 16174817457) (lf 14967038103) (lf 16980599003)) (node (node (lf 88520954912905) (lf 15772450916) (lf 88520954912905) (lf 88520954912905)) (lf 103916399665309) (lf 53332689936415) (lf 3309863)) (node (lf 53328528744465) (lf 55531042021381) (lf 132506789404901) (lf 3375457))) (node (node (node (lf 84122371432581) (lf 117657945423896) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 62128917192721) (lf 1007699)) (node (node (lf 86321931657349) (lf 123158187999296) (lf 86321931657349) (lf 86321931657349)) (lf 103915996881045) (lf 14967087323) (lf 9445872513900345000124)) (node (lf 33537319477275) (lf 4362592315) (lf 53332689952801) (lf 3211577)) (node (lf 123708011454621) (lf 13893165191) (lf 1958123) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 12175328519692063703106) (lf 132507057627309)) (node (node (lf 113811198713999) (lf 15771861020) (lf 113811198713999) (lf 113811198713999)) (lf 7449468967) (lf 6107619411) (lf 9224480056518695862450)) (node (node (lf 47830836371475) (lf 1925315) (lf 47830836371475) (lf 47830836371475)) (lf 171528109326360) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 34636831121431) (lf 4362575921) (lf 107598678058756990325784612) (lf 3162443))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (lf 15637733541) (lf 7315628109) (lf 132507192058031)) (node (node (lf 3422740499) (lf 138549069316126) (lf 3422740499) (lf 3422740499)) (lf 62126769446929) (lf 14295802005) (lf 16443416757)) (node (node (lf 14429708439) (lf 14362173526) (lf 14429708439) (lf 14429708439)) (lf 68723839311925) (lf 9298167940976811344076) (lf 3326231)) (node (lf 18144022437905) (lf 1153027620096835744) (lf 13208364209916567142438) (lf 3359063))) (node (node (node (lf 11208351879) (lf 126453501706256) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 5302181903) (lf 141303419347153)) (node (node (lf 46730922074117) (lf 117659824472116) (lf 46730922074117) (lf 46730922074117)) (lf 11289668610479358230546) (lf 14430150809) (lf 68727732019293)) (node (node (lf 10404369013426366930962) (lf 15772467302) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557138589) (lf 6376087583) (lf 3244331)) (node (lf 106113677910173) (lf 13758931077) (lf 16175145191) (lf 3490145))) (node (node (node (lf 1122437) (lf 10201423896) (lf 1122437) (lf 1122437)) (lf 11879686309) (lf 16174948559) (lf 13651140117477859147826)) (node (node (lf 117108257235077) (lf 15772155968) (lf 117108257235077) (lf 117108257235077)) (lf 1098981675319574676) (lf 1810525) (lf 8255299647)) (node (lf 51131384602653) (lf 4228243487) (lf 1585320401323032608) (lf 3211583)) (node (lf 8265006124671624741008) (lf 127008023109831) (lf 68727060930661) (lf 3244399)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 1324083581831888902) (lf 1925325) (lf 9298240007368015970476)) (node (node (lf 1187857) (lf 98966650126366) (lf 1187857) (lf 1187857)) (lf 11879702671) (lf 14295916691) (lf 958549)) (node (node (lf 118207768879251) (lf 16913031292) (lf 118207768879251) (lf 118207768879251)) (lf 4228341811) (lf 123709890977949) (lf 3350935)) (node (lf 86441664369572614550765582) (lf 141300197744829) (lf 9003074085041039229124) (lf 3293515))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (lf 15637815461) (lf 13758931085) (lf 1076488969238724782)) (node (node (lf 14161191059) (lf 14227767331) (lf 14161191059) (lf 14161191059)) (lf 16174686383) (lf 52232641372183) (lf 958569)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810925) (lf 1826911) (lf 3522845)) (node (lf 53328528793617) (lf 680003) (lf 9076870068535266164902) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 85772107743256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 46732801122309) (lf 12080472116) (lf 46732801122309) (lf 46732801122309)) (lf 1532083) (lf 1843413) (lf 14020088513050138345532)) (node (node (lf 102814874558611) (lf 16108052592) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472861) (lf 6375989279) (lf 3178801)) (node (lf 123705863954585) (lf 125908377182341) (lf 1908965) (lf 3424613))) (node (node (node (lf 1253513) (lf 86871887822876) (lf 1253513) (lf 1253513)) (lf 12684992677) (lf 15101206733) (lf 2007251)) (node (node (lf 117110136348821) (lf 14228676692) (lf 117110136348821) (lf 117110136348821)) (lf 12013854871) (lf 68725718605909) (lf 210014103650366)) (node (lf 121506840682651) (lf 12953575599) (lf 123709890896033) (lf 3522881)) (node (lf 811043) (lf 1712327) (lf 68727060930605) (lf 3375473)))) (node (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (lf 1368199) (lf 1794243) (lf 62129856897103)) (node (node (lf 6493974569610265067656) (lf 116558836432926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 1744981) (lf 8389566517)) (node (node (lf 10268893319) (lf 126458065109076) (lf 10268893319) (lf 10268893319)) (lf 16845873339) (lf 139103322218709) (lf 3547567)) (node (lf 8191075032088930599054) (lf 106115557105825) (lf 9003074083391570215076) (lf 3293521))) (node (node (node (lf 4764852231) (lf 9663963152) (lf 4764852231) (lf 4764852231)) (lf 127554490237064) (lf 8707854109071898083468) (lf 62129856913489)) (node (node (lf 7748434236364146507923) (lf 15435874339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686381) (lf 1540282755446259734) (lf 8389615707)) (node (node (lf 10330320810210796666888) (lf 131956428636256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 95509714830349899919622172) (lf 53332690001999) (lf 3260709)) (node (lf 35736342732817) (lf 1728707) (lf 7047274597) (lf 3178845))) (node (node (node (lf 84122371432583) (lf 105563317338136) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 99516071190675) (lf 12885450816) (lf 99516071190675) (lf 99516071190675)) (lf 4094074931) (lf 123159665344664) (lf 141304224653501)) (node (lf 981886983952629915) (lf 139100905906333) (lf 122610245099679) (lf 3375413)) (node (lf 88521223381137) (lf 12027664488512300269574) (lf 909419) (lf 3408231))) (node (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (lf 15906349229) (lf 123709085556881) (lf 2023635)) (node (node (lf 7822230220957885309074) (lf 15033983072) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 135252682358950) (lf 68725987057749) (lf 141303419248833)) (node (lf 6936696433977169445004) (lf 12819226783) (lf 106993846205060452603936802) (lf 3260741)) (node (lf 10773132750418740527108) (lf 14027366537) (lf 110016382146554406048989228) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 15369412773) (lf 1044949476048404616) (lf 132507057823917)) (node (node (lf 87420906365063) (lf 125354795368476) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 5839167571) (lf 1859795)) (node (node (lf 47830433718291) (lf 876611) (lf 47830433718291) (lf 47830433718291)) (lf 532533) (lf 51132995575837) (lf 3187075)) (node (lf 8117414157133615890572) (lf 35738356260897) (lf 59930430971973) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (lf 15503515783) (lf 7315529805) (lf 7449927727)) (node (node (lf 1204243) (lf 10604077086) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 12544308434414017740820) (lf 16980549813)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (lf 68723839311931) (lf 121510330736797) (lf 3211543)) (node (lf 1318945) (lf 1153027620231151776) (lf 13208364209916567371846) (lf 3473749))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (lf 876591) (lf 5436465167) (lf 132507192107185)) (node (node (lf 15944596496389) (lf 12080144436) (lf 15944596496389) (lf 15944596496389)) (lf 16174686353) (lf 9076798001593970114710) (lf 16980598971)) (node (node (lf 10268876937) (lf 131956697071716) (lf 10268876937) (lf 10268876937)) (lf 139100906021045) (lf 6510338079) (lf 3326247)) (node (lf 53330676293657) (lf 11953868503918561476612) (lf 15638257893) (lf 3408225))) (node (node (node (lf 9731907717) (lf 123155503644696) (lf 9731907717) (lf 9731907717)) (lf 7315234853) (lf 12396644407632502292496) (lf 1007667)) (node (node (lf 99516339658901) (lf 125357211287616) (lf 99516339658901) (lf 99516339658901)) (lf 134702322458773) (lf 14832853203) (lf 9445872513899808129212)) (node (lf 51129237069845) (lf 4362592303) (lf 1585320401457348688) (lf 3178813)) (node (lf 106113677861009) (lf 15503909063) (lf 1925347) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 1695949) (lf 139104127590605)) (node (node (lf 927828394321764486) (lf 131951865233436) (lf 927828394321764486) (lf 927828394321764486)) (lf 7449600047) (lf 5839151123) (lf 2007157)) (node (node (lf 10256524826167014998022) (lf 16107044931) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1531963) (lf 105181121531399715726917660) (lf 3260675)) (node (lf 86441664234464075638292494) (lf 11806208975238779502624) (lf 107598678076773038304034852) (lf 3195211))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 11879637129) (lf 14832771277) (lf 132507191861423)) (node (node (lf 10134659219) (lf 12080021539) (lf 10134659219) (lf 10134659219)) (lf 11215908654132681342992) (lf 9003002017000365523092) (lf 16577781975)) (node (node (lf 14429642887) (lf 15772336214) (lf 14429642887) (lf 14429642887)) (lf 35738221912093) (lf 8265136760400524181660) (lf 3375385)) (node (lf 35736342749209) (lf 1597507) (lf 9076870068535266394310) (lf 3408215))) (node (node (node (lf 11208417415) (lf 15771762704) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 7449862223) (lf 141303419347121)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (lf 1482931) (lf 1843415) (lf 14020088513050675347548)) (node (node (lf 87421711769747) (lf 131956831289446) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472885) (lf 6376054863) (lf 3309867)) (node (lf 123705863954589) (lf 15369674949) (lf 1908967) (lf 3514795))) (node (node (node (lf 10268844169) (lf 15771828248) (lf 10268844169) (lf 10268844169)) (lf 12685025453) (lf 14027448465) (lf 2023669)) (node (node (lf 117110136316053) (lf 131954281152576) (lf 117110136316053) (lf 117110136316053)) (lf 1098977826827436180) (lf 53332555817045) (lf 210014909087838)) (node (lf 85835946946058649289785356) (lf 11732417495893935505438) (lf 15101305041) (lf 3244351)) (node (lf 303139) (lf 127008023044231) (lf 62129722662989) (lf 3285391)))) (node (node (node (node (lf 106662426886276) (lf 3187075) (lf 106662426886276) (lf 106662426886276)) (lf 1433767) (lf 1695939) (lf 9298226494919463764140)) (node (node (lf 44533509398543) (lf 105563719991326) (lf 44533509398543) (lf 44533509398543)) (lf 16040468655) (lf 14698602707) (lf 958517)) (node (node (lf 87421443301511) (lf 117661971955796) (lf 87421443301511) (lf 87421443301511)) (lf 12819341499) (lf 139103053766869) (lf 3416479)) (node (lf 88521357582479) (lf 106115691323553) (lf 9003074085041039229092) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 83572547584016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96768164659336) (lf 15906611405) (lf 1974385)) (node (node (lf 10403111059) (lf 14362001443) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 1540282755446358086) (lf 25233883240)) (node (node (lf 1677910037) (lf 126458870415456) (lf 1677910037) (lf 1677910037)) (lf 68723570810909) (lf 53332690034775) (lf 3522847)) (node (lf 53330676293663) (lf 811075) (lf 9076870067985174806694) (lf 3539287))) (node (node (node (lf 1122313) (lf 86871619387416) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 13893165199) (lf 8892402629997261095088)) (node (node (lf 83417800140907063963435012) (lf 15772057652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466515) (lf 15101239449) (lf 114852565098911132447113276)) (node (node (lf 120409073885339) (lf 16912449643) (lf 120409073885339) (lf 120409073885339)) (lf 103915996946589) (lf 105784551419033653416149022) (lf 3195187)) (node (lf 106113677910161) (lf 1630279) (lf 1974505) (lf 3457381))) (node (node (node (lf 86321394720901) (lf 10469269532) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 16174948557) (lf 2007219)) (node (node (lf 117110136283269) (lf 14362001475) (lf 117110136283269) (lf 117110136283269)) (lf 12819161239) (lf 51133398294557) (lf 141304224686305)) (node (lf 121506572230797) (lf 12953575583) (lf 9445746397716005126304) (lf 3547567)) (node (lf 1351717) (lf 14027382921) (lf 68726792429645) (lf 3408241)))) (node (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 1892519) (lf 1925339) (lf 62129856897071)) (node (node (lf 7674566190327676371080) (lf 117658348077086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226767) (lf 51132995510293) (lf 7852564565)) (node (node (lf 118207768879239) (lf 14227955796) (lf 118207768879239) (lf 118207768879239)) (lf 12819325083) (lf 123709890928797) (lf 3383707)) (node (lf 8191210140627843104918) (lf 141300197728433) (lf 9003074085041038983332) (lf 3342673))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (lf 127555161342088) (lf 1695823) (lf 13577312605488510992464)) (node (node (lf 1220629) (lf 1925155) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 14967038163) (lf 8389615675)) (node (node (lf 10268893333) (lf 138553498501216) (lf 10268893333) (lf 10268893333)) (lf 106115557187765) (lf 6510338135) (lf 3326245)) (node (lf 53328528777233) (lf 1859779) (lf 7584161895) (lf 3277149))) (node (node (node (lf 9731907719) (lf 10201096216) (lf 9731907719) (lf 9731907719)) (lf 3288703013) (lf 62128917192783) (lf 1007733)) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834773) (lf 1794139) (lf 139104127525053)) (node (lf 981886983818403986) (lf 9298023808194401632412) (lf 122609976598687) (lf 3424565)) (node (lf 106113677893785) (lf 12027736546106338197510) (lf 876643) (lf 3424615))) (node (node (node (lf 774704907479523460) (lf 13087506460) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906218125) (lf 16175079633) (lf 2023603)) (node (node (lf 7822230218758660702340) (lf 15301640259) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 135252682358934) (lf 53332555767837) (lf 141304157569248)) (node (lf 8117288054694580748428) (lf 864796144299262110) (lf 15504023779) (lf 3293509)) (node (lf 12148121765) (lf 1908933) (lf 110016824881924623630434348) (lf 3506545))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25761ec853d096d 0xbee17d867f0605 0xba6174867705e5 0x82e078820b06ae) (w 0xba2181c2cf05fd 0x1bca4afc0f1040a 0x121c25c49618d76 0x9d413b817c92c7)) (q (w 0x1b3c33284a092cb 0x25a633286f292cf 0x1f4a4b5c5cf080d 0x19c4373496d903e) (w 0x150425e46e78dd6 0x25be1a682ec8dd7 0x20724b8c82b0f59 0x25d63e38973903e))) (q (q (w 0x167a4bbc5690d9e 0x16c22ccc5990ce6 0x1bc22cfc67f0d12 0x25c439749798c36) (w 0x25f6415882892f7 0x1b4c379897f9036 0x5a4c0c6bb0aa6 0xbb24c1c111022e)) (q (w 0x25cc3fb49858cde 0x262631f86cf130f 0x1d0a375c1090dd5 0x180c46847438fde) (w 0x22b24c5c8d911b6 0x263649f88f103b6 0xde61b9837904b5 0x232a4c7c57b0b4d)))) (q (q (q (w 0x20ac404499189b2 0x20ac3d049939052 0x1e3a4cbc7ad132b 0x74c45049999032) (w 0x20ac3e2499b83d2 0x15ac4cfc829133b 0x1c7c400866c9343 0x136c26c89189003)) (q (w 0x26962df86429347 0x269e26d84d3124d 0x1ece3f087fd0f65 0x1f1c4d4c81f0f45) (w 0x26b62ea88e69357 0x1eb24d7c4d911c1 0x26c625b899d933a 0xf9c357821f0b65))) (q (q (w 0x1f363e787cc9367 0x1bba4dac6b305fd 0x203c3d249b78d76 0x26ee33286ee9373) (w 0x1e8c38b87c70ad9 0x26fe26d88e4937b 0x1bc24e0c4db1141 0x251412d49c38d76)) (q (w 0xc8a4e2c1ff040e 0x16f449a49c78d8e 0x272e415881a9393 0x66a393c727021d) (w 0x3bc44049cd8396 0xaec12d49cf90f2 0x274e16283ac93a3 0x1ba24eac1cb0339))))) (q (q (q (q (w 0x136c44249d78876 0x276e41587f493b3 0x15aa4eec6030dcd 0x1f0c3ca49df8f8a) (w 0x2786126840d0e9e 0xbb24f1c21d0601 0xe924f2c0e305a6 0x7fc17449e7858a)) (q (w 0x27ae1a786e493d3 0x128e25186610951 0x1d4612687150ea1 0xddc4f6c21d05f5) (w 0x27c606d814893df 0x1524f9c2d705fd 0x1b1c12d4055843a 0x27de29f856a93eb))) (q (q (w 0x232a394c8070e51 0x3a64e780e701d2 0x1cb24e7c2cf05d9 0x9b412d472d8e2a) (w 0x14ac30486e693f3 0x1f5c3fe87a693f7 0x27f62c684a70f4f 0x27fe43885c110d1)) (q (w 0x16d2500c2d7002d 0x281610f8a038d62 0xbea503c35b05d9 0x26f42544a09842e) (w 0x282e3e787a88953 0x2312506c4fd10e5 0x238a507c8cf03d2 0x2392508c92703d2)))) (q (q (q (w 0x2282509c1e103be 0x20320f0c1e10396 0x26a44054a15901e 0x286641587da942f) (w 0x1bca50dc6c10de5 0x1b142754a1d8cce 0x1d3e3a7824c943f 0x276e37889db1051)) (q (w 0x28862e78221047d 0xc02511c4550c69 0x87c35883eb1402 0x289650b86b69403) (w 0x902513c2bd0481 0xeaa514c2bb03fe 0xaf432e4a2b858a 0x25a425c4a2d8c16))) (q (q (w 0x1f1438f87ad1052 0x226c00b4a2f8ad6 0x46c08f81151137 0x23e44c1889e822b) (w 0x1acc1804115822a 0x90413c86549307 0x1a9c5034a318bae 0x14fc5174a07859e)) (q (w 0x28ce162823e945f 0xd541d64a358bae 0x203c4104a3783be 0x28ee28186d29473) (w 0x1c6435d88210da5 0x28fe35d86d2947b 0x166a520c6bb0da1 0x1b243464a43879e)))))) (q (q (q (q (q (w 0x291e29f84b6948b 0x18a420689990fd5 0x292640787b08fd7 0x293625b8a4b905e) (w 0x1d34527c8070e15 0x9e430a4a518012 0x902529c5950b36 0x295630a827304f2)) (q (w 0x295e1a3835904b5 0x10340048a4f0f21 0x1c5c40e86d2949f 0x25d64ba86d294b3) (w 0x201c3c84a5b8ada 0x297e331858a94bb 0x298638f87ad148d 0x13aa531c0670481))) (q (q (w 0x16520a9c1530a36 0x1b1c34644eb8c1e 0xd7412d4a6585b2 0x267c3794a678692) (w 0x1c4e38a871294d3 0x162238ac2d30179 0x1e8c3e984a10cd2 0x9d412d47d38e2e)) (q (w 0xc0c17782ed06f6 0xf042ca4a6b859e 0x1f3c3da4a6d8942 0x29c606f8a0694df) (w 0x281a539c2d504b5 0xe1c4b04a7581e2 0x206c41785690da6 0x1ec438f87190f8a)))) (q (q (q (w 0x1aec24384b70f5a 0x1b3a1c3c4fd0d36 0xb3c346471f8d76 0x13fc06984a494ef) (w 0xdc41d34a798d42 0x26c64d8856894f7 0x129253ec9ab0ad1 0x25d42b44a7f890e)) (q (w 0x1cc638e873092eb 0xeb41d5835106f1 0x11942b54a81839a 0x2a1606588789507) (w 0x12924dcc9b91041 0x20843d486d30cca 0x1d7c3b087190e36 0x1c3438580088e33))) (q (q (w 0x1c3634d87188e17 0x121c2528997148d 0xa6414883a48e33 0x196c21886168e37) (w 0x151c44f475f8caa 0x1d443f947618a7e 0x2a1e2f586568f53 0xbfa544c42b0d9d)) (q (w 0xbaa539c22514e6 0xc843464a8b859e 0x2a3e16788d6951b 0x1bc2548c21b04b5) (w 0x1c743b14a9386c6 0x1d8e528824c8e3b 0x932528c20d1515 0x26e4252474d8e9a))))) (q (q (q (q (w 0xddc1814a958d9e 0x1e463c8840c952f 0x273a54cc33f04b5 0x7dc1744a9b869a) (w 0xd5c1a2825a953b 0xd5e476887b068b 0x207425086650da5 0x1fea54fc7170f46)) (q (w 0x1f2e3e587fb8ffa 0xbb2532c49914c9 0x9d41764aa18062 0x2a9601282409547) (w 0x165a542c0cf1509 0x6ec43d4aa78c22 0x1c140044aa9838e 0xddc45647058e0e))) (q (q (w 0x2aae1bb83a28e0f 0x291a556c4ff0949 0x13fc2b44aaf890e 0x2ace0dd85689563) (w 0x12f21c3c53f070d 0xd8c1814ab5820a 0x2ae611483a2956f 0x2aee38b881d147d)) (q (w 0x15a24d8c53f1361 0xf542cd4abd8f8a 0x1c5c40e86ce957f 0xbfa38bc6990bda) (w 0x1e40504ac18cee 0x12f44ce856a9587 0x2b1e1bb81a2958b 0x2b2624a82d70d19)))) (q (q (q (w 0x384565c14f0179 0x1b5635d86d4959b 0x34c35084ff0e31 0x2b460828148959f) (w 0x29e2569c06f0145 0x26f624384ff137a 0x1e9e2c587a70949 0x1a7419b81ab12e9)) (q (w 0x2b5e2f686ce95ab 0x19b431481f50f51 0xca416f8445051e 0x25842ed82690c76) (w 0x1b3c36985670dde 0x206c3e2882f100a 0x1ed4415880f0f9e 0x2abc38c87ad0f62))) (q (q (w 0x13f435d869d090e 0xcd436842df8a7e 0x26643e047a98bea 0xa6c04e47ad881a) (w 0x24614d80908f63 0xbb43dac34b1531 0x1f3e13a835e8f83 0x1a32402c2c715a5)) (q (w 0xda4379482b8932 0x26e436949998aa6 0x276e4ed86409533 0xeac1d382b70f69) (w 0x2b6605780fa95a7 0x1b8c342826d05d5 0x25ec09e4adb84e6 0x2b7654c84a492f7))))))) (q (q (q (q (q (q (w 0x1a6c56fc6bb0a12 0x2a2c018898495c3 0x28a571c66f059e 0x186c3774ae58112) (w 0x2ba628484a495cf 0x2bae127825106fd 0xbf2576c37504b5 0x28e43ea4aef8cee)) (q (w 0x2a865508a8a95e3 0x1b3a579c1050279 0x28f43d24af58cc6 0x258c4cb84a48f4b) (w 0xd3c4ac87b4932f 0x2bde084889c947b 0x2be61a0835104b5 0x1f6a57dc7310279))) (q (q (w 0x17b42d486d11396 0xc023edc6990af6 0x18ca4e5c05100a6 0x9dc0c34afd88aa) (w 0x189431389e095ff 0x2c0e2848a3e9603 0x1fe2582c57f0b61 0x16a43ef8641101e)) (q (w 0x15ec30d85ed0fbf 0x2c2630d85a6960f 0xeac1d6837515f1 0x96c57c8a7a9617) (w 0x2c3658582c10572 0x169a587c61b0c81 0x186c4384b118cc6 0x1b5e4dc86d69627)))) (q (q (q (w 0x20a23eac80f0fa9 0x1ff43f0480f932a 0x20a62f686d08fc3 0x265630c83d70b6d) (w 0x2c5649985531159 0x1f3a3ebc7fd0fad 0x1f3e17782ed062e 0xde43fec2910755)) (q (w 0xde258bc34b0f6a 0x2c661d383ad057e 0xadc58dc0890549 0xd2c3da8b1706f2) (w 0x1a141764b179632 0x129c27680bf0dca 0xb0412d4b1d8942 0xe9c1d6837106ea))) (q (q (w 0x2c8611282fc963f 0x1adc3698a391019 0x28e634886bb101b 0x28e2591c9711011) (w 0x264c35b4b258a12 0x1adc59184b8964f 0x96a594c4871647 0x202435b4b2b86e2)) (q (w 0x2cbe5938960965b 0x207c598c80b0d6d 0x133c432481d903a 0x2cd61e0858c9667) (w 0x2cde012802705d1 0x2ce635880af0605 0x285e35b8a170949 0x256259dc6030dc5))))) (q (q (q (q (w 0x186c48e4b3d8dc6 0x121c4954b3f9246 0x186c2d44b41923a 0x27e614989f89687) (w 0x27e25a2c0490b65 0xeb417682f305a2 0x207c3d18ae885e7 0x1adc2a9880b10ea)) (q (w 0x1e8e34a8487165e 0x163a5a3c6951651 0x154c594458f953a 0x19cc34482ea9693) (w 0xbba5a6c5971697 0x196a5a7c6730d12 0x20a5a8c5d108fe 0x1c4c0044b538876))) (q (q (w 0x2d5615c87b48e27 0x4844548b49125d 0xc025abc1050232 0x2ca44994b59844e) (w 0x41408c8121162a 0xeac1ba87b49653 0x154c44e4b5b875a 0x2d7e04481a296bb)) (q (w 0xdfa5b0c0870145 0xda44c04b63862e 0x2d9e28486d296cb 0x2da6355820f05dd) (w 0xc025b5c29d05f9 0x2db616783030532 0x2dbe33c86c704b6 0x2c825b8c57b0b51)))) (q (q (q (w 0x1ac41814b738d62 0xc0c5b68b6296eb 0x121c5128ae896c7 0x2a8c1774b778d2a) (w 0x84c1b182fa9547 0x2a725bdc6f516f3 0x1a6c5b24a9d864a 0x1dd25b2c3330a12)) (q (w 0xda41c747758eee 0xbec14d81a296fb 0xa4417d429b86fa 0x2e062b189be96ff) (w 0x1ba25c1c57b0b55 0x12e25c2c5eb0d72 0x154c4cc8b879496 0x29ac5b14b898d76))) (q (q (w 0x29ae16782ed16da 0x2d8e023804d0139 0x2e2e065848715c1 0x2e360ed83790755) (w 0x2ba25c7c04f05f9 0x96a5c8c691090e 0x2cba5c9c3530686 0x34c5744b2f8d22)) (q (w 0x9541b04b958d42 0x2dfc1d54255849e 0x121c4cb436186ea 0x2dfe1bb82fa932f) (w 0x266239bc7770e6d 0x29743bd4b978d76 0x17cc3bdc3c9081a 0x2d5458f4a5d8bda)))))) (q (q (q (q (q (w 0xb041d64b5596b6 0x1a042ce4b5b8696 0x1a142f186e29733 0xd3c1d382ed05e6) (w 0x223c574895a85e7 0x2e762a989609737 0x18d2048c04d0121 0xeec1f846358bca)) (q (w 0x16061df858087e3 0x184a319c5e50c65 0x178c30a46138bc6 0x185e2f186168c2b) (w 0x2bf2511c5e51445 0x39c4b74afd8bca 0x17ee2ed85fa92df 0x17fa300c5db0c01))) (q (q (w 0x176c2fe45ff8bb6 0x261633f89848bfb 0xb3210ac1f10429 0xec41e442cd83e6) (w 0xf761d983dc8793 0x7f21efc3b307bd 0xec41e341fd83de 0x18a62ee8628878f)) (q (w 0x27ba2bec5df0af9 0x18c51049ef8252 0x290e3548a429443 0x2afa553c6a3154d) (w 0x19bc5774abf8d52 0x2ba634d8ae895df 0x28c256dc35915b5 0x1ac45394a31857a)))) (q (q (q (w 0x29562f18a5494e7 0x2c1a58cc1d71631 0x1a545a44b078b76 0x28061dd8a009693) (w 0x2a5256ac50315a9 0x1a545ab4a958d36 0x29762ed8a5c96af 0x2c5a580c5dd1601)) (q (w 0x16ec3ed4b1783ae 0x2ca634a8b288fb7 0x2258ec6a71639 0x1c2400447118e22) (w 0x2638780088e13 0x932387c7490499 0x1d4c135424d8e96 0x1d263ac82cc84d7))) (q (q (w 0xb323a5c7570599 0x1e3420642cd8eb6 0x1d5e3c7840c8ea7 0x10323acc7930819) (w 0x1e5c206475b8f2a 0x1e363dc84e2881b 0x15f2271c7bb09c5 0x200c336457d8fa2)) (q (w 0x1e3640f878c8cdb 0x1cd2336c81f0cd9 0x1ddc13547358eee 0x1dde40b878284d7) (w 0x1d4a387c8170e1d 0x20643844753902e 0x93640c824c8e13 0x1d5a3a5c8190e95))))) (q (q (q (q (w 0x201c39147579032 0x1cee403873a8e47 0x1e1a3a0c8070e81 0x1fbc39e4783900e) (w 0x1df63f7877c8e7b 0x1d62004c7ef0011 0x1f0c3bf47598fde 0x1e1e3e187888eff)) (q (w 0x1c423c4c7c30f39 0x1f0c3ad47118f86 0x1cfe3b9873e8eb7 0x1d1a399c7730e65) (w 0x1dcc39247478ee6 0x1dce48680168e4b 0x5a20bc417002d 0xee400b43bd877a))) (q (q (w 0x1e3e45980168773 0x5a3c9c90b002d 0xeec00b43af875e 0xefe1df80168777) (w 0x5a208c411002d 0x240400b441d883a 0x1e5e47a80168f2b 0x5a3cec8df002d)) (q (w 0x244400b47b9922a 0x1f0e47c80168f77 0x5a3e8c905002d 0x23f400b47ef90c2) (w 0x201e46480169007 0x5a40bc843002d 0x54210401790fe 0x3e0078420802b)))) (q (q (q (w 0x15f2009c0130841 0x1a9c56d442183ea 0x206653982fa8afb 0x1e7240fc3b114b9) (w 0x162a421c11d0226 0x44c1dc486192da 0x1a64414487f823a 0x22ce35885b29053)) (q (w 0x2dec5b848c9843e 0x9b410848df8c36 0x8842e78a21047a 0x81c16982ee91eb) (w 0x1a54349891a91f3 0x236430d88d291fb 0x241610282ee9203 0x2342485c6a7059e))) (q (q (w 0x256a486c8d90b82 0x248a488c9490b82 0x253a48ac91b0b82 0x21e252ec5bd0b82) (w 0x2522539c32d0666 0x234256dc6910d26 0x201a5bdc6930d2e 0x16c25cfc11d0226)) (q (w 0xafc5954ba1843e 0x2e8e1d683a7056e 0xc025d2c3750755 0x2d8e359812f16c6) (w 0x25b44b98af50b15 0x12245274af58d32 0x9e4309448b8916 0x1b8c37282eb086e)))))))) (q (q (q (q (q (q (q (w 0x27d221bc6790cfe 0x9ce37386e504e6 0xafe15f82b704b5 0x286a4fac3630745) (w 0x118c2064a4f8a72 0x37c3cb4ba788be 0x2eae2f7863e9753 0x54a5d6c53b0ad1)) (q (w 0x54e362855d092e 0xb4c24c81250179 0x18025d7c0df029e 0x15a2300c75b0fd2) (w 0xddc17f4bb1933e 0x2ece35982cf025a 0x13bc5dac5390ad1 0x2eb62778bac976f))) (q (q (w 0x26a44be89690949 0x2ee62b487c70f8a 0x20025ddc6190c85 0x1b1c3724bbd8b0a) (w 0x2ed62798bb4977f 0xeba21ac4350105 0x1e725e0c0e301ee 0x2f0e0078013002a)) (q (w 0x2e1631f8b850ddd 0x2f1603b80690149 0x129202fc05f16c1 0x18fa5b0c6e909da) (w 0x1b0c1b74bc78bd6 0x2c262bd8b089793 0x1bca5e5c4630ad9 0x162c45d4bcd86d6)))) (q (q (q (w 0x2a2a5e7c1ef03ea 0x4b444b4bd183ee 0x2f5630d863e97a7 0x244c5ebc5ed0b11) (w 0x2f661d883b711fe 0x20a25edc4fd0ad9 0x1d9c19d4bdd8d76 0x2f7e37f83ac8ecf)) (q (w 0x1b4a5f0c5e10d9d 0x2f961958be38d7e 0x2f9e34c85ed0e3d 0x2fa614382890de1) (w 0x2fae1da83b10941 0xa2614382890de9 0x176c3a987e70bfd 0x1e663a9879897db))) (q (q (w 0x254c4878bef88d2 0xf1c389878097e3 0x2c6a3c0c3b1003e 0x177c2c54b1b86fa) (w 0x179414e8a5697e7 0x4bc09387b897eb 0xc4e189866c97ef 0x19b25f0c5db17c1)) (q (w 0xf0c3e94bf98af6 0xc9c5f14bfb8bee 0x2f8e02085aa864f 0x122a3ebc7d71021) (w 0x2fac25284a30786 0x112422785a68917 0xd3c1a68890889f 0x1a9c1a789ce97fb))))) (q (q (q (q (w 0xfe01f8be297ff 0x16221e3c423078d 0xd3c5454be38af6 0x10242344c018d4e) (w 0x177437744098816 0x1b0c379440b8bc2 0x127c3c04c0386ca 0x30165fe82e88f03)) (q (w 0x2492603c42d0b11 0x120432b4c098d5a 0x30361f385ae9817 0x101a607c57b007d) (w 0x11143774c118902 0x2fca609c5430ad6 0xd41dc4bf38bb6 0x30562bd8800806b))) (q (q (w 0x3c00a80130f29 0x30662a38b2e982f 0xc0a604c6a71811 0x3dc3dc4c1b8d66) (w 0x124407a84ae983b 0x30861b186f2983f 0x28e25e1c8ed1785 0x109c3e94c23864a)) (q (w 0x1b0c37847d38846 0x309e3f08810984b 0xeea549c6191525 0x109c4b34c29802a) (w 0x1fa42fe4c2b8846 0x1fcc3144c2d8eb6 0x1d8e19887628fe7 0x30be31682250b61)))) (q (q (q (w 0x5400780130f85 0xdd41d24c31925e 0x30d61bb83a49867 0x1ba261bc97d0de9) (w 0x3d44e74c398d8e 0x162261dc6ad069a 0x17dc21186cf15e2 0x191c3714af18d32)) (q (w 0x30f61b183a48c8f 0x258261fc6c70dc5 0x151c4564bb19762 0x310e31685b49883) (w 0x151c622c6bb12e9 0x31260098034988f 0x312e2a185390eb5 0x31362a185390f21))) (q (q (w 0x313e27f80cb1771 0x1ed261bcc370f89 0x2c6458b8ad30542 0x13f42b44ad383ae) (w 0xb0415c825a962f 0x31460f183ac9633 0x314e07a80f7002d 0x30a61f083e91851)) (q (w 0x314a62ac6bd0d9d 0x179c2c04c5381c6 0x26ae4d584a48b03 0x25f43784c578ad2) (w 0x15a44cf86ee98b3 0x2c861be8b2098b7 0x317607a834505d9 0x23ca62fc0cb15d1)))))) (q (q (q (q (q (w 0x113c2b54c6197d6 0xf7602183dc889f 0x19943ec8a0b0941 0x108c2fb8af10b12) (w 0x17dc1e189668fb3 0x259e4b989a90d32 0x318e22284410b4d 0x8c050444f889e)) (q (w 0x1a643ec4c658146 0x319e10b82fc8fb3 0x902634c26703f9 0x3342514c6b840a) (w 0x19944064c6d878a 0x31be50a86b6901b 0x31ce2b48c718f92 0x14c263ac32d0da1))) (q (q (w 0x204a298c5330826 0x39c50345338f9a 0x28c011808298ef 0x70455840238142) (w 0x31ee07382ec98f3 0xac21c817b0105 0x9c604f80a304e2 0x276e2f686bb13b5)) (q (w 0xbca50bc487142d 0x31f637d82f38d4e 0x1b825bec77516f9 0x2c645d24c7f8c06) (w 0x2c7e58f83431726 0xe9a5acc6b116b1 0x11c5a24c8186ee 0x320e302865c968b)))) (q (q (q (w 0x12e2642c6650971 0x15aa4cec569133a 0x2b52643c6b70a66 0x20b256ac5470d76) (w 0xcdc4b086bb14b2 0x19944ba4a598a06 0x26a43508b95066e 0x322627e85690f8e)) (q (w 0x2ee258fc6f9163d 0x186c37a4c8b89fe 0x323e1b48547191b 0x101a648cc711561) (w 0x1ab41764c9388ba 0x6dc2a0856a992b 0x32662bf8596992f 0x31c25b5c2a116d5))) (q (q (w 0x15a2638c6990b82 0x12040f54a6994d2 0x1bba64dc3a30cae 0x99c5f64c9d8c42) (w 0x1ecc2d34bed8b1a 0x1a645eb47b3897a 0xafc1d14bd78af6 0xdc44fc4c9f83ae)) (q (w 0x328e0848b489943 0x1972650cca11515 0x5a40c84ca588fe 0x12e45258ae682d3) (w 0x2f461928bd08323 0x162a653c0f116d1 0x2672654c57b0b76 0x32ae2788537091a))))) (q (q (q (q (w 0x1bf447f85c1121d 0x13f417688fb0d56 0x2ffc43e8913069a 0x129c35b80bf0196) (w 0x25c44d4880918c2 0xed434a849d0f5e 0xb3c18588dd0762 0x1ada656c309118e)) (q (w 0x17045ec8caf8fae 0x151c58b4bd991fe 0x22643e381b11963 0x23dc2508bb31352) (w 0x1bf447d8a4709fa 0xed41d98695195a 0xd8c4e14cad8762 0x87c2d882fd0c32))) (q (q (w 0x1adc2dc85bd1206 0x1e844d4897d1016 0x21f24e1c6730cde 0x13f428488fb03ca) (w 0x32b45aa89c318c2 0xb3c4848695093a 0x1bf40f28b549387 0x13f428488fb10fa)) (q (w 0x2dac3af4cb39212 0x24241768aa30f6a 0x15c5794cb5859e 0x32d411f8301017e) (w 0x240c0d386b1043e 0x16e42de82c516aa 0x202c35b8cad1386 0x12843d589a90e62)))) (q (q (q (w 0x242434a82cf1966 0x23fc48983b1076a 0x8e410b87b49387 0x16e416282071516) (w 0x1aac4d4880b0d6e 0x244c65989c30942 0xec41da89090d2a 0x2caa4e1c309118e)) (q (w 0x7fc579c3a51866 0x1be41a78c01058a 0xc2446389091386 0xe9c18f89f89387) (w 0x270c4874b2b875a 0x13f434d8bea9387 0xbb41698034995b 0x128a659c4af05d2))) (q (q (w 0x31e2251c0cb09fe 0x29844044cb58a7e 0x32de0da8a8294c3 0xba265cc3e30b5d) (w 0x1f5c2c64cbb840e 0x21f427f8c608faf 0x23cc0f481df11f6 0x2cae59582e8997b)) (q (w 0x1ba265fc7d70d6d 0x522660c6a50a52 0x33160e88cc380de 0x291a663c1b70ad1) (w 0x196a664c3b50766 0x18411f4ccb858e 0x333e0e28a82999b 0x15a2668c3790745))))))) (q (q (q (q (q (q (w 0xc244634cd38362 0x31fe3518c7e99ab 0x1ada66bc2c50cb9 0xccc51c4cd98b7a) (w 0x30fe3018c3e99b7 0x27aa66ec57f0b35 0x1a8c59d49eb8df6 0x1abc1f385b49677)) (q (w 0x16ec58445b58b9e 0x185613e86149613 0x195266fc9a10de9 0x15a2670c65d08a6) (w 0x39c0c04ce38a82 0x28942504ce583be 0x33a62dc86b699cf 0x23e635580dd11f1))) (q (q (w 0x8f2675c2d70601 0xb3c5b44ced843e 0x1a5c47988c701da 0x87c48140ed8d2a) (w 0x243c11e85bf19df 0xc1c46e8b1f0412 0x244c43e8a07118e 0x23cc6308cad09fe)) (q (w 0x242426d84d911f6 0x26a40a18141027e 0x23dc1da84bb0f5e 0x3b408283b30242) (w 0x1adc08e8113075e 0xed425d89711012 0x4141d9812111ee 0x47408983af01da)))) (q (q (q (w 0x44c1d780ed19d2 0x12ec4b88809023a 0xecc09088f7076a 0x134c47b40ed820a) (w 0x50e26d88fa827f 0x1ada674c6b30609 0xed41d98a6194c2 0x231c18388dc99e3)) (q (w 0x21f40a48a07197a 0x32b427f80bf1226 0x1ebc4d48c61094e 0x23cc34a80751992) (w 0x134c26c88fb11ee 0x3b41d883b509b6 0x1a4c2e08a6081db 0x3b447f83b50766))) (q (q (w 0x47408983ae94c3 0xb544638301040a 0xad446e825b060e 0x8fc51a823d057a) (w 0x1adc2dc821f00ea 0x14fc25b89711012 0x24241d989030d62 0xebe349890f076a)) (q (w 0x1a4c1d785bd19e1 0x3b607688ff14c2 0x1ada1d7c5bd19dd 0x3b409f4a61984e) (w 0x87c18040ed8286 0x3bc35682ee827f 0x31860778bfe8287 0xbba656c4ed0dd1))))) (q (q (q (q (w 0x1ada65ec2cf0d56 0x12ec47b4cc98d2a 0x81c06e82ee99df 0x5641914cf18d56) (w 0x32f61038cbc99e7 0x33d6076830b10bd 0x237467bc2071801 0x3b442f8cd519ea)) (q (w 0x12b6256859a99f3 0x87467dc0630479 0x231c65e82071782 0x3b442f85d50612) (w 0xbb41a6887c99fb 0x3b442f80bf0196 0x16e42d8487d859e 0x1ac42bf821f16d6))) (q (q (w 0x16fc54589030f6a 0x26a440586b7040e 0xb3c355887d094e 0x23cc18489c3118e) (w 0x33e4489869119fa 0x217c1d883b51212 0x21f667a88dd01da 0x300435b81f70fad)) (q (w 0x270c46385c117b2 0x217c1db83b10612 0x1f5e47f869301da 0x1a4c1db83b1197d) (w 0x243c1628a20997f 0x32fc2de85c11206 0x30045ff81f71782 0x2f041ba87c099f3)))) (q (q (q (w 0x28d4358806305fa 0x24242de83af1206 0x33ba1d7c6ad059e 0x88c17d8105025e) (w 0xbbc3da8bc106ea 0x20240fb89711516 0x243c1d786b7197e 0xb3c3568cf917b2)) (q (w 0x1a4c1da89090766 0x33543eb88f311fe 0x217c67a88dd10fa 0x1b411e43af81da) (w 0x543cb43b58b9e 0x1f064908013001e 0x1f5e06e80eb0f2d 0xbaa43ec2970c65))) (q (q (w 0x2aba481c20705a2 0xac44e84bc187b2 0x86c15a823e93a3 0x335635882fc997f) (w 0x13fc53c81ab14f9 0x13f435d897694fb 0xd6c43d4cef8d36 0x16ac146821499eb)) (q (w 0x15fc4644cf98b4e 0x17b4657858899fb 0x1aec62d4caf8d26 0x6dc41d4cff89fa) (w 0x1be43734d018392 0x299c61c4d0386aa 0x3543894c3984b6 0x13f454f4d05818a)))))) (q (q (q (q (q (w 0x4c00a87ee953f 0x1c52683c86f001e 0x96a684c49501c6 0x1b8413e8d0b862e) (w 0x4640474d0d8dca 0x343e04882fb0096 0x34460188025046d 0x28ee35d83371475)) (q (w 0x33f2689c3350da5 0xd543714cfd8b92 0xf7a68ac6730d02 0x32f445d4d178882) (w 0xccc4ba4d198b7a 0x3ac5b44d1b8a06 0x474089878f1a3b 0x186c45e4d1f859e))) (q (q (w 0x348e13782369a43 0x22f2692c37518cd 0x349e4608b439686 0x349a694c4d3116d) (w 0x7d40f885c90ba6 0x349e4048a190b72 0x2f3c2f685d71181 0x202c4b68d271176)) (q (w 0x349e34885b90d6e 0x34ae35680f71209 0x1e3a696c12f13c5 0xc040758d2f843a) (w 0xb3c68f8cbd19e2 0x2d0e2e78b4299e3 0x347e35b88091432 0x1a4c2dc81f503e2)))) (q (q (q (w 0x230c60082071176 0x1be45794d319a4e 0x7fc11a8d311182 0x230c45f834f1802) (w 0x7c45a14af39a4e 0x1f8446085b903ea 0x175c2dc86b71022 0x349e18588589687)) (q (w 0x1a4c45d82070286 0x2bcc45882cf1686 0x87408e830095e7 0x22d434a8d1e9687) (w 0x7c42eb88c115e6 0x16a2579c5b903ea 0x3ac4854c27984e 0x474089878e9a3f))) (q (q (w 0x25b42f58bce9a63 0x1adc276880b0dd2 0x16f43d18a171186 0x81c4fc88bb06f6) (w 0x8fc11e836305ca 0x1a5410e806105f6 0x39c07588b50f1e 0x22fc05f80ef01ba)) (q (w 0x22dc33c866f15e6 0x34ce35888bd0d66 0x69c22e89f71171 0x1d40a4840709b6) (w 0x16342d583c107ae 0x204c4b68a190f9a 0x7bc0f8880b1012 0x1acc45b8af303ea))))) (q (q (q (q (w 0x1a4c35888bd1a32 0x1adc6998cbd1176 0x32f468c88bb0d26 0x27de35888bd1a66) (w 0x27dc69880eb1209 0x2d224fbc2cf0cde 0x22d467688bd0b7a 0x224c695820500d6)) (q (w 0x48408c8d31116e 0x22ec57982cf020a 0x342a678c9f719e2 0x1ac174824104de) (w 0x90268cc8bf040a 0xd7c1378d3380ea 0x1a9c3da8345062e 0x2bcc45f82ef05d2))) (q (q (w 0xb3c678830316da 0x19d405e4d3593ee 0x96c1b8831f14d6 0x34643c78d3503fe) (w 0xc0c5b68af3117e 0xb3c6788301043a 0x3ac3c74d1993ee 0xc0410e8d1901ba)) (q (w 0x27de16789f719e2 0x81c12d85811519 0x2a3645f82e703fe 0xdc4678c30b1161) (w 0x22e268cc9f710b2 0x1e8c2a388b7099e 0x22c41bb8893165e 0x22ec46185bd0616)))) (q (q (q (w 0x1e8e1b186ab0d4e 0x1e8c17587b519e1 0x2d406f88b5151a 0x27dc42c88bf01c6) (w 0x22f41818b6d017e 0x2a361678301043e 0x96c13787a31541 0x9445a82411a32)) (q (w 0x1e3c695820501e2 0x87410f88bd151a 0x22fc1808b6d0606 0x27dc42c8af3059e) (w 0x9411e47a3817e 0x32846784a8d840a 0x8f411f82e705ca 0xbdc546878f008a))) (q (q (w 0x27dc42c8af3117e 0x2bd440542e7815e 0x16fc45d86b70bda 0x2a8446085090d56) (w 0x30043da82c51186 0x90434a830b1162 0x3c401288b510ee 0x1e3c45e8d2b040a)) (q (w 0xbf40278217043e 0x22fc3d180af05ce 0x216457982cf03de 0x309c35b42e793ee) (w 0x16f416288c10c36 0xc2c45d88b10d26 0x11411e823f040e 0x2bc17c8a8d0f1e))))))))) (q (q (q (q (q (q (q (q (w 0x22f457981f503e2 0x27dc42c82e70d62 0x14fc0e2856a8f47 0x11fc41e88b9184f) (w 0xb1432b845d0902 0x17ac30c861b1182 0x28643e68bcf0b52 0x202c404881312da)) (q (w 0x1a4c0fa81f10d6e 0x81c0f8c8bb0b7a 0x22dc4fb885915e6 0xb9c35888bd0d66) (w 0x2f3e1ba8a08907b 0x22fc41e82eb0f6a 0x1e8c173866f059e 0x1e8e149823885cf))) (q (q (w 0x27dc42c82e719e1 0x20f64fb8d2685cf 0xa4c3c782050471 0x85c5b682fd024e) (w 0xb3c3598d2d15e6 0xbf405b8d2e9943 0x96c1b883230606 0x19bc338820503fe)) (q (w 0x22fc3da82ed05d2 0x20f445882e7059e 0x22dc0f888bc99e3 0xdd410b8ca119aa) (w 0x32f441e88b119e2 0xb3c4fb885905ce 0x136445a41f195e6 0x20f61128b0485cf)))) (q (q (q (w 0x224a3f6c7830fd9 0x1a5450b48b58a82 0x13fc0d58bb8916f 0x26ee4dd84b893ef) (w 0x285e29086130dc5 0x2d32579c1d3074d 0x3032582c2070baa 0x7fc11c4b4d8afe)) (q (w 0x1aec29f8ae6981b 0x1aec29f86ee9943 0x29fe27e8a7e99e3 0x3342621c21b1885) (w 0xcfc4814cd183a6 0x1840a44d198d56 0xb5c3c74d27823a 0x349c0a4830100d6))) (q (q (w 0x12ba697c6b1043e 0x22ba69ac6a9079e 0x216469bc1f10612 0x6c46714d3985ce) (w 0x7c418388ae99c7 0x34f610082409a77 0xd8c1bb8b9d1125 0x350616a82fc9a7f)) (q (w 0x16fc1d182c51181 0x87c10b88bd15f2 0x154c4494d43917e 0xbec082811912c6) (w 0x34fc5ca88771a86 0x202c41687a10d6e 0x1aec33688010f5e 0x121c34e81f503e6))))) (q (q (q (q (w 0x22bc18388b11a72 0x150464441f583e2 0x77c45c889310ee 0x7d40d381e903a6) (w 0x7c445783071162 0xb0c11f41f59a72 0xc2442c4c89843e 0x7c445781f51a73)) (q (w 0x29ee53d89d083eb 0x34fe45f8a3703be 0x7a453dca7b0759 0x129443b84ff1172) (w 0x22fc19282e11a7e 0x350e0f888af0d42 0x21626a2c3071161 0x34fa6a3cd3709b6))) (q (q (w 0x22bc18388b106aa 0x9fc3094d3f83e2 0x33f445d443b8876 0x22d44b14d49917a) (w 0x1d40a481050232 0x352e03a8148916b 0x2f2a45ac8b51171 0x25c445a4bcb89f6)) (q (w 0x22d66a38d3710b2 0x7c445781df1a89 0x1bd45108d209a8b 0xbec29f83630732) (w 0x2c7c4608d3f043a 0x1e3c08e8d3b1162 0x351445a80e501b6 0x351c45c8a7910ee)))) (q (q (q (w 0x22fc4be8d3710b2 0x22bc24381f51186 0x1df43b4478f83e2 0x29e42e0833d0792) (w 0x1bec37c88b91182 0x129c17184291a86 0x7bc00281f3094a 0x1a8446182490486)) (q (w 0x22bc18488591162 0x824698400583e2 0x22ec03a8d2f19da 0x23042df85c1117a) (w 0x21dc69f81df0df2 0x216400280bf01a6 0xc1c18485b91162 0x121c0fa88c30d6e))) (q (q (w 0x20240f888af0d42 0x2ac2002c78f0eba 0x22e444982438a82 0x29ec0d381e903a6) (w 0x216445f8d3f10ee 0x9260f888af0612 0x16fc2e083d71a91 0x1be445c88c1155e)) (q (w 0x34c171433d8df6 0x34fc1248877064a 0xc244588859067a 0x1f1c40586b7060e) (w 0x1e844d4871d12e2 0x7bc0f980050f56 0x22bc35081f51186 0x14fc2b3400583e2)))))) (q (q (q (q (q (w 0x7ce29186e483df 0x19b20fac2b315c9 0x1ac441e42498d82 0x216400282e6867b) (w 0x160f888af0612 0x1a2425e89951375 0x1ac417d82fd020a 0x13b437342e78a7e)) (q (w 0x1da62bf89b28ebb 0x195432e84530c69 0x160028d288efb 0x1e3e304847b0cb9) (w 0x7c445780051a71 0x7c634b86b6800b 0x217a41ec35513f5 0xedc21040ed81da))) (q (q (w 0x108607787d6876f 0x307a3ebc6f91079 0x16f45c1483d8d5a 0x217e2de8b7090b3) (w 0x2c8243bc5bd181d 0xc2407648938d62 0x22c63518c3e915f 0x34b245ac6a713d5)) (q (w 0x173465f48b98d66 0x22f61a68ce49177 0x310a45fc6ab1205 0x17243b448c18b9a) (w 0x230e28289668ed3 0x2c12481c9c301d9 0x1a7451d49678d56 0x23d600588f49367)))) (q (q (q (w 0x180221bc66f086d 0x1a6c5fd46018bb6 0x1f4e34f87d29387 0x31724f5c42515e1) (w 0x1a445124a3b8d5a 0x2036330880c94f7 0x32ca572cadb17b1 0x17046574af18d5a)) (q (w 0x2c8634d8c2a960b 0x313a3ecc5050fb1 0x1a446394b838376 0x3f4006810297b3) (w 0x3f603188f4801b 0x1f4a081c5051385 0x141459047d3884a 0x270e34e8a5891eb))) (q (q (w 0x103252cc1ff1801 0x3122590c4ef09f6 0x10ec0c34bfb802a 0x148c43d443b8dce) (w 0x307e23f8576981f 0x19ac36989b915d1 0x305a4dcc69b0cce 0xd643734c17928a)) (q (w 0xec10a4c2b8c16 0x30fe08384b88077 0x310e030821d0479 0x312635b85330ad9) (w 0x313e008800b0201 0x68c0d281cb02bd 0x141454484a082bf 0x1d8a0d2c9731352))))) (q (q (q (q (w 0x129425086d3003e 0x1d8e00289731352 0x14382872101ad 0x1c861678d2a8e0b) (w 0x20a262ec6e90dfd 0x1d411f4a5f94be 0x20ec0df8874995f 0x6ac0da88389967)) (q (w 0x99c2ff4cb39966 0x19a4330858d0b12 0x3c00a881684cf 0x190a65fc84f0026) (w 0x3272142c285051a 0x98c3004c9d8cca 0x2b9a300c63f0c86 0x9ec68549a19342))) (q (q (w 0x27540bf8181053e 0x17c44f0417f833e 0x142c6858b0856 0x1b042a486ee93ab) (w 0x4242a989ba99cb 0x4242a584b89a17 0x34863c583de8a97 0x142a4854f13c1)) (q (w 0x19cc34384ae9a53 0x15ac21285689a5b 0x2c060028b009a5f 0x1c22004c0050011) (w 0x143894709800a 0x1c2e002870a8e27 0x1d3a388c0050e21 0x143a8474f800a)))) (q (q (q (w 0x1d36002874c8ea3 0x932387c0050e1d 0x14245424d800a 0x278600289e08917) (w 0x34123c0c0050f01 0xaac2344005800a 0xaae3ab89e10f36 0x184682c21d047d)) (q (w 0x2d362e38b4c9a63 0xaaa69bc7110e9d 0x16c269cc56b1a5e 0x34ee2bf821f0b92) (w 0x20da2dac21f0b69 0x142064d3f80e6 0x351631a86569a87 0x19e434282170601))) (q (q (w 0x96a61cc6e91872 0x1a143638301042e 0x180c3814d478cf2 0x351c3518c390dca) (w 0x1d343a082149a93 0x3c00988028e9b 0x194a6a6c93b002a 0x10326a7c60908ee)) (q (w 0xb4c3f74d518e26 0x14ba6a9c2eb166e 0x355637186e70d8a 0x8fc6abc06d0fdd) (w 0x8e26acc5cf1442 0x22026adc23f004e 0x16c2064c0cf0192 0x3576344867f0b9e))))))) (q (q (q (q (q (q (w 0x357e13f827d030d 0x18fa6b0ca911405 0x25f431086ef0886 0x358e40887fb1012) (w 0x16ca384c7090e4d 0x1c9e357822107de 0x4fa382c0a90e09 0x13f4663413f8d62)) (q (w 0x1a043448322998f 0x154c08484b89acb 0x35a610f85b69acf 0x179c2f285cf1741) (w 0x35b616289549ad7 0x178c2f486a30dc5 0x35c63588d3a9adf 0x13b427e86e712b1))) (q (q (w 0x14fc4b04d738bc6 0xd8c35b880912fa 0x1a943714d758d2e 0x2e826bbc5e30bd2) (w 0x2e862f385e50d62 0x35e64978d751a99 0xbb434680b50ee5 0x35ee2f385e91542)) (q (w 0x35f63c8878307bd 0x22326b5c6b11ad5 0x35fe05f80e716ee 0x136c6a6853f168d) (w 0x360620f841b082a 0x360e16781210601 0x178c2f486a70dc5 0x95c2de89c49b0b)))) (q (q (q (w 0x165c4a24d8784b2 0x178c2dc85bd1b0e 0x35fc4904d878bce 0x24bc4e78d7f81de) (w 0x36144ac84d31b0e 0xe646b5894d0722 0x36041198ad09b0f 0x305c2de8d7f05d2)) (q (w 0x361c35686ab1242 0x106c20a84d3125e 0xe5c6b5894d083e 0xe641c88d8512b2) (w 0x44c08e877295a3 0x135c6bc89589b03 0x106c20a8d77099a 0xf6c6a14d77883e))) (q (q (w 0x305c1e18aaf149e 0x25f46b784a112ba 0x20244ac89a912e2 0x1adc6ba88b71016) (w 0x1a5c1b189090bb2 0x106c6a68d73090e 0x22a26a1c41f082a 0x136c6a14d6f86ee)) (q (w 0x30c26a1cd771242 0x106c20a8d4309a6 0x25341c88399083e 0x2b4656888d71ad6) (w 0x2b446a1c5bf1ad9 0x25e2568cd6b129a 0xd8c6b68d738d76 0x1a445938d6b129a))))) (q (q (q (q (w 0x35de18488d69adb 0x341c1c883991b0a 0x105420d841f15a2 0xe446b689588723) (w 0xf3c35485948723 0x276a568c5e70bc6 0x350c1c849db8c36 0x31221c8cd6b129a)) (q (w 0x31226b6c1bf09fe 0xd3c3714d79838a 0x1a4434b895911ae 0xbf26c3c5e30bd2) (w 0x1e642334d898426 0x339429f854f084e 0x186c58789bb0c86 0x28fa233c9090bb2))) (q (q (w 0xc94490869509da 0x27823ccc959074e 0x28f46bb4a3f8bea 0x178c12b85e90dc6) (w 0x1a9c6bb4d8b92b2 0x15b43478cac9b1b 0x1ffc50a87cd0d6e 0x11940e289a50ff2)) (q (w 0xa9c1cf86fb1a9a 0xb0c65f85e30bd2 0x186c20a841f0836 0x1ffe16289551a86) (w 0x362a656c68f1b0d 0x1ffe4ac87ff1b1a 0x269423284db1275 0x32b435b88110ff6)))) (q (q (q (w 0x106c1618cbf054e 0x350c30d8415083e 0x1ffc43782c512aa 0x248463088d6995b) (w 0x285435b86950d2e 0x353423289a50ff2 0x1ffc4378cad0df6 0xb0c65f82a71a86)) (q (w 0x186c20a841f0836 0x1fe64ac82c512aa 0x22a40ed87990aed 0x133c683892f1a16) (w 0x24ec2ea8ad109b6 0x17b422e8465128a 0x2b9c58789a50a6a 0x25cc4b8897d0ff6))) (q (q (w 0x1adc40588091022 0x186c20f841b082a 0x15de34886bb0d96 0x17a424886b30d19) (w 0x1e6635682cf0bce 0xb144aa8d430aed 0x107c20d82c3197e 0x1fe41538391082a)) (q (w 0x15de26c89208723 0xb1436584db0dfd 0x35da3ffc3910ff2 0x2c3c2f6894512ce) (w 0x1a4435b88110ff6 0x341c4aa85e30b7e 0x1fe41c8839f0ffe 0x106c20a82a7058a)))))) (q (q (q (q (q (w 0x2a3c66a4391883e 0x1ffe3898d208ff3 0x259e18283d71569 0x1fe610f83090ff1) (w 0x256412b8a3d1b09 0x32b65d0894c951f 0x3940a44cbf8722 0x25342e78cbe9a43)) (q (w 0x3ac3b943918722 0x1340af4cbf81ba 0x28f2026c011009e 0x25620afc3251606) (w 0x1ba2581c4ed0dd2 0x2a3c37d86a70a5e 0x107c20a85e912b2 0x14fc4974d438bc6))) (q (q (w 0x25144e285969b0f 0x179c2f1825904ae 0x363618388d69b17 0x179c2f286b11ad1) (w 0xc2c26d886e8bcf 0x235c3498d8a9b1f 0x2cf26c8c3070d6e 0xb1c4aa87031ae6)) (q (w 0x17a449d81c9109e 0x25341c888ed0bc6 0x12d42334b3d9ad6 0x25e437a86630b4e) (w 0xb1c4aa85bf0c36 0x35ac4a682a7109e 0x119e4be8a1912e2 0x363e1c88d8f11d9)))) (q (q (q (w 0x14fc2b489611605 0xc946c7893b167a 0x24bc33785e30bd2 0x8cc1774b038d66) (w 0x235c08c80e70292 0xc1c454888d10de 0x69c0d981bd0386 0xa9c2338b03071e)) (q (w 0x19fc337839111da 0x1f3440a877512fa 0x24bc40887fb1026 0x46417d4b038d66) (w 0x364e185886e967b 0xd8c1b488a9167a 0x2c0e1c888ed1606 0x364446b85bd1b15))) (q (q (w 0x25341c888ed060e 0x121c5b04d959ad6 0x3bc199892112b2 0x31ec176888d017e) (w 0x2d8619285e30bd2 0x202259acb35095d 0x2c0e3378d951606 0x36561c8830711d9)) (q (w 0xc2c180811910dd 0x96412b837f059e 0xbf26cbc39111da 0x2c0c6cb8d99859e) (w 0x362a581cd9511ae 0x162a6c5c9450d56 0x2512132c26504d2 0x2782568c5bd15a2))))) (q (q (q (q (w 0x16ec4ed4d95851e 0x1ac102823c93b7 0xbbc073835e9b2f 0xd7e12c825305d6) (w 0x33126cdc0db0ee5 0x1b3a6cec0db0222 0xbaa6cfc6bd09ea 0x21ba6d0c66f0cfe)) (q (w 0xc1c18588d71b06 0x360e1c888ed0d66 0x119c1c781bd1119 0x1fec1af8b6106b6) (w 0x19bc6d087751352 0x202c404881106c6 0x1adc17d8301102a 0x50c490869516ae))) (q (q (w 0x8d446b886f059e 0x16e415383070616 0x24bc1c888ed1606 0x8c46c842359b06) (w 0xe4447686b70d1e 0x13646c9435f846a 0x3632233c39111da 0x2d862de8b039b16)) (q (w 0x24ea6c1c2310469 0x360c5814d8d9b1e 0x2c0e1c888ed0b06 0x1dca30fc61f13c1) (w 0x39c01b8d4b009e 0x21bc446809b1b3a 0x71c0e0884f1152 0x101c0d381c9036e)))) (q (q (q (w 0x286442c83d70452 0x36342de835f1012 0x2c0c4a2839111da 0x8bc1188213129a) (w 0x26e1e08d6b046a 0x1af42fc8d95071d 0xc9c36986d90136 0x256427e88c3153e)) (q (w 0xba417783250d4e 0x21bc10e82cf197e 0xc1c185822911ae 0x28645b888590896) (w 0x202c404877512e6 0x25142de835f102a 0x248434a8d8d1606 0xa9c48485d908ce))) (q (q (w 0x35ac4a6839111da 0x32a204dc2350426 0x13c458042318bda 0xd7e281888c846b) (w 0x20a4320838512f1 0x1f844b987f51062 0x186c2f687dd1432 0x293457343858d76)) (q (w 0x17942eb86548723 0x119e4aa809b0bc6 0x14fc49084cb125d 0x714624856b09fa) (w 0x11743488481109e 0x176634886b70a66 0x195c2ec85bd1b15 0x35dc2f185e50136)))))))) (q (q (q (q (q (q (q (w 0x1be44ac8ba1129a 0x255447686fd1276 0x163463485888bb3 0xd341af8a3890b3) (w 0x1894377435f864a 0x175c2ec48c38a86 0x119e4aa886f08ce 0x125416b81231599)) (q (w 0x242600e858c8bb3 0x25e6002877b094d 0x119e437830b08cd 0x17be2f787d30c89) (w 0x29362208c9d096d 0x2a7e22186210c85 0x23b444683551981 0x178c2f481c70376))) (q (q (w 0x2c0e35186e8959b 0x32765a38135116d 0x15a42b584f1174d 0x41c08587129983) (w 0x1afc19486d09b07 0x25341eb85e69b1b 0x16e42df8cac9b1f 0x1bec5478d769b2b)) (q (w 0x24ec4378d9311da 0x36542334d7792b2 0x365635d8ae69b27 0x25f457387f91299) (w 0x1a4443786b71012 0xd8c35d8d9308ce 0x2cbc6bb47f99aee 0x24823fcc7f91b26)))) (q (q (q (w 0x69c6394acd959a 0x1ba41d1869309da 0x1a9c6008a3d138a 0xc2c18488ed11ae) (w 0x96412b85e91b26 0x21bc3fc809b0bc6 0x2b32639c36312b2 0x1f344b48569094a)) (q (w 0x202440989a912fa 0x13b434986b71016 0x28f437489c5017e 0x235c3538c0117fe) (w 0x364c185830911da 0x95c2f4895918e6 0x21bc3fc85e304b2 0x13f464e8b16959b))) (q (q (w 0x2ace2818ab298e7 0x31cc4908c3b111a 0x1a4435b88130f9a 0x6c427e8bd898e7) (w 0x2ecc3cc88a91242 0x23b446b8c73125e 0x2b346c9830b0612 0x35ea3fcc86f0ff2)) (q (w 0x1acc35382cf1172 0x2b346c3893a959b 0x235c5478a3d0df6 0x95c185830911da) (w 0x2a3e4ac87f910de 0x18fa322c4250c89 0x25cc2f986cf084a 0x2b3640887fb1016))))) (q (q (q (q (w 0x95c1a6815f1119 0x25320afca8f0d22 0xd8c0938d73027e 0x7944af83a30ee6) (w 0x17b43678509111a 0x57c6bd86ab128a 0x1e6435988b91242 0x119c348809b059e)) (q (w 0x1d3a3ccca8f0d76 0xeaa639c36706ca 0x38c3b94c9d86ee 0x24844a28d2b197a) (w 0xe8c192815f1052 0x202c4f781db12e6 0x26c2a986b71152 0xb3c6c984670d22))) (q (q (w 0x23b435d830911ae 0x2a3c3fc886f0616 0x25cc4be879882bf 0x1a4435b880b1012) (w 0x364c18488d7151e 0x1e66437830b11da 0x24bc2a98d6f02bd 0x21bc18588ed0f32)) (q (w 0x30d4454415f8ff2 0x24ec37f854706be 0x23b446b8d9302be 0x2a3c365830b0612) (w 0x21bc23386370ff2 0x32fc662415f8136 0xbec0d1804d0122 0x46420f841b04b2)))) (q (q (q (w 0x121c0d2446782be 0x1e666bf815e834b 0x24823fcc4db02bd 0x57c5ab8d811a56) (w 0x1fe449d486f859e 0x31844b78d428ff3 0x57c36586a7069e 0x724427493b859e)) (q (w 0x1fe422e84810ad6 0x2cbc1af89f492df 0x195a547c7f90136 0x39c6a5496f92de) (w 0x2b9c33185a896af 0x84c4a68c358c36 0x1fe429f8b3d1ad6 0x350e0af897d1432))) (q (q (w 0x25a46468d8f148d 0x1fe429f8d4306c6 0x25ba6a1c97d12e2 0x26c2f185e50bae) (w 0x1fe429f8d4312aa 0x25be40987cd1012 0x6ac6b5cab11241 0x1bfc1aa888d09b2)) (q (w 0x57c04d83a30756 0x213a6b7c7f90ac6 0x57c0d381e71506 0x22a431b8d6f0ff2) (w 0x196437c89589adf 0x35ee2e7823e9aef 0x25542eb86f90ca9 0xf5c2f3894d191a)))))) (q (q (q (q (q (w 0x179e4b48959148e 0x213c5418d430f89 0x57c23381a703a2 0x107c20d85630ac2) (w 0xd8c3fc853f0962 0x1adc6a18808909f 0x27140a14d438d2e 0x1adc1ad852f0d26)) (q (w 0x1c0c4b78d850dc2 0x17a4167893b11da 0x107c20a825904ae 0x18dc2b1815f0bc6) (w 0x213c59789590d4e 0x350c46b87f90a7e 0x8b44b78d908e07 0x74c33782ef11da))) (q (q (w 0xb3c2338303197e 0x57c08c82fb009a 0x106c3fc85630ac2 0x13612c841f0962) (w 0x68c68785d71815 0x235c18388ed03a6 0x26c2f185e5009a 0x107c20d85630ac2)) (q (w 0x1c0c4aa87f90962 0x2512026c15f0232 0x1a9c3498d910ba6 0xc1c4b788d70d6e) (w 0xddc59788ed12b2 0x1fe429f804d06c6 0x35aa026c70312aa 0x204c356888d0f9a)))) (q (q (q (w 0x1adc4e781a703be 0x1a443cc835f151e 0x14fc0af893b12b2 0x57405e435f8ff2) (w 0x347c65f8773140e 0xbec33e8959043a 0xda44378303165e 0xb3c1af88ed06fe)) (q (w 0x57c20f825904ae 0x13445487f90a7e 0x13429f8d6e82bb 0x204c3e6830711da) (w 0x235c3fc86970d6e 0x13f42bb404d82ba 0x1be419289591472 0x57c04d83ab0746))) (q (q (w 0x235c18388ed0ff2 0x95e026895502ba 0x223422e89b31aed 0x95c0d381df0ad6) (w 0x178c2f2804d12aa 0x23b429f815f0136 0x1f344058973060e 0x235c34b86b71026)) (q (w 0x179a026c7f902ba 0x25f402683631aea 0x1adc476880912e2 0x57446b8697060e) (w 0x14fc04d85e30bca 0x1ac690404d8ff2 0xa2c14785a882bb 0x966269815e84af))))) (q (q (q (q (w 0x2232026c04d125e 0x57c0d381df1562 0x2c0c4ac435f8ff2 0x17a4446852f066e) (w 0x158c2f1841f082a 0x366a1bfc3250ff2 0x2b2a20ac15f01ca 0x2d844a6441b85ae)) (q (w 0x107e02685b91742 0x16e404d8d310829 0x77c6a5815f009a 0x105620f88ed02be) (w 0x16e46c585bd1959 0x1be44aa4467809a 0x16fc4548c9d12b2 0x253453e835f1372))) (q (q (w 0xdfc5d0853f05c6 0x94c0fb80310422 0x127402685b90136 0x1c7406984ff0d2a) (w 0x29e44d487c70f56 0x1fe4243888d11ae 0x1342dc809b1a66 0x90c454425382be)) (q (w 0x57c0a481a703a6 0x235c53c89a90f8e 0x94c3fc8487111a 0x23b4497841508ce) (w 0x9640af8075083e 0x8242de89448487 0x57c5d08d81129a 0x26c120804d0b72)))) (q (q (q (w 0x1d4121804d0b72 0x2b44656409b82be 0x1342dc809b1242 0x26e0208704809b) (w 0x12ea0afcd7d0975 0x90e6c1871307b6 0x7ce37b835b03e5 0x94e1e18c070941)) (q (w 0x178412587491001 0xd7e22589b684b3 0x143a1bfc54f096e 0xfc220ac7590f7e) (w 0x101c0518457010e 0x119e68b84b6883f 0xf6467285ed0829 0x2864584861b161e))) (q (q (w 0x20443fd880912fa 0x9662ef82588a1f 0x15a422084ef0f21 0x121c2b584b71a5e) (w 0x15de2fc86d08ac3 0x307c4fd855b1785 0xd3c67a45e391de 0x179e18a82cc8bcb)) (q (w 0x23c445686b1152d 0xc407d45e992a2 0x10ea381cbff1802 0x79437d8523183e) (w 0x148e35c86ee8877 0x228235fc6bf0da1 0xd3c55583ad0df6 0x1d265bf88ac8e3b))))))) (q (q (q (q (q (q (w 0x1d660e681e51141 0x10323b9cbff1291 0x23541d984f506be 0xc44147836e8f33) (w 0x1e6451c89b7165e 0x1c4638882cc8f33 0x103221dc3550875 0x15242a786bb034a)) (q (w 0x1efe19885768f57 0x1e0c0568c1507bd 0x112c20687910e26 0x1044be89b70d76) (w 0x174432e47f989ea 0xeb2437c603109f 0x21ea446c34f0df6 0x43a454c8f118ee))) (q (q (w 0x2c843bd872d0006 0x235e277842901da 0x23b661a8b791919 0x2dba454c8a910b9) (w 0x127426e4921809a 0x308417f492f8962 0x2bb249dc6790d72 0x251602682ff06e2)) (q (w 0x34427b85071aa1 0x1104225863e929b 0x273c337830292ab 0x25661928363020a) (w 0x10324b7c6c31799 0x1bd4379844b0d82 0x186c672877a9373 0x112c20a49fb87b2)))) (q (q (q (w 0x2a3e37986f50d82 0x216a454c8a91189 0x112c3ad4a9797fe 0x199c50e86ef0bce) (w 0x6342b545e78816 0x1bca50ec9b90882 0x2c82565c6c30622 0x287620584fb143a)) (q (w 0x2b4628284f50f21 0x2bb630185d10b31 0x64a581cc0f11c9 0x5ac0b3894d089a) (w 0x239426d885c82cf 0x12dc00f809a82d7 0x20244d489710942 0x1a5435b8b471016))) (q (q (w 0x21d204dc0ed090e 0x1be447241d583aa 0x10b4322444d8dee 0x138654f84e1082a) (w 0x11242a8810f0975 0x14004840d0e56 0x31406a80ed090e 0x219c60f88708013)) (q (w 0x239460088ce8aa3 0x4744014645927e 0x253634085948e57 0x96a3ffc01f0ffd) (w 0x1341bc425b809a 0x2066026881886f3 0x1d7a540c04d1501 0x134533475f809a))))) (q (q (q (q (w 0xd16026834494cf 0x1ed2529c04d14a5 0x13457c47b5809a 0x2be60268b0a953f) (w 0x27e2585c04d16a9 0x1345c649f9809a 0x2d860268b9296ab 0x29aa52bc04d14ad)) (q (w 0x1340074a6b809a 0x2dbe0268ba2801f 0xafa139c04d04e5 0x13400942bf809a) (w 0x5602680148027 0x2b4a51dc04d1475 0x13458c4ad3809a 0x2c7e0268b1e9633))) (q (q (w 0x30a2586c04d1619 0x13464f4b79809a 0x2cae0268b2a971b 0x27425c9c04d1a19) (w 0x1340bf49d1809a 0x2e860268cd082ff 0x30e25d1c04d17f5 0x1346b04bcd809a)) (q (w 0x2a460268a9097f7 0x3522603c04d1a8d 0x44c395404d809a 0x3b405487089817) (w 0x30563da82e8981f 0x215a088c1110f71 0x30864cd886703b6 0x30a60ef81e91109)))) (q (q (q (w 0x2c2a54dca9b1109 0x327e4478c398dfa 0x201a656c2a70745 0x4a417d4cbf801e) (w 0x2bd454e86d899a3 0x2a76132833a8db3 0x1d9a366c6cd1779 0x136c49f47678e1e)) (q (w 0x1ee267ac873177b 0x543dc4d0d8226 0xf0c121840c9a1f 0x12942508beb0182) (w 0x2fae34a848718da 0x348647781cd111d 0x274a36cc9730db1 0x202a699c34d03ca))) (q (q (w 0x1b662f686b70db2 0x1bf41628b5b16a9 0x22140ed887496b7 0x85c3da4d438eb2) (w 0x540098cbe9a8f 0x80c3038596997f 0x174c11c4d498ba6 0x80c30385989ac3)) (q (w 0x27441d14d6b8ba6 0x27426bac3791adf 0x80c1204d778686 0x285a6c0cba11aff) (w 0x27441398d190d8e 0x22344e982b10afa 0x27422bec6a7069e 0x22361d683a706e2)))))) (q (q (q (q (q (w 0xd0c5b089d11749 0x82411e4a17911a 0x215c0678894974b 0x234c06082429b0b) (w 0x33e26c3c48710b6 0x1204052403f807e 0x216c19686d29b17 0x172466e4d8f90e6)) (q (w 0x3c0098d0e99bb 0x219c06788ce9a1f 0x364e2bd858c9b23 0x366e43880cf11b1) (w 0x2a1442a80d310b5 0x234406788689b47 0x1e403d86129b4b 0x22126d3c1870dd2))) (q (q (w 0x32920eac1e103aa 0xa9c5dd41e18bae 0x25ac6ad8a0308ba 0x8fa4b5c21f0b9e) (w 0x27b25ddc2c70bae 0x3944014da9823a 0xaf412d4dab81b6 0x175c11d8dad856a)) (q (w 0x23c44f787b89b5f 0x79444b4db1915a 0x81c5454db3839e 0xdec12d4db58d56) (w 0x15ec67c4db786fa 0x7941aa888c99f3 0x35de6bb8c9c9b73 0x369a6b7c1511add)))) (q (q (q (w 0xbb41748685040e 0x303a6ddc6a706b6 0x70404d4dbd81aa 0x1a5424384a50ad2) (w 0x36fe2eb84068137 0x11741e083d700ea 0x370e0d38d4a9b83 0x204c05f87cd0ad2)) (q (w 0x371634a86b7116e 0x37126e3c51b1785 0x295a6e2cb47020a 0x353c371865d052e) (w 0x3726353860908ee 0x202c4d483070135 0x1a5435b88130f9a 0x724240883e8137))) (q (q (w 0x4c00b4dcb880e 0x24d26e6c00f002a 0x2d1a6e7c8cf197a 0x3c43f74dd1820a) (w 0x1e326e9c85501be 0xb5c40346bd8d7a 0x1840a788068f1b 0x5fe0a4817f00d6)) (q (w 0x375623f85d70cb5 0x30a44428dab1a95 0x376616b813e9baf 0x2e426edc37104b5) (w 0x13f46e24ddd8196 0x37861e28d509bbf 0x378e446836116c1 0x325a6f2c2cf027d))))) (q (q (q (q (w 0x324e46b85d51926 0x325e09f86891191 0x2a5c4394de78b9e 0x11042064de990ba) (w 0x15ac5db8d2f1b06 0xecc29f8135019a 0x23c4503887a826b 0x7dc2f5858a9bd7)) (q (w 0x12c42b184dc9bdb 0x1a144eb4def893a 0xbb46dd81ff0102 0x257c35382e9030e) (w 0xc9424f858e93af 0x21c42f6882915ae 0x308465e8b5b10d2 0x2fc34a886710ae))) (q (q (w 0x1614189833a8b1f 0x1c7c51c83c90bf2 0x25cc4d486bb0942 0xc4e34a86b71016) (w 0x1f4419dc5cf1191 0x19cc4a280b71b77 0xba44c289cf03fe 0xb3c1a6895f0302)) (q (w 0x37ce10f8cd49be3 0x37d643a888906ee 0xb3c18984ed1be2 0x1de4121870b0072) (w 0x1d4c3d587910ed6 0x121c1d983d70eb6 0x25c40d2854f0a92 0x33406080bf1012)))) (q (q (q (w 0x25cc2c78ddd1a86 0x202c4d486bb12da 0x154c6f786950d6e 0x1a546c187aa8627) (w 0x240c65e8ae49be3 0x33418984bb1be2 0x154c6f784870b1e 0x25cc4b686bb0d96)) (q (w 0x1adc40489711016 0x1e72189c0bf0d2a 0x224c091835712be 0x21ec47480391bca) (w 0x33416782430e26 0x225c3d58ddd0182 0x121c18988dd10ba 0x25c440589a90aa6))) (q (q (w 0xc4e34a86b71012 0x2614555822905f9 0xddc1a68dd305d2 0x215c42a82cf13de) (w 0x5444e88aaa8453 0x8c46be458f869a 0x226c61c80391156 0x2dc2c788a11146)) (q (w 0x7dc0ff82cf128a 0xba44c2895f0302 0x15242a9834d1976 0x202c0d2896d0a9e) (w 0xec434a86bb0d6e 0x35cc1888a9c8463 0x221c414858f8af6 0xb3c65e8b9b1bea)))))))))) (q (q (q (w 0x1aec36588851872 0xb3c4a249039a86 0x261425d81ff020a 0x240c1a6823105d2) (w 0x25f44b8897312da 0x1dac25284ed1012 0x121c25383b10eb6 0x202c0d2854f1352)) (q (w 0x152434a86bb0d6e 0x8c65bb85531a86 0x1eec2878df30fa1 0x2aac3ca82a7058a) (w 0x36d416789ef06ee 0x163c6f8815e9207 0xf1401c88ab1052 0x2284451889b1872))) (q (w 0x37c0788db51206 0x25cc4b68487069a 0x1dac404897d12e2 0x6942a783b10eb6) (w 0x1a5435d86b71016 0x57e2a98d430a92 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,465523892145839736004465362548103865081862),(6,954862087519273109),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(17,515044718053547161499015979150),(26,108312969494662),(29,161631296610313),(31,108209708009455645025157143),(38,5132016673969828652030718452670614),(42,891795199122014343),(47,7674638256169192398983),(72,113260906021007),(77,257520848090887016794078847000),(100,954848886466486293),(116,689132662241525788),(118,548888),(126,127008895303815),(129,15385147564608570695757),(136,76168193389470842753155196),(138,689133764974657566),(154,7139670653093377731816296682807317),(159,15503605910),(161,959366238378950809),(169,1139531116677685405),(174,720662262310944901),(175,79404685096579737567573822968961295937104380230774223799849287705),(179,26125523834747035747821853432657438059536396206086),(180,5801001907481576369783034735730710),(181,105559559241752),(191,36890539458850995882867163152577101876),(200,36876406926329292692013078),(210,126035128930346450903801933),(234,725163659088871452),(240,1153054011597529264),(247,1585320401323090000),(248,25233784885),(249,76473782561672965406498973),(250,7674633752569565028488),(254,1315079681447600132),(261,99517413433477),(266,161631296610310),(276,58337349238420045813743640),(280,17631381919212416027048905490949096206833421811732),(282,2535576054278599099717986134999084),(289,8296352310013454361379438493581316),(292,15385107028912718364722),(294,1769972931565568044),(297,7221379653189394876021174654615629),(298,1135011022027219100),(299,13208337187768711503919),(300,124836348792945816080121874),(301,12483674284),(306,107598678058756990325727277),(307,7383678546518012172228435154403396),(309,130870204740245898366582796),(312,66800826099900788803485832),(313,77380587606836832189685934),(322,13577312602188096593959),(324,210013029539887),(333,999895335282401430),(341,152464114477142015958780054190553332850734),(351,106115355779217),(358,1819486138784964626),(367,37782695435645196773670965),(371,115465034386579482185834583),(372,103366241058964),(377,9445872482560035258516),(381,12752044182),(385,135252682383510),(393,246389691518243036129432274940695014703125),(403,14020088509750529499195),(413,15503999174),(414,1071984270167023791),(418,103915996954781),(427,7084401004151520624668),(431,1720443783441145927),(432,1153027619224289430),(444,106115691282591),(447,14094852772111974023247),(450,108505704505395335228334145),(451,4612122915425703477313),(456,36876406926329292692013126),(471,67),(474,127004734423173),(475,222108194734179),(476,108311694327940),(477,109411205955716),(478,116008275722372),(479,124804368744580),(483,1459212464192790532),(484,1459221259950268420),(494,1468220762757849127),(495,1468229558850871302),(504,1035945575865442438),(516,1513271053555212304),(517,25636462686),(518,15053020595190753755202),(520,112709740839044),(522,2515281263158786803703400460992540),(523,113809252466820),(525,7748348669620493910163),(526,120406322233476),(527,38552277361872608387087029389998825608),(528,815235655193903188),(538,887303695062114436),(539,77380587620358628872519861),(541,76472970819354881758044308),(550,1157564208629153856),(551,886471457437845056170932953120),(563,846849518089057877544720277510),(581,56494542842846765292210624021519187972),(593,12544222866020157857817),(596,287231408959917638049996210196),(598,73753035317191154666340501),(624,500916249433730844350698202408922258997276),(625,126941712488478997090025498),(629,76473561146694288360972484),(647,34437892466010122618143215135487263811781492342812),(657,210023566131294),(664,1135030266232471708),(665,3088737),(677,12617982821817683009561),(680,633892403614391364610530476056),(688,65803926046316848081239311119546859552),(699,114852565098911131977089069),(702,9445872500153026781344),(704,15436906723),(716,1062977070777794724),(719,1071984270166614182),(730,15973802199),(748,117108659953811),(753,2854839788556243803205051671378290321149263936),(754,1139514621720789020),(755,7748113228525958919659752226447378),(756,76169005032684441536299038),(759,1032553218108844285700589854768),(765,13429788193594314358860),(766,13429734148748914294828),(767,13429788193594314162220),(768,500916249433740747871160036878566971506754),(777,1080994217999302828),(778,1135039063399170237),(779,1135037413527748780),(783,18777597050402363529304283675741339692),(788,13503521126143398363182),(793,131957436039342),(794,131407076245678),(802,8264880003536931782708),(803,633901773896676373714697683121),(822,15385134060406556999730),(862,126035128804232467466305562),(863,14020088509751603200059),(870,8376944686380831844105949469515826),(874,1711436585126035516),(875,103065538357668497993728060),(876,448179029088841898906497097820),(883,1153060608667254972),(885,12618009843414641926169),(897,76472380379406792505098386),(898,163423802254450953630540414980),(899,1135013221788254238),(900,19948382936384840604368900),(901,1787965337157812228),(902,11400650838089163833364),(903,1751958533056086060),(904,19949416080169151068422148),(905,1842008532686258180),(906,7748447747163028619411),(907,15385147574504980783196),(908,35062427851553545898213396),(909,1153027620096827559),(910,76471679349086047502598174),(911,1711436585663037532),(912,14295670917),(913,3252501),(914,3350805),(915,1044962122311327879),(916,3252503),(917,8264830478787793682528),(918,3350807),(920,3547417),(921,3350811),(922,3547421),(923,3547423),(925,3252517),(926,3285285),(927,3350821),(928,3252519),(929,3285287),(931,3350823),(932,9298028299147228971038),(933,1769946542883889170),(934,3910970977696532979718),(935,1819512527466643500),(936,1842030525603495980),(937,14352044320389790793794),(939,14499618272979467206722),(940,869283249305419806),(941,14942340130748496445506),(942,1153060608666992733),(943,633901471333153050184327233708),(944,117658348167263),(945,312047864918742110069964456201002068973286597073190918),(947,262462633392378466706752110620),(948,15504023767),(953,8412584591855373484132),(954,3547457),(955,3187015),(957,262473514794756239832709087236),(958,77380144848956866029813934),(959,3318085),(960,3431436709216217350150),(961,3252551),(963,3318087),(964,3318097),(966,810746348211044404),(967,77380587593332632860598448),(968,14610298737421724516418),(969,80273342496875),(970,1026900988382969956),(971,954843394345042004),(972,37272551627140024652111603086531340989849691127838),(974,864771401797632064),(977,1044940128655818916),(978,1535796200195457084),(979,19275996696640531701791571590420660244),(980,114852565098911132782338093),(981,8458775001578015422106376939937858),(982,12950091770787864870978),(984,53199193175658590463164552),(985,272378244514564324466885181462),(986,106115557138606),(988,1134987379439861884),(989,1080944183911415920),(991,114852565098911131977130029),(992,981901280825409620),(993,963850593599782998),(997,3023201),(998,3514721),(999,623995531359238162279860240532),(1000,1035908187637710950),(1001,15385052987366054699085),(1002,3449189),(1003,1139543210634780829),(1004,37782769240641937435402317),(1005,309521886228302928163606331430),(1007,279807698323500495343442067494),(1008,3481959),(1013,2271904730338006202848682145497134),(1014,3006791),(1015,684627416702812184),(1017,15053047628335000698926),(1020,309054709498572573172487689962036227598909846847676420),(1021,3481969),(1022,9445602264932722991264),(1023,252563344687448504474666156038),(1024,15237560107816880586802),(1025,1008886589873487968),(1026,8892267480221696008334),(1027,810728206269186100),(1030,563007134200651836),(1031,3137877),(1035,657604719426961424),(1036,127006345101462),(1038,25569427560),(1039,37783101318059662709923844),(1044,14020088513050473963580),(1045,75566940623001156840734867),(1054,8117535783463230546077),(1057,864775251229179968),(1063,9445818463007228428464),(1068,7221260810945623479514783197593604),(1071,1612349146651205670),(1072,126034796825896133218549796),(1079,9445872508951535943856),(1083,1612345298225651719),(1086,131957436039345),(1087,108312164229252),(1094,140750441906336),(1097,127005539819679),(1101,711649014467035166),(1108,7084108205846123741208),(1111,548917),(1112,9445872508951535780027),(1113,1044962122311188646),(1114,9335178524913699397813),(1115,468424944620576788),(1116,14429864071),(1117,132506654728328),(1118,8117436686676624883865),(1119,125906699378869),(1120,1108018014988058799),(1121,1720442134777831503),(1124,127558852821190),(1131,144296340892049234050952912644575064154118),(1135,945894394409418225386343145566),(1142,115465624317555935716106334),(1146,14021056788617746849869),(1148,125906229338259),(1150,15302557813),(1152,1080990366486618164),(1154,1098977826827305093),(1156,881448370657337264748827418629),(1157,139100368830597),(1158,1080989266974941236),(1160,1135039062794535017),(1162,1080989269122424916),(1168,1139548706582134934),(1175,123155503571029),(1181,1720513058311422046),(1186,1107991623152009366),(1190,9261364533069216522436),(1194,13577312604388730724423),(1196,815232900642873367),(1198,12618036870511105556559),(1199,103366241001605),(1200,210015110283326),(1201,1540282755446382614),(1202,6383316631413488566420),(1203,846825343151766330858523050071),(1204,210013029818430),(1205,911193691685916060652258861160),(1206,3416421),(1207,210013029621791),(1208,3383639),(1209,3416445),(1210,309521886338924840862301519904),(1211,309521886338974382107604516896),(1212,306081193073570517837735256520096343728308742457966596),(1213,12654610563498200170504),(1214,3383679),(1215,3137917),(1216,37783211921961260960677919),(1217,118209446723734),(1218,135802303979668),(1219,3121521),(1220,2535603292889062664220725840937040),(1221,8744567407048492089396),(1222,9297884160865784561694),(1223,13208364209916567396422),(1224,98966314844212),(1225,3137913),(1226,9076838540034976899143),(1227,35062317171089103640510484),(1228,1720442133703827487),(1229,869283249036984350),(1230,29319919527919614859411478),(1231,3137889),(1232,36876406926330942429200416),(1233,10268442708),(1234,13577312605488175251504),(1235,10268442710),(1236,3416405),(1237,13023923784178958221332),(1238,128105990357056),(1239,105563384610880),(1240,3579082729299630407712),(1241,1711436584387518493),(1242,118210252128406),(1243,210015110414430),(1244,1010274528383776625181474701374),(1245,14094852763866106617878),(1246,29319661241973535297241117),(1247,105563384709184),(1248,86871687036958),(1249,4612122919272450531357),(1250,837769048171520100),(1251,9334908288592877338778),(1252,1026943867390058592),(1253,135253286338695),(1254,57429843203460139597349006),(1255,134153036538004),(1256,12953534641),(1257,1153054008711544992),(1258,32519705027659348935003224510071125509804759826468),(1259,626470203544993465528128610452),(1260,85772175409180),(1261,4612194981816908103728),(1262,9445872508951536042172),(1263,1855536379099480096),(1264,262470492037476332793191841836),(1265,135251876823175),(1266,1098995419684708499),(1267,1153054008711561404),(1268,103366241132692),(1269,37783433336941040001228877),(1270,12751913095),(1271,12953313415),(1272,5903665252851260743816),(1273,135252682129555),(1274,869298093987987519),(1275,287231409033704604446746714132),(1276,105015844151461),(1277,519970234150824897970266585852669946511364),(1278,2353017036080758018233946767392788),(1279,1080989265095893016),(1280,127006948900996),(1281,1071984270166769830),(1282,130857454854342),(1283,139100368904340),(1284,12752117910),(1285,3514709),(1286,9297843613625530097688),(1287,6641553030194527731764),(1288,7895931627206777421888),(1289,725165861937872960),(1290,3449209),(1291,140754468479136),(1292,3383655),(1293,210013029883966),(1294,555404300591418671371356107305037991239703),(1295,9335052421375286984858),(1296,15503589511),(1297,131407076188334),(1298,22885073000),(1299,1085495065156288648),(1300,1044941228570157192),(1301,1153054008711561376),(1302,9445872508951737270445),(1303,3579060207451860369430),(1304,1153054011731320968),(1305,1085495066498482312),(1306,132504104517768),(1307,9445872482559699689625),(1308,68726456811580),(1309,959366238379032733),(1310,869298644079460476),(1311,20771479616327491572077834781940203566),(1312,1711436585663037500),(1313,1044961022799683748),(1314,74357940935341590908985522),(1315,1540284404713799750),(1316,3449175),(1317,3137879),(1318,115465033855101944296251471),(1319,210013231210558),(1320,1099004215777730733),(1321,623995533130310267332200071364),(1322,9298240007367881752712),(1323,139100905971886),(1324,139101174407341),(1325,309521886338924839761984585760),(1326,131956831232101),(1327,63145550647122476797166260155119534116),(1328,24093032552),(1329,1044931881580241029),(1330,76473634987712128721838227),(1331,139100905914525),(1332,4501442454832206561312),(1333,9076897068139441995924),(1334,56497139313180040295859044488357519442),(1335,3514711),(1336,139100368904339),(1337,810733703222796349),(1338,139100368904325),(1339,9224480056518695862453),(1340,12544222866021097578525),(1341,22885146728),(1342,29319919496391666742583325),(1343,102763306875732796166021140),(1344,1153027619291390109),(1345,12987016787982039646225),(1346,810733700538114069),(1347,8892402627796626964589),(1348,114852565098911131373248581),(1349,134153036538020),(1350,1044934630493560965),(1351,519972061839301769255874464770469795446812),(1352,127006076666023),(1353,210022761488506),(1354,37783433354950489835978772),(1355,9334921779597931872280),(1356,12581242475301330190396),(1357,73752740007131645353918492),(1359,106115557081245),(1360,1098981675319574661),(1361,1098977826827509908),(1362,1044931881580273797),(1363,9335097462319832473764),(1364,864776896871931929),(1365,869298093987987615),(1366,102762974748764479068282900),(1367,1540284404713824326),(1368,12986944728738130296861),(1369,12987070831177568067609),(1370,1540314091997552710),(1371,135252078149695),(1372,7121298999746388861088),(1373,1878069771875614780),(1374,1855536379099578400),(1375,8560320698775009263749),(1376,135256373444758),(1377,62870636653085369849487502),(1378,29319919505397767626555414),(1379,8191223651426725183630),(1380,9224480056518695886995),(1381,210013029638203),(1382,933444573054567718107344601165),(1383,3579060210201176481821),(1384,119688268305299409180672066),(1385,1153027619626934417),(1386,563003283292282909),(1387,114852565098911132782731356),(1388,7822122132367738052740),(1389,16913301621),(1390,309521886338902317915691253780),(1391,37783211890433314655543316),(1392,4612068869479717904404),(1393,135802303979653),(1394,138553766846531),(1395,1720442135448969310),(1396,12544348966810663755796),(1397,105565935476894),(1398,1139543212245418148),(1399,16443228326),(1400,66498779337639292866560134),(1401,9445602264933595340953),(1402,126035128867289459990429732),(1403,7822131103828367581207),(1404,1153027619291398301),(1405,15975024496765919461384),(1406,131957435981998),(1407,66497856833789775383339156),(1408,33551491928950896100589612),(1409,9335047902374241239068),(1410,563012082607079492),(1411,4612194981816907989030),(1412,1612350795918647366),(1413,1153054008711487648),(1414,1153054008711315613),(1415,13577312604388730921008),(1416,13208422760010325221446),(1417,1080947480902557720),(1418,1135024764445753439),(1419,12987070831177568526368),(1420,132504104681649),(1421,8781442908838572581009),(1422,6896653167013176940455133813817412),(1423,139104395731104),(1424,123314344747336099095494722),(1425,4280113051144748154902),(1426,563007133730701341),(1427,25703645288),(1428,9297848146914051948629),(1429,77378373745324965554774164),(1430,27649802344),(1431,68726456827966),(1432,27918237800),(1433,123705259376664),(1434,484602636411945350640138360852266651238436),(1435,103366240837765),(1436,1040435979675148435),(1437,9445872513900143747260),(1438,104464746012825),(1439,1080990368634101844),(1440,1035945576267300947),(1441,135251876847751),(1442,9076843046387410083975),(1443,468426044132204566),(1444,468422195706847254),(1445,124807187701924),(1446,1108016365720871127),(1447,124806717800596),(1448,9445818464106740195504),(1449,1067447680156934276),(1450,9445746381770133438623),(1451,815239504021627030),(1452,127005539614855),(1453,8892344059559182336159),(1454,954849988797194324),(1455,67102393539577835217404049),(1456,139101174472878),(1457,64986330637898063820193927),(1458,4612077878328575647773),(1459,114852565098911130903347229),(1460,1031423832416747653),(1461,135255970693295),(1462,135252078354582),(1463,1153027620096704657),(1464,13208364209916567396390),(1465,127006345150639),(1466,127006345175190),(1467,4612154440623094734868),(1468,981902929958592644),(1469,15302295669),(1470,15975173134796821102623),(1471,106114013454486),(1472,123707944280128),(1473,35062427860559644097486873),(1474,520012606275053889263090421656877483671632),(1475,1724930340168548374),(1476,4612077876679308206102),(1477,4612077878328240087065),(1478,7121298999747663880337),(1479,1107989973884395655),(1480,12544348967910376710164),(1481,77380587633871626241040558),(1482,12544348966810663952413),(1483,1720443782971269151),(1484,9261364533069014925476),(1485,6896643259562672859308497589387284),(1486,1720443782971244575),(1487,810732055700734004),(1488,7121289985950399848601),(1489,981897982156251301),(1490,1044961018772521093),(1491,123314603042287727034376258),(1492,64079746868077093224218708),(1493,111225344864159682825683021),(1494,12986944727088862855199),(1495,968373436358566035),(1496,4612122919274463871008),(1497,118210453479583),(1498,1585320401255530525),(1499,1585320401255964704),(1500,287231409033736142290602426388),(1501,132502292406408),(1502,138548733771872),(1503,9445872510600199241915),(1504,12618036870511105581135),(1505,981897982156210240),(1506,7674638256169058181253),(1507,13577871053491706593360),(1508,11732683208822041722910),(1509,12987016787981436035104),(1510,626471413061253009553180827798),(1511,12953444502),(1512,134152565792805),(1513,968379483134885918),(1514,13577312604388730921040),(1515,107599010140684363347304516),(1516,4612154446121257369632),(1517,12987070831176964505632),(1518,1711436585461653564),(1519,76171182081789450612244640),(1520,1711436585663029340),(1521,107598678076773038438522948),(1522,14020088509750529450013),(1523,1711436585461653596),(1524,210014908588079),(1525,465562772287855141106436279592508826697753),(1526,32519794234724528482963367466893020315057903927362),(1527,277330608654923736974124138512),(1528,72539681652918763341316112),(1529,13134604256868827963428),(1530,1139542110049312935),(1531,1135025313731870844),(1532,126035018222853264996188210),(1533,8781695141206178611372),(1534,869298644079050780),(1535,139101174407316),(1536,139101174407332),(1537,210013029670971),(1538,7121258454154327588892),(1539,139105066647702),(1540,134702322122836),(1541,1008890439305035872),(1542,1044934631164846246),(1543,1106912743459423043588),(1544,8892375587506359509128),(1545,14094897806459651350560),(1546,869294245563105428),(1547,1026940575633997924),(1548,563007134536024095),(1549,118210252152982),(1550,76170185763930494244798588),(1551,9445818456959444811936),(1552,869283245211238424),(1553,103912238284892),(1554,210014103388219),(1555,12986944724889503997969),(1556,869283249036984348),(1557,9445872508950931742893),(1558,2271899778577775274351287710793772),(1559,9076883579334148505775),(1560,981902380337037398),(1561,1153027620096835759),(1562,115465624150917801633890342),(1563,194071185047614),(1564,1085491218207908000),(1565,117110941851805),(1566,1153027620096835647),(1567,12617996332616565071891),(1568,1134993975838253151),(1569,127554355929223),(1570,37783211944483109401493536),(1571,37783211944482007742152735),(1572,4280113052794351124512),(1573,14942340134597927993410),(1574,14610298741271156064322),(1575,954862087519248519),(1576,9445602263833278390417),(1577,959366236432547868),(1578,14020088509751603462235),(1579,287231409033736142291944603668),(1580,227057339318334),(1581,4501501003276764282912),(1582,636376747059503477259805360316),(1583,12544348966810663755801),(1584,1139527816666587289),(1585,13208337187768711651407),(1586,7674638256168252850309),(1587,135252682358959),(1588,1315111018065862660),(1589,1044934631164543109),(1590,12544240884268098854917),(1591,28253782120),(1592,194072191836261),(1593,1819512527936544812),(1594,114852565098911132446892085),(1595,139100368904345),(1596,12986944728738130567197),(1597,9002857884217955819673),(1598,9335065917328211574932),(1599,9445872513900143747292),(1600,1153027620096704671),(1601,77380144830940816776732848),(1602,1540298698834763798),(1603,4280113052794485342240),(1604,1044962120096161928),(1605,287231409033704604446813822996),(1606,1720437186975481918),(1607,14093821435703349223455),(1608,35062686128492424259174429),(1609,144815901908528505510836034757991054628353034008892111951795249158),(1610,959370086871089300),(1611,127558852591766),(1612,9003074085041173471396),(1613,2687563784453180771310811903937357165066682520),(1614,1153027619291398303),(1615,68009198611774846918328348),(1616,14093875484396838723671),(1617,468422195706847257),(1618,9445818463007429894320),(1619,1031423832416821381),(1620,107598678099293235598630948),(1621,4612122917624860639254),(1622,869299194304921649),(1623,127555161342105),(1624,12987070831176964112415),(1625,711654512695975969),(1626,12986944724889839869981),(1627,12987016787982039638033),(1628,9076870068535266394319),(1629,125906699329684),(1630,15369412756),(1631,981897982156111924),(1632,8276094665860639745236720700375072),(1633,720660063086346385),(1634,716156463458975889),(1635,106390084249006641368277023),(1636,25233784917),(1637,9445818464106941382801),(1638,1044931881714524295),(1639,12987016787982039588881),(1640,104464746012807),(1641,12986944728738600050713),(1642,127006345150630),(1643,9445818463007429755073),(1644,206715971493989),(1645,563007134200504349),(1646,1099005318040944804),(1647,4058720597062372016160),(1648,9445818463007429746864),(1649,12986944727638752878617),(1650,210014103625815),(1651,4280113050045102309444),(1652,968378385436033174),(1653,135251071516819),(1654,127558852313224),(1655,4612172460519766794272),(1656,1720443784515035223),(1657,75564874335441879278280851),(1658,138546787385368),(1659,139103590424757),(1660,108209708009455645226483718),(1661,127554490237063),(1662,15504023750),(1663,4612181467719021535264),(1664,711647912471830561),(1665,9335137998564367016093),(1666,127555161096327),(1667,981897982155882520),(1668,959366236768223379),(1669,14094852763865636397081),(1670,9297848146914723266684),(1671,1135026966690889852),(1672,96768164536453),(1673,114852565098911131373051949),(1674,9445872506202622533789),(1675,1468229559052197894),(1676,125907034923189),(1677,309521886338924840860489351197),(1678,1031423832416788613),(1679,139100368871557),(1680,8855162322339282550812),(1681,851275448470241416),(1682,135252883685551),(1683,87971199090823),(1684,262472003526792244406432153644),(1685,117110136520837),(1686,1022438075987951764),(1687,1585320401457225760),(1688,127555161235591),(1689,9445818456957498335389),(1690,1031445275242807444),(1691,262463237744553761983627837444),(1692,32154285007306824286073148460228420721737407512608),(1693,135255904018661),(1694,1044931882184147077),(1695,83572077821968),(1696,135252682432678),(1697,869283245211238428),(1698,596758434119235748101247860910),(1699,106115557138599),(1700,1099010815599329453),(1701,87971199107220),(1702,1008926177124515936),(1703,9445872508952140120269),(1704,262470492037476332790507159556),(1705,604171565363247490315808981016),(1706,5192923329947888899567644306800796),(1707,684627416904155160),(1708,8523188486857896902680),(1709,127555161342085),(1710,130857387319462),(1711,8744747577974843482260),(1712,1085493416090189988),(1713,13909394532861196697679),(1714,1022421581635739802),(1715,1540278906819698713),(1716,1108016365720846534),(1717,132506520682669),(1718,35062686128487476121280529),(1719,58337681405918568856658075),(1720,15973802213),(1721,1720443784716410942),(1722,7121289991447957995679),(1723,9445872482560572129439),(1724,35062686128491324411944977),(1725,127005405528200),(1726,262474119257666047147430658054),(1727,1044961019443912840),(1728,574473396352879371022972952712),(1729,15089828501747556081668),(1730,6641539518845151330325),(1731,556758781444875044576065691584021060034564),(1732,135252682358823),(1733,8892123365033083240584),(1734,14020088509751603191861),(1735,7707939625574704835118157600923672),(1736,8264952076524132671509),(1737,107598678058758090038738980),(1738,1720443784716410974),(1739,1044934630493593733),(1740,135252682383526),(1741,8855247886883912065045),(1742,716158662683549841),(1743,14020088509751603454037),(1744,135802303979684),(1745,810733705034899477),(1746,8412526029114077519893),(1747,344407298648360227072717044857660658319505),(1748,12751937671),(1749,8264848494286016135264),(1750,16174760113),(1751,1085469775919087752),(1752,9297816611271299563550),(1753,1013398437381013534),(1754,15369470133),(1755,12819202207),(1756,1153060607928836253),(1757,8338820114316279185510),(1758,25691629156803867679301638),(1759,1085481872694739080),(1760,1085451628272214085),(1761,84122707066913),(1762,46245249959927744595419221),(1763,76472712479359561232523328),(1764,77380587633869977779019957),(1765,40047699382332137422377658558294949921),(1766,981897982155915292),(1767,1008887687103119412),(1768,680100724646535253),(1769,6678405983748827086872),(1770,1153054011731746992),(1771,67706967030764901023612956),(1772,15503376531),(1773,106115691298988),(1774,12544348967910376710169),(1775,46246024754705687189839957),(1776,17614319690375003757757909580850020358),(1777,1153060605781082262),(1778,15503630486),(1779,15503769750),(1780,5608476799326570840088),(1781,7084364957209204359196),(1782,107603142445550652047007842),(1783,83569393983573),(1784,69288544843961199860746713224387420164),(1785,15503704242),(1786,7121244938954311188508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691014,get4 s2691014 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691014 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221c287c2a70a1d 0x5a2c7cdb51556 0x85c5bf8d11015e 0x163c19f87b513a2) (w 0xb3c4f78b9b1bea 0x57c44288751872 0x69436582290462 0x129c1d884a50d76)) (q (w 0x1adc40589a9090e 0x154c6f78d430d2a 0x35d20afc31316ee 0x4a45b6422982a2) (w 0x5440a7825b0f3a 0x26144af818103fe 0xb2c121423185d2 0x1b342fc8d2911d2))) (q (q (w 0xd5c36882831126 0x239c1e28231064a 0x1aec34a8487197a 0x225c27683b112e2) (w 0x8c6167887b0aa6 0x96c165c1ff1b41 0xbec1be837b06ae 0x1e7410e81290602)) (q (w 0xb3c11880df01e2 0x217444b887b1b66 0xec43d5815f11ca 0xc4c25384a516ee) (w 0x26a42a98def090e 0x1aec40581a512e6 0x57e34a86b71012 0x87c464868905f9)))) (q (q (q (w 0x602118c3770d62 0x173c11843138452 0x361c6f884bb07ae 0x20244b88487019a) (w 0x23142a988950f56 0x1adc405885b118e 0xc4a2c7c15f0d2a 0x234a3b5c3a30576)) (q (w 0x356c46889fb0b92 0x12ec40385ed0032 0x1bf4082812311b2 0xac410b8b5516fe) (w 0xc9454f83510da2 0x240e4f788c70d76 0x67c01580af100d 0x1dac15d82290306))) (q (q (w 0x27bc1bb89030746 0x163c25384a509da 0x22540ed8ddd10f2 0x57c46788c510b6) (w 0x154c29a8def090e 0x202c0d289731352 0x20244be89710d76 0x202015c6950d6e)) (q (w 0x5f41d184390586 0x57e11483790626 0x57c450843b1629 0x31f444843138a6a) (w 0x7fc1028313110a 0x2ff46a18cbb05d2 0x21cc6108c7c8627 0x2fc18980cb10ce))))) (q (q (q (q (w 0x1a140f989d68627 0x2c0c43d82ed1b66 0x23c406586a70bca 0x2fc18988e510ba) (w 0x10ee5ff898c8627 0x21cc2bec6fb0af9 0x2ffc49f458f90ce 0x25140918db09207)) (q (w 0x81463e88ad059e 0x275e174898503fe 0x48c33789051b61 0x85c167874905fa) (w 0xd3c51e88ad06ea 0x275e481890593ae 0x85c12d443b8876 0x2a761bc8b7f0646))) (q (q (w 0x2a7445085711169 0x1c0c05780b1180e 0x1d6424e82cf14b2 0x271a2b8c98d069e) (w 0x81440189d10162 0xddc167871d069e 0x228449f864513de 0x217c5718d888e3b)) (q (w 0x35f4053861b01f6 0x4f425d80590e26 0x10340b181b91b06 0x129c2f784e1078a) (w 0x26a44b88a190ff6 0x202440888530e62 0xa9c16188151016 0xddc55586b7116e)))) (q (q (q (w 0x244c456894912b6 0x121c24e857d1872 0x153c2a485530d2a 0x13866da82cf0b1e) (w 0x1d2468880af1b61 0xcfc51e89d1042e 0x15c438e857d09c2 0xac25883130876)) (q (w 0x1e72270cdef0aa6 0xdf417d81290246 0x242c4e78a57042e 0x16457d458f8d4e) (w 0x360c12187130f6e 0x27f41e183c5081a 0x2bc6f288e90af6 0x239c0fb80fb014e))) (q (q (w 0x12746da8a8b1542 0x153c2a48695090e 0x17be46e885d059e 0x26b43a2803b10bd) (w 0x1cc450c875b027a 0x22dc40a88090a0e 0xad4477861b0d6e 0x2bc07d8d11151a)) (q (w 0x224c17d88e9020a 0x295c141821706fa 0x76443d88410bde 0x1a5424e81a7039e) (w 0xb3c353854f0a92 0x225c46e885d0b1e 0x874668403b8aa6 0x2bc058819e83b3)))))) (q (q (q (q (q (w 0x7fc6db81d90f3a 0x141e1678a8b1542 0x4f40b780991349 0x204439887350ff6) (w 0x6e40a586b7102a 0x23bc42081a10c36 0xa9c15a82b3052a 0x41405780fb1a22)) (q (w 0x85c44982fb11d2 0xd6c1ac8a571b6e 0xec28383250bca 0x225c35382cf0b1e) (w 0x1384472885d11e2 0x1a54258849d0626 0xac2a985351bde 0x76c6bb888c8077))) (q (q (w 0x5be44a80998df6 0xec46788c511b6 0xae01585531bde 0xc0c10b87b51309) (w 0x2cbc1b180bf05f6 0x241201dcb47020a 0x22420dcc9031a86 0x4245a3429597fe)) (q (w 0x37a406581b90627 0xac6f7803b017e 0x20042d283b68077 0x2b2c35f83150d9a) (w 0x6e635d897d0dde 0x179c40085a51af9 0x10434a836f021a 0xec43ad8771051e)))) (q (q (q (w 0x12dc4be86ef0896 0x1d6c0dc848712e2 0x12dc37783b10896 0x25cc4b8897d094e) (w 0x202428284f51352 0x1adc45b8b471016 0x1a5424386bb165e 0x2dfc1098c34876f)) (q (w 0x41450c897d0bd2 0x22b435b8b471012 0x1c7461c857d12b6 0x37bc34a843b0ae2) (w 0x10ee015803b076e 0x138602b81a70279 0x1e9a283c3131bd1 0x1b8c2bd84ed0bd6))) (q (q (w 0x3794603886b116a 0x36d40fb80af10d2 0x36e46008a590e06 0x21cc353834f0df6) (w 0x141c189849d10ce 0x37bc34a84870876 0xee015803b076e 0x261221dcde110d1)) (q (w 0xbec181821706ae 0x2cbc5a38363020a 0x141e05f80cb1bd6 0x2c42b8c32304b5) (w 0x76417d879d042e 0x2a840ff8db7180e 0x163c35382cf1516 0x295c6db8a088b1f))))) (q (q (q (q (w 0x163e2c785e986b2 0x225a2f7cb47020a 0xedc47885ef0626 0xac01d885d0a0e) (w 0x12dc3b787988077 0x6944b8897d0e16 0x202408581091b06 0x1aec35b8b471016)) (q (w 0xc4e4638695090e 0x236c283c6fb1b71 0x368c06080cd0626 0x2252189c85b118a) (w 0xedc46d80991946 0x233c462885b0626 0xae6f7802b0076 0x251408c81131135))) (q (q (w 0xba44c281ff040a 0x17b464f403b859e 0x2c943688885110e 0x32f401d8325069a) (w 0x14fc2a9899b1a4e 0x1adc40589730d76 0x1bf4699403b8d2a 0x2fc01d89d68627)) (q (w 0x17be29f85531336 0x3ac00b89ef10e9 0x2ddc01d80e701ba 0x275a01dc5ef0aa6) (w 0xec29f85531336 0x1c742be8db08bdf 0x17544e882408d7f 0x1afa366c2071a32)))) (q (q (q (w 0xec2f780dd01d6 0x154c29f802b1336 0xec29f89be8077 0x8bc0a4403b8056) (w 0xddc08c8b3d0746 0x13b408c817e845f 0xc945928a3910f2 0x22544628535045e)) (q (w 0x14fc0158a0f0aa6 0xaec1bc417f8076 0x1afe57983ad0bdf 0xd4c1a189d116a9) (w 0x201a38ec6fb0d7e 0x39406d873593de 0x5fc05f8b7710f2 0x231444a871d11b6))) (q (q (w 0x154c01d88cf141e 0xa5201dc02b0a7e 0x77c6e28ddf09fe 0x2c944ac8b4882ff) (w 0x30a44cd8903165e 0x28d20bfc1e902fe 0x2a0c4478295843a 0x204c41c80170f9a)) (q (w 0x1a546e286b709fe 0x1d260ef81e7034e 0x36a43acc3751bb5 0x200c49f876f94b2) (w 0x3ac0a283b70e92 0x7a40bf80bf01ba 0x5a0a2c03b0056 0x224406e80eb0ede))))))) (q (q (q (q (q (q (w 0x13fc0828b571a96 0x5fe6e28ddf168e 0x1d2617482330745 0xc941a68b2513b1) (w 0xd8c08281490e92 0x5140bf8b2f168e 0x25123a4c02b0076 0x2ffc1678d271a1a)) (q (w 0xba410281ff130a 0xdd45948a088f33 0x1d243cc834f147a 0x200a3a4c02b028a) (w 0x5fc49f817f0ede 0x37407583b709b6 0xac0a28749017e 0x13fc6e241458076))) (q (q (w 0x23946ef88a902ff 0xac0a28b810266 0x5fc43c41458076 0x1d264628a0f03be) (w 0xec3a48dd11a95 0x8423b7c1450056 0x1e6611b823f0ba6 0x23641b18c8d11a5)) (q (w 0xf5c58f8da91bce 0x25c44be8807148e 0x202408280e501b6 0x5fc35b8b4710f2) (w 0x231434a8487119e 0xedc46d802b0e92 0x51401d876f017e 0x2d240828de282ff)))) (q (q (q (w 0x5fc38e86fb112a 0x1dbc05f83b711b6 0xec0a288c50e92 0x19bc633402b8056) (w 0x82c17783451b6e 0xee167820512be 0x51609181291005 0xac0bfc30b10cd)) (q (w 0x33438943b78a7e 0x2ac166471d8182 0xc9c38f85851002 0x1a5400f849f0ef6) (w 0x2152166c75b0d76 0x36ea193c7ef0076 0xcec4444585877e 0x16141028b4f0076))) (q (q (w 0xc9c06080cd0486 0x121c16684a10a12 0x153c2a489710d2a 0xc9a01dc3d70766) (w 0x26a401d8b770616 0x12ec1d987ab12e6 0x694243880912e2 0x1a5401586b71016)) (q (w 0x90e09481230d76 0x16342c4801d18d1 0xcee434886b0af6 0x73c0c0829b0689) (w 0xf6c01d8889029e 0x142419d871d0072 0x121c16684a109da 0x25cc4b689a91012))))) (q (q (q (q (w 0xedc2a785490a6a 0x1eac39f86bb034a 0xac35b880b0766 0xee6f28cbd0d2a) (w 0xd14193898513c5 0xf6c389829b014e 0x215443583c5039e 0x32f416783b310d2)) (q (w 0x129c5bb830b1bca 0xedc29a89a90076 0x25c425d83b30f56 0x1adc40584871012) (w 0xee12186950056 0xec42b830b0055 0x48c3f7403b8aa6 0x36dc0ec8a090487))) (q (q (w 0x242c4e78aa314ae 0xc9e16788730d4e 0x37944a88a071111 0x252450388868e93) (w 0xc9e19388568edf 0xac01d87a78616 0x1cfc19d403b8aa6 0x121c07687ab059a)) (q (w 0x15244b9896d1012 0x1adc40581a50a9e 0xcee35d86950056 0xcec06683af1be1) (w 0x32f434a86b71016 0xcee01d81051bca 0x21a4435887719f1 0xba40a889c48e7f)))) (q (q (q (w 0x73c14d83450302 0xf1465e88871146 0x1eac3a3873f1be2 0x129c5bb84ed0762) (w 0x26a4243833b116e 0x1adc4048a191016 0xedc2a985350d2a 0x4146f28cbd096a)) (q (w 0x154c01587a70076 0x21c45ea886a8077 0x17542cd8aed0afe 0x108c2158869040e) (w 0x7c389840d0786 0xb2a19dc6a70782 0xa6c6db8301068a 0x76410e8129039e))) (q (q (w 0x215c6e98855059e 0x14d45bb830b10ce 0xb2e05f85530a7e 0x8546d78b1310bd) (w 0xd1c52b8283042e 0x3ec10280251542 0xb3c1ef8713014e 0x2a3407d43b78d4e)) (q (w 0x379c10f85cf015e 0x10341db877a8787 0x1d5c3c2875b0e8a 0x17a46da43b78762) (w 0x3ec43480af0bd3 0x21de24e8019078a 0xf0c449c3db10d5 0xf5c2a78549076e)))))) (q (q (q (q (q (w 0x25c4243849d0976 0x154c42b88771432 0x4fc2f4873e8787 0xb3c1e18105096a) (w 0x154c50c885710e6 0x153c2a4875b0e8a 0x10540b1830b0762 0x10a429f88090596)) (q (w 0xec42a78549116e 0x26a424380bf094e 0xec34a86b71016 0x121c166403b8056) (w 0x1aec34a81a512e6 0xb3626d8dce8597 0x1c0558bf907bd 0x746c983de8787))) (q (q (w 0xb341e180d70002 0x25c425d813312da 0x153c3ab87850d76 0x14fc2a4813301da) (w 0x43c00080d6859b 0x128428482cd0152 0x26a440484870596 0x6942a785490aa6)) (q (w 0x1eac39687250d76 0x202c01d813301da 0x35e34a802b0d6e 0x7546a581191381) (w 0x154c29f80d716ee 0x36dc59e40d78076 0x295c10b89c10597 0x1a9c16789cf1546)))) (q (q (q (w 0x14fc06b8cf5059b 0x35e01d81330aa6 0x36da1e1cb7713b1 0x295c6d48a8b03fe) (w 0x17a61be8a08896b 0x1c9652b8293046d 0x200a25ac6a70969 0xdf425a473f89b6)) (q (w 0x27045de873f1b52 0x37407583c3096b 0x14fc06b80bf01ce 0x24d201dc03b0aa6) (w 0x2b443b140d789b6 0x2cbc08783670e52 0x300c4058b970d76 0x12dc02083b312fa))) (q (q (w 0x1adc4048971090e 0x352a1e1cb470d2a 0x1c24068873f83aa 0x12dc02083b3020a) (w 0x1adc4048971090e 0x2d1c05481330d2a 0x35e65e80d68e8b 0x1034389801f1211)) (q (w 0x1bd422580d704a6 0x26641b486630d82 0x202c4b689a90e8a 0x12dc02083b312fa) (w 0x1adc4048971090e 0xec5a380a90d2a 0x32ec3b747458056 0x25c3d5c38f064a))))) (q (q (q (q (w 0x11a433181930b1a 0x323c4cc8369029a 0x35f408787330f36 0x11043948b210eae) (w 0x69c00e856b0ac2 0x13bc6a58705093e 0x32d404d8ddf09f6 0x1cdc3ba80a90e8a)) (q (w 0x1f34405896d102a 0x4144be8c031026 0x121c25b80410766 0x1a5435b880912e2) (w 0x4cc015803b168e 0xecc34a87f88137 0xb361668bbc8e8b 0xda408687131371))) (q (q (w 0x35c1e28745059a 0x12dc02083b312fa 0x35e2148971090e 0x34e4166c265071d) (w 0x15ec37a86271602 0x1bb410a8b708e8b 0x32343a246ed86ce 0x2b42bd866d0dda)) (q (w 0x10a44b6810f11ae 0x34e43d546ed89de 0xda437a87450c4e 0x1d046be86ed191e) (w 0x15ac2b084410e52 0x377c2778d4b034e 0x129c21480d7196a 0x20543ba809b116e)))) (q (q (q (w 0x2864405896d1352 0x25f460188130f9a 0x12dc02083b3020a 0x1adc4048971090e) (w 0xac01d8b470d2a 0x142425a409b8266 0x175469840d793b2 0xa9c26d89351006)) (q (w 0xf14580832f071e 0x112c0d487131afa 0x1b0437a8a8f1372 0x2e5c4cc8369021a) (w 0x300c40a877501ae 0x12dc02083b312fa 0x1adc4048971090e 0x35e2148b470d2a))) (q (q (w 0x223c374864d1b7d 0xa7c6468a571726 0x154444893b06c6 0x379c16786a71b52) (w 0x377c448801700ea 0x13b41e080d7196a 0x37407588b7094e 0x26a404d80bf01ce)) (q (w 0x204c3e6897d1016 0x12dc1eb8b47020a 0x20244b884870076 0x15634a802b0d6e) (w 0x13d420680cd1b05 0xecc35d81a50786 0x12844048971096e 0x26a424384a70152)))))))) (q (q (q (q (q (q (q (w 0x2d1c34a86b71016 0x3366f2886a8137 0x25f44db844b0135 0x20244b88487096e) (w 0x1e9a04dc6950d6e 0x26a424384a7017e 0x35e34a86b71016 0x25b44d4857b04a5)) (q (w 0x21ac4348a8f053f 0x35c185836902ce 0x205439b8cbd1bca 0x1041d9810512fa) (w 0x1544048971096e 0x129c05480bf0942 0x1adc40589a9090e 0xec04d8b470d2a))) (q (q (w 0x281c43940d78056 0x35c65a813510aa 0x26a425380bf0136 0x2d1c40987cd1016) (w 0x25c4243803b096e 0x1a5401586b71012 0x127c3b140d780aa 0x2b42f341358152)) (q (w 0x13d46be85a50cda 0xd9c2258135116e 0x1aec59789b7034a 0xecc4be8c031016) (w 0x25c424384b70082 0x2d1c34a86b71012 0x9245f541358056 0x1d243b783d90af6)))) (q (q (q (w 0x26a434a8487197a 0x32c40489711016 0x2fc0208105181e 0x1b041ec833a82cf) (w 0xc2c4cc8873019a 0x20443fd880912fa 0x9261d986950d6e 0x92400f849f02cd)) (q (w 0x121c25b81050082 0x20245a380a912e2 0x7c38886950d6e 0xecc4be8c030152) (w 0x25c424384b70082 0x2d1c34a86b71012 0x35c09a80550056 0x1543d341678076))) (q (q (w 0x35c015803b026a 0x21dc1ad8db48493 0xf14439885710d2 0xc2c384433b8616) (w 0x121c25b80410766 0x9221b3c80912e2 0x4d41b380550676 0x1a5435b803b168e)) (q (w 0x1052124c0d70056 0xcee1ec8ae70d82 0xf1437b8c7f10d1 0x26e4646871310e2) (w 0x219c43980cd0d72 0x924185899906d2 0x1041d9810512fa 0x20244b88487096e))))) (q (q (q (q (w 0x1545a386950d6e 0x10a4276803b026a 0x35c0158167116e 0x7cc36083b68493) (w 0x237c2bd88710cda 0x7ce167893b0d4e 0x21a4438820715d9 0xc9c1ec81f313f6)) (q (w 0x2b44338873019a 0x9240018107021a 0x25f450c880b093a 0x12dc02083b3020a) (w 0x1adc4048971090e 0xf0402a8b470d2a 0x22dc214803b026a 0x1546f780d702ce))) (q (q (w 0xee185885a8007 0x1ac467e8afd1a75 0x2b626d88ce80ab 0xac01d80030a7e) (w 0xc9402640cd8006 0x25c468825d04d6 0x64c3a285fb1602 0x20fc1b48c8f0dea)) (q (w 0x6c3f4814d021e 0x1ccc39681dd003a 0x15ac43c87050eb6 0x32d427d84ef1642) (w 0x234c46781a71782 0x1d46f384db0292 0x1cdc3ba83810266 0x204c3e6896d102a)))) (q (q (q (w 0x4144be8c03118e 0x25c425b804107ae 0x129c05480bf1012 0x26a425084ed168e) (w 0x1a5424386b71016 0xac066809b11b6 0xac001803b0006 0x136c6e288ce8037)) (q (w 0x372c376404d893e 0x1c4c46c810d0bae 0x1dd440583c511be 0x300c40987cd102a) (w 0x1d1c03a81330082 0x136c4678b210e5a 0xf6450c897d0782 0x4141eb8de711a6))) (q (q (w 0x13445b88c7168e 0x20244b88487096e 0x33400d86950d6e 0x234204bc02b0006) (w 0x136c46780971926 0x234c1ec804d116e 0x1f3409980751bce 0x1041eb81051026)) (q (w 0x121c25b83c1168e 0xac35b880912e2 0x33400d80030d2a 0xe01580030076) (w 0x24fc49e899b163d 0x73c2a8401b91ca 0x33c6d18d911b0a 0x2894253402b85b6)))))) (q (q (q (q (q (w 0x34c0ea8148809b 0x1d408c804d017e 0x1a5424384db1142 0x1362a9853f0006) (w 0x224a04bc3070005 0x41409184bb1ab2 0x2a7c15882171412 0x25c42e83770ed6)) (q (w 0x368c6c28009039e 0x25c425380bf019e 0x1adc40588091352 0xb6c34a84870a0a) (w 0x1342a485530006 0x1bdc015400989da 0x94a015c0cf10e2 0x35c42d88da50af2))) (q (q (w 0x21ac358821f0b9e 0xac31f86190c36 0x21cc20a842d084a 0x1fec25380cf01a6) (w 0x202c40889a912da 0x1a5424386b7115e 0x14fc29a800305b6 0x13b42a785490aa6)) (q (w 0x21cc04c885c8057 0x134004802a8137 0xae18488668013 0x134015800919cd) (w 0x14fc0018695090e 0x13637e8b0c8013 0x3361bb86fd1455 0xddc54f8d6f033d)))) (q (q (q (w 0x41e1b18da881af 0x43e37e86f711e1 0x27bc09ac30711c9 0x7544428d4b1b56) (w 0x1adc40589a9172a 0x4640018695090e 0x14fc2a984db1142 0x217c00c83c882cf)) (q (w 0x2c449b88030c36 0x2dfc0cf8213043e 0xc1c00d88e506ee 0x1a5435b88091432) (w 0x313c1d887530ef2 0x58c45081191a96 0x64e00182db093a 0x10540c981d30269))) (q (q (w 0x152429a80030852 0x154c45083b10a9e 0x34c39f41358a7e 0x59c09a88b7017e) (w 0xc26d88a10232 0x4d600485530a7e 0x59e37e82c51501 0xe8a0c9c3090005)) (q (w 0x25ac192886b0a1e 0x59c03688711052 0x21743f7837710aa 0x6944b9853f0326) (w 0x2e5440887fb0d76 0x1a5435b880b1352 0x1fba0b3c4870006 0xf2400c81d58612))))) (q (q (q (q (w 0x12ec1eb809702ce 0x121c08281290246 0x1d4c3bc89710782 0x15242a786bb034a) (w 0x1adc40588090762 0x21720b3c0030d2a 0x35e14d885501ae 0x35a0f9c6230c81)) (q (w 0x2e5429a81670612 0x202c18384871352 0x2409a86950d6e 0x73c43d40d78006) (w 0x26a45ca80d703b6 0x1adc4058307090e 0x215a06bc6950006 0x4d42a980d70612))) (q (q (w 0x4d429f802b0006 0x207c43840d78006 0x217406a81cf009a 0x363c433885710aa) (w 0x35c18488b70e3e 0x15242a9853f05b6 0x1b2c09a80090a9e 0x26a45ca86bb12e6)) (q (w 0xc34a86b71016 0x26c4334009890e 0x219c04d885681af 0x154c29f80970326) (w 0x2b42004c009026a 0x128406280d50e16 0x136c6eb409b894e 0x1bf44e941359b52)))) (q (q (q (w 0x21c450481e5153e 0x5ac09a886710aa 0xc1c1b78d950212 0x1e0c3b681b907be) (w 0x2b4427e87570eb6 0x25cc082836309ea 0xa3c5ca86bb034a 0x25f44db844b0136)) (q (w 0x26a44b884b70082 0x26e2438695115e 0x2b2c06280d51a6d 0x26c51c84a51a26) (w 0x12dc4db8041051e 0x26a44b9897112fa 0x22bc5a3880b1012 0x121c35d8b2f0d6e))) (q (q (w 0x26e00480030d2a 0x2224474850712a1 0x173464b4135843e 0x22141838a1282cf) (w 0x1c243898a1d02d7 0x34c06a80411a96 0x129c25b80bf018a 0x26a44b8897d0f9a)) (q (w 0x202c4048813020a 0x1a5424386b7168e 0x4cc07680090006 0xc1c42e419389b6) (w 0x33c6d188730a0e 0x1adc40589a9094e 0xc16d8695090e 0x21720d2c1930136))))))) (q (q (q (q (q (q (w 0x33c6d188730a0e 0x1c4c50e41b985b6 0x31406a80410e12 0x1f3425384b7019e) (w 0x204c4d4897112fa 0x22bc5a3880b1012 0xc34a84870d6e 0x69401541cf8012)) (q (w 0x64e0018193039e 0x69658f8507111d 0x174c30186a31299 0xa5c6a741cf98fe) (w 0x178c5e18a670f1e 0x225c60f85590ab6 0x4240878db30bae 0x23c442e88ef10f6))) (q (q (w 0x36cc0878b0c8493 0x21cc448895b0212 0x350c0848854821f 0x92408781a50a0e) (w 0xc2442e410f8ac6 0x1d42124c003034b 0x96c31186c304ba 0xdd437a86f31372)) (q (w 0x92417d836306e2 0x13b4087833b026a 0x4142b184290762 0x25c425b897d168e) (w 0x121c34a86b71012 0x180c1ec843a821f 0x215c652886b021a 0x1bec16281670bae)))) (q (q (q (w 0xec4439887101ae 0x1041eb81050ac6 0x121c25b81a50612 0xdbc084886a81af) (w 0x93417d876d043e 0xa2413186c306c6 0x255432186ef0dea 0x23b46be84410896)) (q (w 0x25c08784f701ae 0x25f43fd84b70082 0x204408289711432 0x121c35b8b471012) (w 0x26c00480030d2a 0x136c0c984290762 0x87c42f886a812f 0x84411c40d78426))) (q (q (w 0x28046f3410f9ab6 0x2c7a0d2cd5b026b 0x25444a7888903be 0x27e2124cde711d2) (w 0x36a46218d3106f6 0x36c0da841d112e 0x352c4208bc301ca 0x69c240846d08ee)) (q (w 0x37042eb856b080e 0xf0447288ef10f6 0x1ee2135c07507ae 0x2c7c018889101b6) (w 0x11742b581a71a96 0x175c1208d31080e 0x2c02144c075058a 0x25bc37a825b04ba))))) (q (q (q (q (w 0x22ac1b1837106ea 0x36c3dd89ef1b52 0x223c0ef8d4b01ca 0x24f2144c4150512) (w 0x13bc49f8c29163e 0x9241ec826b0512 0xf5c21483b10782 0x277400c82108493)) (q (w 0x18d45b087131462 0xf642368217081a 0x90449b8407047e 0xb140b385d700ea) (w 0x239449e844d021a 0x29e427b893f0036 0x13b416d84870492 0x41421483b10782))) (q (q (w 0x1f4200dc04107ae 0x39406d86f5020e 0x77c6be8d4b0896 0x23a449b888909de) (w 0x24da083c3d71bce 0x23b40838a791bce 0xf5c02083070036 0x28644be87cd096e)) (q (w 0x204c08289a912e2 0x1adc5a3880b1012 0x240018695090e 0x64c21483b10136) (w 0x1be41d2401b812e 0x11742b54107858a 0x6c04b892e821b 0x34c0b58d4a8037)))) (q (q (q (w 0x22dc6e28105017e 0x2426d8003168e 0xc1c0dc40978036 0x345c476846882d7) (w 0x159c0da84410846 0x1e7c0b588670ad2 0x1040028dbd0f16 0x25f43e684a1096e)) (q (w 0x4144d489711432 0x22dc40588091026 0x2434a86b7168e 0x6c18480ed0136) (w 0xe04b84870006 0x29c2c483c50e21 0x257c6da87931286 0x1424368888b064a))) (q (q (w 0x177c12585e10bb6 0x252a002c8d5120e 0x1e4c2d481231bca 0x1c443a18019042a) (w 0x1774123824b04b2 0x286446a89070bbe 0x250c67e894a8013 0x12ec5f983d707b6)) (q (w 0x1cf4000810b03fa 0x25c412282590012 0x26418588ea8003 0x30445b800512ae) (w 0x136c4368001000e 0xd8c49c88a703b2 0x1bbc378853f0aa6 0x25b44b9866d12fa)))))) (q (q (q (q (q (w 0x121c35b880b1012 0x177c2ee85e10d2a 0xc2443640018006 0x14fc49c84db000b) (w 0x177437780030002 0x178435b880912fa 0x2a7a000c0030d2a 0x223457c80038562)) (q (w 0x1b5a004c1df000f 0x6e5ca8509066e 0x16ca04bcafd0b61 0x1f2c321409b9396) (w 0x22140658866814f 0xbec1508afc82d7 0x87c6f3813f1aba 0x21d406588568327))) (q (q (w 0x2a8c4a28a6a8373 0x9a43b34245859e 0x1ed2124c28f048f 0x13fc4d5424b9a4a) (w 0x368212cc487196a 0x1c92135c1ff1a46 0x186c3ef428985ca 0x2c08e80fa8537)) (q (w 0xb3c1254327815e 0xe9454986548497 0xd9e1f884068677 0x20a21dbc203154d) (w 0x1cc5dd43c3930e 0x257c4f4815e8793 0x18b42d8415f869a 0x15040db899c87bf)))) (q (q (q (w 0xad410c823e882b 0xad431786588433 0x31fa212ca570dbe 0x186c588442d8dee) (w 0x180c2e985968877 0x12d6308825a893f 0x15f225dcaa704b5 0x2d2c25d44f783d2)) (q (w 0x9041488a57117e 0x1d42ea84bb847a 0x78c1d14507840e 0x1ac03087b88a1f) (w 0x39c1a282e88aa3 0x12ee10384ba8ab3 0x23020f9cbe903e5 0x96a2adc8bb07f2))) (q (q (w 0xbb417482d103fe 0x280a2bec3450ac3 0x88451083eb0c96 0x16960d8899c8b13) (w 0x16922efc5f3147d 0x198c4ea45a58a82 0x21e41aa88c48bc3 0x179e20886128bc7)) (q (w 0x10922fdc1e5000d 0x1841df442588e2 0x174c25d849f00d6 0xf7a36bc20711f2) (w 0x32fa1efc25b1522 0x442376c5130a42 0xf643d94111822e 0xf8c43e41178a9e))))) (q (q (q (q (w 0xf442cc454f847e 0x166a385c5d50412 0xf44388c66f0cf6 0x72423447258412) (w 0x1ca64e583ba88d3 0x1ee2396c1cb02b9 0x335239ec1230252 0x21ea39fc21f0b3e)) (q (w 0xa9c321474381b6 0x1d2619289f48e8b 0x1aec678863b1529 0x1f1c2b384fd090e) (w 0x12943d089a912fa 0x1d8e29f84fd090e 0x1d9e0e284650ad9 0x1dae4e883991a81))) (q (q (w 0x3272233c4670acd 0x11dc32e477983a6 0x1e3e0fc89e08f17 0xf661ed83d91aa1) (w 0x35c402a82a105f5 0x1a041db479f843e 0x1e9e35186e9179a 0x1eae6d483991a61)) (q (w 0x8fa3d9c08904b5 0xb0c55547df8ed6 0x207e2e78cec8ff3 0x1afe0e98d770d7d) (w 0x1a8c2168681093d 0x5a60b68168885b 0xe920b6c5d50e49 0x21de162860b0eb2)))) (q (q (q (w 0xab405381c91505 0x1f2c2b542ad88ca 0x14ac6e347cb8c7e 0x2a042f783a69127) (w 0x76c64045ef839a 0x22be5058a789153 0x25f425c810511d9 0x1b9245bc9711432)) (q (w 0x29bc27688330a46 0xc02291c963132e 0xd0c15f48bf815e 0xddc0eb8b6f0756) (w 0x237e3158a0291af 0x224c5e186c50dc9 0x203e40786f49207 0x196a0fac07303e9))) (q (q (w 0x74c64049058c56 0x77c07382f2920f 0x188c31085e085e7 0x17864b786f50de6) (w 0x293431e8ce51af9 0x25f43e3856708c6 0x1e844d4804112e2 0x34c53c8acf132e)) (q (w 0x242629f86a1090e 0x1d4358821f0fbd 0x242627f89088fbf 0x83e1e8820f0b35) (w 0x1d64517845d1459 0x4fc17e810506c6 0x1ac410f8d5905ae 0x244e1628b1f034e))))))))) (q (q (q (q (q (q (q (q (w 0x37543168b6110ed 0xb144898867194a 0x24be15883a49227 0x335249dc0550eb2) (w 0x2a446ac875905ae 0xedc49d834313a2 0x21c42e088690afe 0x443585b91226)) (q (w 0xf2c6708ba29227 0x165c2ca86c51632 0x253616a8cd49277 0x87c11f89d1072e) (w 0x255603a85b9111a 0x8fa4acc0011226 0x2a4403a896b93a2 0x26361a98343130f))) (q (q (w 0x244c00085b912b2 0x22c4340893a92b3 0x24ee30186a31676 0x7a44448a7d126d) (w 0x22942a98a170012 0x244c24389590d7e 0x24f42e089349227 0x2c7422587fe932f)) (q (w 0x2a44d4897d0dea 0x315c3e387c50082 0x14fc4ce85691362 0x2ffa054c695090e) (w 0x8e2225cc57017e 0x81c1db89d11522 0x112a3ffc57f1a32 0x22ac44784ff0356)))) (q (q (q (w 0x2fc3b9444b890e 0x13fc0d58c570ee7 0x112c2e088a3110e 0x1a5436584870a7e) (w 0xb1461e80a88897 0x229422584ff0356 0x13dc35f8507126e 0x234c179834f1112)) (q (w 0x4076895910d6 0x2e46ac40a99226 0x64c3ac82fd0ed6 0x3372179c6b1043e) (w 0xbca225c3d10412 0x27fc2dc857f076e 0xbce00080a90df2 0x29b23efc5b90fbd))) (q (q (w 0x1ebc27686db1352 0x41405b89630302 0x1a5424380db1a96 0xeec67e49138d46) (w 0x15fc29f89130f56 0x244e0ef86a30896 0xbca4acc1050325 0xbce00080a90fbe)) (q (w 0x1f7e06d81131a95 0x25c423281b513bd 0xb0c4b188a5109a 0x57412081050232) (w 0x1eac3ef87d10412 0x234c484888903be 0x1d44a0853f0d9a 0x21ac4a78a5d126e))))) (q (q (q (q (w 0x417985b901da 0x2a605486fb0df2 0x44a5895510d9 0x244c44542f38152) (w 0x1ffc4d488d514f2 0x14fc2058943105a 0x1bec4a989390b82 0x21b424382f30df2)) (q (w 0x2a400085b91296 0x16e44a5886d131a 0x30d2054c0a90002 0x21a2179ca1912fa) (w 0x228a3ffc8711276 0x10bc32e484d9276 0x1a8c30189dd1aaa 0x315c3b988d09213))) (q (q (w 0x221c49a84ff14fa 0x7a442685531212 0xb1451b83ad034e 0x1a543658487093a) (w 0x1dce35f80010b72 0x7a44478a7d1279 0x154c46c8a170012 0x1dcc4a388ab0a0e)) (q (w 0x16e43ff86bf090e 0x1c9408046bf8002 0x2a7417f822902b2 0x274415d86c705aa) (w 0x8bc08c83771b02 0x8a6283807503a6 0x10fc590808512f1 0x2eb42b48d2f031e)))) (q (q (q (w 0x3c39b89a90f8a 0x1edc3d78971036a 0x258c428814b02ae 0x41403b89d10302) (w 0xdc12086db0c1e 0x824385815d01ca 0x1f7c3dd801907a2 0x22ac53e888f03be)) (q (w 0x14fc46c87ab0452 0x251c49e80750a0e 0x1be437d895310e2 0x16e42df85bd0d7e) (w 0x121c24e80010d2a 0xd8201bc0a901da 0x25aa0a5c1d30232 0x26f20aec075042e))) (q (q (w 0x19740d3886708ba 0x27443018b1f194a 0x16e4438886910aa 0xa7432a41818002) (w 0x5745b0422992d6 0x42dc834302bb 0xdc1aa83430302 0x2a400085bd0b7e)) (q (w 0x2d844e882288303 0x216c46c898b00ea 0xd3c1a186cb0302 0x16f42df85b9006e) (w 0x21c20c0c0a90002 0x16fc0c086f902ba 0xdc1a180010b72 0xa5c19e40378152)))))) (q (q (q (q (q (w 0x25e04b85b28153 0x87c52c875919a9 0x174449d415d859e 0x8a652c87588303) (w 0x21ba117c2c5074a 0x21dc3ae429788fe 0x366c09b813b133a 0x315a19ec133090e)) (q (w 0xeb40d388770eba 0xcf418488d9058a 0x329219ec695090e 0x236446782c510ee) (w 0x42dc833d0612 0x57452e8946867b 0xcf4000822f1b6a 0x1541ba892e845f))) (q (q (w 0x4cc0678da511a6 0xc240c988d2867b 0x186429146bf820a 0x243446986a31ae2) (w 0x1afc34a80010612 0x17042df8637067a 0x5744a0433d8002 0x17042df833d1b6a)) (q (w 0x2282117c22f0002 0x1b9c32e83770aea 0xb1443b89d3074a 0x14fc2a980010b72) (w 0x22a4455433d845e 0x14fc2a9833d127a 0x264451433d845e 0x76c4674099926a)))) (q (q (q (w 0x154c50b8309112a 0x262291c22f0a7e 0xcf42e085231b6a 0x8bc29f85530002) (w 0x85c0874099806e 0x8be27f8c56821f 0x41402b897b12c5 0x2c7c504823f034e)) (q (w 0x180c32a82a1053a 0x2a1400085b9021e 0xa5c0a288a0867b 0x1d6410b8a091ab6) (w 0xcf42a9853f021e 0x335219ec0010b72 0x356c11f80450f1a 0x1d6410b8a0911a6))) (q (q (w 0x16e418488d90b7e 0x2d844e8833d0002 0xd3c1aa834306a6 0xbf204cc0370132) (w 0xfac1dd833d85ae 0x33f4358821f06ea 0x1a8c469844b00aa 0xc2448688d90b7e)) (q (w 0x26437c80370002 0x40ae8a5c806f 0x148e01b80990df2 0x1afe4a385bf1281) (w 0xdc2918db502ba 0xd3c04c86f90002 0x22c458c4037806e 0x267427681848133))))) (q (q (q (q (w 0x239453e81b510f6 0x136c2a98105063e 0xc444b813f19aa 0x84416582d5005a) (w 0x2eec15e8dad1082 0x23a410f8ced047e 0x16e424385830b7a 0x23bc03a88c50002)) (q (w 0x242423688928a47 0x27746d682970cba 0x148c47388b10c06 0x21742dc849d11de) (w 0x35c214bc0370002 0x23a410f8cfd0a9e 0x18dc2e085bf11ce 0x16e442e8075052e))) (q (q (w 0x237a14bc0370002 0xc2414b43e387c6 0x335214bc037118a 0x8fc6d68319062e) (w 0x16e442e8075043e 0x23a42e088ef052e 0xc2401b80010b7a 0x1e6218cc037118a)) (q (w 0x299c1ae82b5042e 0x1174163865c86bb 0x1f1c0df85671082 0x29e427f89a918ae) (w 0x34c26d88e50a7e 0x180c385835d10f6 0x23142dc8695090e 0x1d418c88e7052e)))) (q (q (q (w 0xa5e01b800110ba 0x23a422588430325 0x217414b88ef0b7e 0xc6447386a30002) (w 0xdc4628309006e 0xc661e584ea852f 0x1972275c46d1209 0x13ac5e184770c12)) (q (w 0x153e36286c71b5a 0x240c05783270839 0xf8c1808aa11786 0x87c16789cf0d62) (w 0x153c6e486a7093a 0xa5c2dc85bd11d2 0x22ea193c0370002 0x2fec32d854f87ee))) (q (q (w 0xd1c1ac862d056a 0xa5c2dc832714ae 0xdc00085bd11d2 0x2fd41fe8dae864f) (w 0xd1c15a86550cba 0x165c3408b3b14ae 0x239c301820715da 0xdc00085b9064e)) (q (w 0x16c2193c2970d4e 0x2f0c12d8a910c62 0x182633c86c50d8e 0x8e2283c50710b9) (w 0x36d452b821b0152 0x239c47480a9840e 0xc9c47785c10b7e 0xdc00085b9052e))))))) (q (q (q (q (q (q (w 0x1704291885c8437 0x29f444b42978002 0x299c13a887b0596 0x1d410f88bb19da) (w 0x14fc184885d052e 0x16f447788e9089a 0x42dc84870b82 0xa5e01b88c50436)) (q (w 0x291c4b1804108cd 0x1e844d489710f8e 0x14fc34a84870942 0x195c1f98bfa8597) (w 0x299c1a4862d056a 0x13b427f86e910f6 0xf2c3bb86090596 0xedc2ca87e50782))) (q (q (w 0x16e42d0857f0b86 0x180c22686a30002 0xdc10d863711ce 0x1a041db8c068597) (w 0xee416c8cf2864f 0x28246d4889704b6 0x168c37a8363031a 0x1f1c52389630ad2)) (q (w 0x1e844d4897112fa 0x424383c10942 0xd26421853f0d2a 0xc7c53e87430179) (w 0x36dc12d879d112e 0xc0417f8217043a 0x165433d86890d0e 0x42dc84870692)))) (q (q (q (w 0x289a1a4c8430a7e 0x1ba427683490406 0x16e403a8843064e 0x113435188c50002) (w 0x239c301870b0436 0xdc14b82cb11d2 0x101c13d84348597 0x21041638481014a)) (q (w 0x315c1eb81a7037e 0x21ec06984ff159e 0x217403a82cb06ba 0x1a54243870b0612) (w 0x180c46280010b72 0x113429f829711ce 0x1e72165c0370436 0x1ac41f582a1067a))) (q (q (w 0x87c67e8d7100aa 0x23bc2df88e90896 0x239c35182cb0002 0x1e7214bc037052e) (w 0x158407580dd0b12 0xb2e42e80751176 0x1274165813309b9 0x16f447485b90962)) (q (w 0x195a165c00111ce 0x18b415a8bfb0a9e 0x295c1a386dd06b2 0x239c2de88e90596) (w 0xa5c35380010b72 0xb2e01b821b0dee 0x179405f8aa9045d 0x141c5458cbd06b6))))) (q (q (q (q (w 0x1a5424382cb040e 0x14fc01b82970d4e 0x36d2117c21b089a 0x81c2bf85970dba) (w 0x17042df88e711d2 0xa5c353822f11de 0xdc00085b90436 0x86e305825a806f)) (q (w 0x1952117c62b1971 0xf7a148c29d0522 0x326214bc6810d8e 0x9fc0be42cb8b8a) (w 0xd26237809e867b 0x316a1f9c6c70969 0x1b9a226cc570cbe 0xfce53386e507e6))) (q (q (w 0x10d2233c61d0c3d 0x1abc5a6402f805e 0x12d61678d1c886b 0x1e021f1c5cb07c5) (w 0x1a4438f45078852 0x127e351849e8a47 0x30ba107c6ab041d 0x172c117454f8d62)) (q (w 0x152e246854a845f 0xe122c4c5bf161d 0x3b438443858b76 0x171607687048b87) (w 0x132304c69d0f51 0x1a7463a404d83ca 0x187e34c8ad68c3b 0x32da315c5cf130d)))) (q (q (q (w 0x1a8c1f946318a8e 0xec61d8877a87e7 0x6a36dc3b31af9 0x176c2ef401b8d3a) (w 0xece1d983d88bbf 0x119a1ecc6f910ed 0x1a7c12944678bba 0x109637b842484a7)) (q (w 0x1b62245c69f0915 0x86430946d98d26 0x96c219840107fe 0x164c578827905a2) (w 0x1a14374868b095e 0xba4353852905da 0x1b5a294c35b01ea 0x76c5ad45938d46))) (q (q (w 0x57e0e6815e8c27 0x1b622d2c1090b49 0x1a7c12c46d78b82 0x1b6649b89411112) (w 0x1ba2382c1cb1135 0x1b1c10d470994ae 0x196a10dc6e50dce 0x203a317c46d0c5e)) (q (w 0xe2e22684a50716 0x1ba2226c3e5080d 0x56c191471f8d02 0xd2604583488e4b) (w 0x170a0fac48103e9 0x121c523896307b6 0x168c37a45c38a7e 0x1d0e3e289b112fa)))))) (q (q (q (q (q (w 0x1d7643580cb1111 0x36b43b9c217047d 0x1a9c4e7834714ae 0x1dee52b85608eef) (w 0x1e0633d868905fd 0x1e6646885bd11a5 0x1bd23d4c9c9126d 0x1a2430c830506c6)) (q (w 0xf5c08285b31406 0x25c44be8a470972 0x4d23dbc53f0d62 0xc2c42d81190e5a) (w 0x1edc3e28cb510f2 0x42dc8487119e 0x3352396c307043e 0x36b40c282d5063e))) (q (q (w 0x844018802d14ce 0x33b445d823f04da 0x15a403a887909da 0x6dc3e2885b1562) (w 0x225429f87b70616 0x42dc8487119e 0xc1c01b872d043e 0xc1c01b4185806e)) (q (w 0x9b426d803a84db 0x6160c280370e5b 0x6143efc3070f31 0x4d20c2c0370002) (w 0xc1c185885b10fe 0x16541658209006e 0x61435186030afe 0x12da165c0010b72)))) (q (q (q (w 0x168c38c47e58b46 0xd743d384ed0716 0x1a54243825910f2 0x2e7c467853f0b72) (w 0x1c2c185885b00ea 0x234c01b81850c06 0xe2e13680010596 0x30c3e289710b85)) (q (w 0x72c43c8cb501a2 0x15a2061c85b0312 0x21e2068c53f0e86 0x13b427f86e906ba) (w 0x30c44a836901a2 0xe2c05f8d4b034e 0x216c5cf8075064e 0x1a8c2dc84870616))) (q (q (w 0x234c38588cf006e 0x180c13680010596 0x30e01b872d030a 0x21aa068c6a70ef5) (w 0x281a0c2c8690b7a 0xeea136c8551ba6 0x272c1368d1f0226 0xc2c37a86191406)) (q (w 0x96425c8a6f1066 0x16e434a84870a7e 0x379408280370002 0x1ac410f82fd06c6) (w 0x347c60542cb859e 0xdc165830b10ce 0x9b2165c0c31bca 0x6e4185841509fe))))) (q (q (q (q (w 0x1241df811302d6 0x1ddc6db854f1182 0x242c5038aa301a2 0x41417e82cb017e) (w 0xb3c6f286b1043e 0x1a9c00085b9090e 0x221a024c0370186 0x61463b86d90b7a)) (q (w 0xdc34a82590616 0x1dba0b5c0010f52 0x6143ae80cb0b7a 0x281c3bb8075017e) (w 0x16e4365816b017e 0x12600080490186 0xcc07d80af16d9 0x36d465e835b14ae))) (q (q (w 0x81c24f8aed0cf6 0x30c24e80490b26 0x144c2ad8b928093 0x28b414b8dc91a0e) (w 0x1a9c2dc847f07c6 0xb3c66a86b10dee 0x124000830b043e 0x96a0b5c0370186)) (q (w 0x6e63538a57177e 0x5ac12cc30b0309 0x12426d80370002 0x5400783be82d7) (w 0x2cec212826d8026 0x127c28985210d02 0x1bdc0b58207085a 0x1afa024c0c30092)))) (q (q (q (w 0xc2c4ff40c394ba 0x4024803702d7 0xdc183890c8597 0x1612193c0010092) (w 0x347c089811d0776 0x30c2d083271bca 0xb2e16580010092 0xea193c2a100a9)) (q (w 0xd6e01b803b860e 0x87c22a887d195d 0x42dc8cfd1ae2 0x234a1aec2cb0092) (w 0xc1c1c5c8d90b7e 0x1241ad800106ba 0x16e4054435b806e 0x2a6165835b0002))) (q (q (w 0x6e410b87a305f9 0x166438886dd0dbe 0x36d41ac82cf040e 0x109603a887086bb) (w 0x10942df807510d5 0x16e401b84bb0616 0x124000835b0596 0x1b1437040378152)) (q (w 0x29e053856a8093 0x20dc1aa81bf10a9 0x69c1bb88d7074e 0x20dc1aa8b6e8153) (w 0x215c0d581b510aa 0x196a054c1a70152 0x199452342cb8c5a 0x2821adc4411826)))))))) (q (q (q (q (w 0x171c5214425857e 0x9e4108442d8afe 0x96a22ac2391ab6 0x18644dd42938526) (w 0x1f14501897112fa 0x14fc562856b07ae 0xb141ec865c893f 0x1486039896a8a27)) (q (w 0x170e01d83091189 0x1afe2bf8209157d 0x1864501859f12cd 0x19944b486ef06c6) (w 0x25c4358853f0f6e 0xeec46446d992fa 0x80467646dd877e 0x4a409186dd1b6e))) (q (q (w 0xc9e1938d708dbf 0x152424686c109c5 0x1bde26a88ca89c7 0x28d2385c0370612) (w 0x13864868b1f09c2 0xbec66a80510f19 0x33f41db86bf0eb2 0x69238cc21f0afe)) (q (w 0x13840d2c2c5020a 0x1ada270c21f121a 0x202438c84e116f6 0x232c46786d90e5e) (w 0x170c2e7870b0612 0x3212270c037043e 0x2172385c9990aa6 0x3352396c4e10076)))) (q (q (q (w 0x18641b185b70d12 0x12f44dd896907ae 0x1ac44b8897d0972 0x2dac16b87ee8b6f) (w 0x35c435f805507d6 0x173c35889ff19fa 0xbf451687588d7f 0x356424f82d708ba)) (q (w 0x1afc37c82c50152 0x219c36c880903e2 0x218c42d85cf09aa 0x1afe10f86b1006e) (w 0xdc416b89d11ab1 0x1afc08282fb0602 0x138410f86b10e5a 0x1cb6070880689c3))) (q (q (w 0xf4c00980150771 0x87c36c43d387aa 0x1b7236cc5cd07ab 0xec462472f8246) (w 0x154c0b788ce8e87 0x1cc6bd416f8a7e 0x233c541883f0586 0x4dc2db87c509aa)) (w 0x5bc10f80371196 0x23642e184e10276 0x13b8612 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,106115557105821),(2,10201423925),(3,140750441676957),(4,140750441652377),(6,954862087519273109),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,37783433354946641343717405),(17,515044718053547161499015979150),(21,123155503644725),(23,108313439338637),(26,108312969494662),(27,16979255381),(29,12080840769),(31,108209708009455645025157143),(36,9445872510601273245915),(38,132506252222621),(42,131956899356846),(47,7674638256169192398983),(72,113260906021007),(75,74357793388417197140197542),(76,77380587593330981445533873),(77,74357498236005666159640711),(83,279807698175895012607363776544),(84,77380587377115861690359832),(86,98966314942516),(97,131956832239721),(100,954848886466486293),(102,1085491218207735967),(104,139100369043604),(107,13208620941484076343320),(116,689132662241525788),(118,548888),(126,127008895303815),(129,15385147564608570695757),(131,1139543209829449916),(134,1585381974309847072),(135,8560316169884131516588),(136,9297875169613139968124),(138,689133764974657566),(139,33249297426094277419196438),(154,15503376516),(157,76473413568211156055285785),(159,15503605910),(161,959366238378950809),(162,1008893737839919200),(165,1153027619224281241),(169,1139531116677685405),(174,139103724642485),(175,869294244556415124),(179,132506654916758),(180,708130115659372115451963482134),(181,1080989265095893057),(182,16577765509),(183,9334921794987538178100),(191,123155503644737),(192,9445872508951535820988),(194,1035953268822188056),(200,36876406926329292692013078),(201,16108019862),(210,8892375605648100212759),(220,9445872497403442348204),(231,9445872508951536042180),(234,684627416702812213),(236,12751986823),(240,1153054011597529264),(247,1585320401323090000),(248,25233784885),(249,115465993126336620609208367),(250,1085463728202440849),(254,1315079681447600132),(261,99517413433477),(263,1044961022799421573),(266,161631296610310),(268,1085495065290276999),(269,77380587606848379209351342),(276,139101174489269),(279,1108018014988288207),(280,1044962120432099487),(282,2535576054278599099717986134999084),(289,5866749245605119295512),(290,1108019660899664020),(291,269902967459890680502558244892),(292,2251617368972795316747496375877660),(293,135252883775669),(294,1769972931565568044),(297,881516070503235683983752314957),(298,1135011022027219100),(299,13208337187768711503919),(300,1035953268822188097),(301,12483674284),(306,107598678058756990325727277),(307,7383678546518012172228435154403396),(309,1112488625374019720),(310,124809201172684),(312,66800826099900788803485832),(313,77380587606836832189685934),(322,13577312602188096593959),(324,76471605598141298865512584),(328,9445818463007429484711),(329,105015844151468),(330,132504104272007),(331,76473819464168312550514860),(333,34156139369264188121022502),(335,1032477055450162667136184107085),(341,152464114477142015958780054190553332850734),(342,34156213156237184156049425),(351,106115355779217),(357,77380144830941916288123055),(358,484615261968264804687519521416206908497952),(367,37782695435645196773670965),(371,115465034386579482185834583),(372,103366241058964),(377,15237519568823500128294),(381,12752044182),(385,135252682383510),(393,1085491218207907997),(396,9335151507164830122189),(403,131956899356863),(413,7748514366741540756574026067214458),(414,71635791567149200395419796),(418,103915996954781),(420,7637672709877039988872),(427,7084401004151520624668),(429,945892588104166460805685567520),(430,1139538264443093173),(431,1720443783441145927),(432,1153027619224289430),(435,574473699359187614263772512390),(444,106115691282591),(447,14094852772111974023247),(450,13245325257006199382081),(451,4612122915425703477313),(453,1080990366486569012),(456,36876406926329292692013126),(471,67),(472,32040223973969267557703684),(473,262474421489161483201370275844),(474,127004734423173),(475,1139538264443338925),(476,108311694327940),(477,109411205955716),(478,116008275722372),(479,124804368744580),(481,13614260143428863828028),(483,1459212464192790532),(484,16174596241),(489,1031444175731146949),(490,1860114204955779159),(492,1139543212782264508),(494,1468220762757849127),(495,74357830281905344559399084),(497,132506654990502),(504,1035945575865442438),(505,9445872502353861918877),(516,1513271053555212304),(517,25636462686),(518,15053020595190753755202),(520,112709740839044),(522,29319845718422571964424214),(523,113809252466820),(525,7748348669620493910163),(526,120406322233476),(527,38552277361872608387087029389998825608),(528,815235655193903188),(530,62871263900930670324727948),(534,127008962683044),(538,130857387729111),(539,77380587620358628872519861),(541,13208422761659592663110),(549,134155922612357),(550,8560226112736332939399),(551,886471457437845056170932953120),(554,8744801651408284024998),(563,279808000370424893023302664236),(564,831929559901757939104627564577),(581,6896281739058667973788143892611076),(591,574473999819255121857583775766),(593,12544222866020157857817),(596,287231408959917638049996210196),(598,73753035317191154666340501),(602,125906229338245),(605,1139538264442970248),(625,1891562427138105370),(629,9445818460808339382448),(635,1139534413736353945),(643,418872699906048006),(647,7121298999746992775313),(649,77380587593332631719649468),(656,1044941228905644177),(657,208915598770268),(660,139102516584605),(664,1135030266232471708),(665,3088737),(677,1540281106178498585),(679,1085495069049110703),(680,1134991228535906428),(684,815247201072816281),(685,135256105345199),(688,1098981675319541908),(696,75564874335436931207626906),(699,114852565098911131977089069),(702,1098977826558943380),(704,15436906723),(706,891792999561855078),(708,1657386792527913008),(711,9334917291941962104896),(713,1139543212245295257),(716,1062977070777794724),(719,1071984270166614182),(722,3579082729299630088217),(730,15973802199),(731,15238051027663786270742),(737,105565197107225),(738,15717068780757343856017412),(748,117108659953811),(751,309519165997544756919495245870),(752,34897321281830441369981017766758135176786583257119),(753,9334903780586948034588),(754,1139514621720789020),(755,72544293960483971649290372),(756,11745353878),(759,1153027620096696477),(765,140752589430941),(766,13429734148748914294828),(767,13429788193594314162220),(768,500916249433740747871160036878566971506754),(772,14020088513050473570349),(777,1085491218207907999),(778,1135039063399170237),(779,1135037413527748780),(782,14020088513050138124341),(783,14020088513050473963612),(788,13503521126143398363182),(789,1040437629278322841),(791,9445818460806728515759),(792,1585329197751197713),(793,131957436039342),(794,131407076245678),(802,8264880003536931782708),(803,633901773896676373714697683121),(822,15385134060406556999730),(862,126035128804232467466305562),(863,626467482465739107887332130838),(870,125907034873992),(874,1711436585126035516),(875,6678387956154769383516),(876,1860119152758104151),(877,32040297760945562395926534),(878,1044962116941955204),(879,8560329686729186533512),(883,1153060608667254972),(885,12618009843414641926169),(886,9335065932723052249140),(891,123707138408500),(897,76472380379406792505098386),(898,48665057206258985411313694),(899,1135013221788254238),(900,76473782561670216291885230),(901,14094852751219776282646),(902,11400650838089163833364),(903,1751958533056086060),(904,1112516666678870180),(905,1842008532686258180),(906,7748447747163028619411),(907,15385147574504980783196),(908,626467786099367271070512349236),(909,1153027620096827559),(910,15089819494548301324294),(911,9335151509363719110844),(912,14295670917),(913,3252501),(914,75565944255605904046964895),(915,1044962122311327879),(916,1107994921686679684),(917,8264830478787793682528),(918,64381941429492603098791988),(919,8560329669136463478916),(920,3547417),(921,3350811),(922,7121253947805786996788),(923,3547423),(925,3252517),(926,1134994527406293116),(927,130857454854334),(928,3252519),(929,105565197107252),(930,13577600837514064363600),(931,3350823),(932,869291495843684413),(933,1769946542883889170),(934,3910970977696532979718),(935,1819512527466643500),(936,1842030525603495980),(937,14352044320389790793794),(939,14499618272979467206722),(940,12953575596),(941,14942340130748496445506),(943,633901471333153050184327233708),(944,117658348167263),(945,37783212016542352371523604),(947,12987016787981905371153),(948,15504023767),(949,1157560357117894822),(953,127555161415816),(954,3547457),(955,9335137996362726146184),(956,1153027619291390105),(958,77380144848956866029813934),(959,3318085),(960,15235268758),(961,3252551),(963,3318087),(964,3318097),(965,9445818463007429730480),(967,17614319690372888063741565640496234533),(968,14610298737421724516418),(969,80273342496875),(970,1026900988382969956),(971,954843394345042004),(972,1035953270701236276),(974,864771401797632064),(975,131956899356822),(978,1535796200195457084),(980,1035953273654026336),(981,1157552660536303751),(982,12950091770787864870978),(984,53199193175658590463164552),(985,837764099362398351),(986,106115557138606),(988,1134987379439861884),(989,1080944183911415920),(991,114852565098911131977130029),(992,981901280825409620),(993,963850593599782998),(997,279807698323500492044639010848),(998,3514721),(999,623995531359238162279860240532),(1000,1035908187637710950),(1001,15385052987366054699085),(1002,3449189),(1003,1139543210634780829),(1004,37782769240641937435402317),(1005,309521886228302928163606331430),(1007,1035953270701236289),(1008,3481959),(1010,103367253227169749989515346),(1013,2271904730338006202848682145497134),(1014,3006791),(1015,684627416702812184),(1017,15053047628335000698926),(1020,869298092914237585),(1021,3481969),(1022,9445602264932722991264),(1024,15237560107816880586802),(1025,1008886589873487968),(1026,8892267480221696008334),(1027,810728206269186100),(1030,563007134200651836),(1035,657604719426961424),(1036,127006345101462),(1038,25569427560),(1039,15503491208),(1044,14020088513050473963580),(1045,75566940623001156840734867),(1054,8117535783463230546077),(1057,864775251229179968),(1063,9445818463007228428464),(1068,7221260810945623479514783197593604),(1071,1612349146651205670),(1072,126034796825896133218549796),(1086,131957436039345),(1094,140750441906336),(1101,711649014467035166),(1108,1153045212618522783),(1111,15827743311141397766173),(1113,1044962122311188646),(1114,9335178524913699397813),(1115,124825760307802113051385938),(1116,14429864071),(1118,8117436686676624883865),(1119,1107983376009306259),(1120,1108018014988058799),(1121,1720442134777831503),(1124,127558852821190),(1142,115465624317555935716106334),(1146,14021056788617746849869),(1148,125906229338259),(1150,15302557813),(1152,1080990366486618164),(1155,1153027620096696473),(1157,139100368830597),(1158,1080989266974941236),(1160,1135039062794535017),(1162,1080989269122424916),(1168,1139548706582134934),(1175,1153027620231151791),(1186,1107991623152009366),(1190,127006345224358),(1196,16108019735),(1198,12618036870511105556559),(1199,103366241001605),(1200,210015110283326),(1201,1540282755446382614),(1202,6383316631413488566420),(1204,210013029818430),(1205,1044941228905644168),(1206,3416421),(1207,210013029621791),(1208,3383639),(1209,3416445),(1210,309521886338924840862301519904),(1211,309521886338974382107604516896),(1214,3383679),(1215,3137917),(1216,37783211921961260960677919),(1217,118209446723734),(1218,135802303979668),(1220,2535603292889062664220725840937040),(1223,13208364209916567396422),(1224,98966314844212),(1225,3137913),(1226,9076838540034976899143),(1227,1080989269927731296),(1230,29319919527919614859411478),(1231,3137889),(1232,36876406926330942429200416),(1233,10268442708),(1235,10268442710),(1236,3416405),(1239,105563384610880),(1240,3579082729299630407712),(1241,1711436584387518493),(1242,118210252128406),(1243,210015110414430),(1245,14094852763866106617878),(1249,4612122919272450531357),(1254,57429843203460139597349006),(1255,134153036538004),(1256,12953534641),(1257,1153054008711544992),(1261,4612194981816908103728),(1264,262470492037476332793191841836),(1266,1098995419684708499),(1267,1153054008711561404),(1269,37783433336941040001228877),(1270,12751913095),(1271,12953313415),(1272,5903665252851260743816),(1273,135252682129555),(1275,287231409033704604446746714132),(1276,105015844151461),(1279,1080989265095893016),(1281,1071984270166769830),(1282,130857454854342),(1284,12752117910),(1285,3514709),(1286,9297843613625530097688),(1287,6641553030194527731764),(1288,7895931627206777421888),(1289,725165861937872960),(1290,3449209),(1291,140754468479136),(1292,3383655),(1293,210013029883966),(1295,9335052421375286984858),(1296,15503589511),(1297,131407076188334),(1298,22885073000),(1300,1044941228570157192),(1302,9445872508951737270445),(1305,1085495066498482312),(1306,132504104517768),(1307,9445872482559699689625),(1308,68726456811580),(1309,959366238379032733),(1312,1711436585663037500),(1313,1044961022799683748),(1314,74357940935341590908985522),(1316,3449175),(1317,3137879),(1319,210013231210558),(1320,1099004215777730733),(1321,623995533130310267332200071364),(1322,9298240007367881752712),(1323,139100905971886),(1324,139101174407341),(1325,309521886338924839761984585760),(1326,131956831232101),(1327,63145550647122476797166260155119534116),(1328,24093032552),(1329,1044931881580241029),(1330,76473634987712128721838227),(1332,4501442454832206561312),(1333,9076897068139441995924),(1336,139100368904339),(1337,810733703222796349),(1338,139100368904325),(1339,9224480056518695862453),(1340,12544222866021097578525),(1341,22885146728),(1342,29319919496391666742583325),(1343,102763306875732796166021140),(1344,1153027619291390109),(1345,12987016787982039646225),(1346,810733700538114069),(1347,8892402627796626964589),(1348,114852565098911131373248581),(1349,134153036538020),(1350,1044934630493560965),(1352,127006076666023),(1355,9334921779597931872280),(1356,12581242475301330190396),(1357,73752740007131645353918492),(1358,619028357250264050324376600726),(1359,106115557081245),(1360,1098981675319574661),(1361,1098977826827509908),(1362,1044931881580273797),(1364,864776896871931929),(1365,869298093987987615),(1366,102762974748764479068282900),(1367,1540284404713824326),(1368,12986944728738130296861),(1369,12987070831177568067609),(1370,1540314091997552710),(1371,135252078149695),(1372,7121298999746388861088),(1373,1878069771875614780),(1374,1855536379099578400),(1376,135256373444758),(1377,62870636653085369849487502),(1378,29319919505397767626555414),(1379,8191223651426725183630),(1380,9224480056518695886995),(1381,210013029638203),(1382,933444573054567718107344601165),(1385,1153027619626934417),(1386,563003283292282909),(1388,7822122132367738052740),(1389,16913301621),(1390,309521886338902317915691253780),(1391,37783211890433314655543316),(1392,4612068869479717904404),(1393,135802303979653),(1394,138553766846531),(1395,1720442135448969310),(1396,12544348966810663755796),(1397,105565935476894),(1398,1139543212245418148),(1399,16443228326),(1402,126035128867289459990429732),(1403,7822131103828367581207),(1404,1153027619291398301),(1407,66497856833789775383339156),(1408,33551491928950896100589612),(1410,563012082607079492),(1411,4612194981816907989030),(1412,1612350795918647366),(1413,1153054008711487648),(1418,1135024764445753439),(1419,12987070831177568526368),(1420,132504104681649),(1421,8781442908838572581009),(1423,139104395731104),(1424,123314344747336099095494722),(1425,4280113051144748154902),(1426,563007133730701341),(1427,25703645288),(1429,77378373745324965554774164),(1430,27649802344),(1431,68726456827966),(1432,27918237800),(1433,123705259376664),(1434,484602636411945350640138360852266651238436),(1435,103366240837765),(1436,1040435979675148435),(1439,1080990368634101844),(1440,1035945576267300947),(1441,135251876847751),(1442,9076843046387410083975),(1445,124807187701924),(1448,9445818464106740195504),(1449,1067447680156934276),(1452,127005539614855),(1454,954849988797194324),(1455,67102393539577835217404049),(1456,139101174472878),(1457,64986330637898063820193927),(1458,4612077878328575647773),(1459,114852565098911130903347229),(1460,1031423832416747653),(1461,135255970693295),(1462,135252078354582),(1464,13208364209916567396390),(1465,127006345150639),(1466,127006345175190),(1468,981902929958592644),(1469,15302295669),(1470,15975173134796821102623),(1471,106114013454486),(1473,35062427860559644097486873),(1474,520012606275053889263090421656877483671632),(1475,1724930340168548374),(1476,4612077876679308206102),(1477,4612077878328240087065),(1478,7121298999747663880337),(1479,1107989973884395655),(1480,12544348967910376710164),(1482,12544348966810663952413),(1483,1720443782971269151),(1484,9261364533069014925476),(1486,1720443782971244575),(1487,810732055700734004),(1488,7121289985950399848601),(1490,1044961018772521093),(1491,123314603042287727034376258),(1492,64079746868077093224218708),(1493,111225344864159682825683021),(1494,12986944727088862855199),(1495,968373436358566035),(1496,4612122919274463871008),(1497,118210453479583),(1498,1585320401255530525),(1499,1585320401255964704),(1500,287231409033736142290602426388),(1505,981897982156210240),(1506,7674638256169058181253),(1507,13577871053491706593360),(1508,11732683208822041722910),(1509,12987016787981436035104),(1511,12953444502),(1512,134152565792805),(1513,968379483134885918),(1515,107599010140684363347304516),(1516,4612154446121257369632),(1517,12987070831176964505632),(1518,1711436585461653564),(1519,76171182081789450612244640),(1520,1711436585663029340),(1521,107598678076773038438522948),(1522,14020088509750529450013),(1523,1711436585461653596),(1526,32519794234724528482963367466893020315057903927362),(1527,277330608654923736974124138512),(1528,72539681652918763341316112),(1529,13134604256868827963428),(1531,1135025313731870844),(1534,869298644079050780),(1535,139101174407316),(1536,139101174407332),(1537,210013029670971),(1538,7121258454154327588892),(1539,139105066647702),(1540,134702322122836),(1542,1044934631164846246),(1544,8892375587506359509128),(1545,14094897806459651350560),(1546,869294245563105428),(1547,1026940575633997924),(1548,563007134536024095),(1549,118210252152982),(1550,76170185763930494244798588),(1553,103912238284892),(1554,210014103388219),(1555,12986944724889503997969),(1557,9445872508950931742893),(1558,2271899778577775274351287710793772),(1560,981902380337037398),(1561,1153027620096835759),(1563,194071185047614),(1564,1085491218207908000),(1565,117110941851805),(1566,1153027620096835647),(1567,12617996332616565071891),(1568,1134993975838253151),(1569,127554355929223),(1570,37783211944483109401493536),(1571,37783211944482007742152735),(1572,4280113052794351124512),(1573,14942340134597927993410),(1574,14610298741271156064322),(1576,9445602263833278390417),(1577,959366236432547868),(1578,14020088509751603462235),(1579,287231409033736142291944603668),(1580,227057339318334),(1581,4501501003276764282912),(1582,636376747059503477259805360316),(1583,12544348966810663755801),(1584,1139527816666587289),(1585,13208337187768711651407),(1586,7674638256168252850309),(1589,1044934631164543109),(1590,12544240884268098854917),(1591,28253782120),(1592,194072191836261),(1593,1819512527936544812),(1595,139100368904345),(1596,12986944728738130567197),(1597,9002857884217955819673),(1599,9445872513900143747292),(1601,77380144830940816776732848),(1603,4280113052794485342240),(1604,1044962120096161928),(1605,287231409033704604446813822996),(1606,1720437186975481918),(1608,35062686128492424259174429),(1610,959370086871089300),(1613,2687563784453180771310811903937357165066682520),(1614,1153027619291398303),(1616,14093875484396838723671),(1618,9445818463007429894320),(1619,1031423832416821381),(1620,107598678099293235598630948),(1621,4612122917624860639254),(1622,869299194304921649),(1623,127555161342105),(1624,12987070831176964112415),(1625,711654512695975969),(1626,12986944724889839869981),(1627,12987016787982039638033),(1630,15369412756),(1631,981897982156111924),(1632,8276094665860639745236720700375072),(1633,720660063086346385),(1634,716156463458975889),(1635,106390084249006641368277023),(1636,25233784917),(1637,9445818464106941382801),(1638,1044931881714524295),(1639,12987016787982039588881),(1640,104464746012807),(1641,12986944728738600050713),(1642,127006345150630),(1643,9445818463007429755073),(1644,206715971493989),(1645,563007134200504349),(1647,4058720597062372016160),(1649,12986944727638752878617),(1650,210014103625815),(1652,968378385436033174),(1653,135251071516819),(1654,127558852313224),(1655,4612172460519766794272),(1656,1720443784515035223),(1657,75564874335441879278280851),(1659,139103590424757),(1661,127554490237063),(1662,15504023750),(1663,4612181467719021535264),(1664,711647912471830561),(1665,9335137998564367016093),(1666,127555161096327),(1667,981897982155882520),(1668,959366236768223379),(1669,14094852763865636397081),(1671,1135026966690889852),(1672,96768164536453),(1674,9445872506202622533789),(1675,1468229559052197894),(1676,125907034923189),(1677,309521886338924840860489351197),(1679,139100368871557),(1680,8855162322339282550812),(1682,135252883685551),(1683,87971199090823),(1684,262472003526792244406432153644),(1685,117110136520837),(1686,1022438075987951764),(1687,1585320401457225760),(1688,127555161235591),(1690,1031445275242807444),(1691,262463237744553761983627837444),(1694,1044931882184147077),(1695,83572077821968),(1698,596758434119235748101247860910),(1699,106115557138599),(1700,1099010815599329453),(1701,87971199107220),(1702,1008926177124515936),(1705,604171565363247490315808981016),(1707,684627416904155160),(1708,8523188486857896902680),(1709,127555161342085),(1711,8744747577974843482260),(1712,1085493416090189988),(1713,13909394532861196697679),(1714,1022421581635739802),(1715,1540278906819698713),(1716,1108016365720846534),(1717,132506520682669),(1718,35062686128487476121280529),(1720,15973802213),(1721,1720443784716410942),(1724,35062686128491324411944977),(1727,1044961019443912840),(1733,8892123365033083240584),(1734,14020088509751603191861),(1737,107598678058758090038738980),(1738,1720443784716410974),(1739,1044934630493593733),(1740,135252682383526),(1742,716158662683549841),(1743,14020088509751603454037),(1744,135802303979684),(1745,810733705034899477),(1747,344407298648360227072717044857660658319505),(1748,12751937671),(1749,8264848494286016135264),(1750,16174760113),(1754,15369470133),(1755,12819202207),(1759,1085481872694739080),(1761,84122707066913),(1766,981897982155915292),(1767,1008887687103119412),(1769,6678405983748827086872),(1770,1153054011731746992),(1772,15503376531),(1774,12544348967910376710169),(1778,15503630486),(1782,107603142445550652047007842),(1785,15503704242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691014 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6432e87c50219 0x1c640d388cf08aa 0xb140b78a1709aa 0xdc465821f0b9a) (w 0xc242e1813b0df2 0x145c2928cbe821b 0x5be24684b88277 0xec42e89590d7d)) (q (w 0x69435f44e1821a 0xec2e6821f10ba 0x12da0d2c4e1021a 0x44c6ec44e1932a) (w 0x25a427086f48b87 0x1afe043809e89c3 0x206238cc7510fe5 0x1d451a475d8eb2))) (q (q (w 0x1dee0e98b1e8edf 0x85c0f58073047d 0x1e8e1e481ea8f1b 0x1e9e24286691669) (w 0xf4a3dbc1ff05d5 0x73e63f81cf0d8a 0x1e9a1e9c6c518fd 0x2d8410d47a78cc2)) (q (w 0xc2418588c48437 0x3e23ffc85d0fe7 0x85c5b040f9815e 0x196631a8658901f) (w 0x215240ccc2b0371 0x21362b48ce30356 0x13aa428cd2f0db5 0x9ec01144eb8b96)))) (q (q (q (w 0x26bc42e40a18142 0xafc046802284f7 0x2361a9834316c2 0xd4e42a81bf106d) (w 0x2b9a2f1c5e50bc5 0x2dfa437cc8d1792 0x199445b48778232 0x1f34541487f95ce)) (q (w 0x236463088709127 0x22ee1138cd49163 0x2c2445b84b31375 0x25f450c89710c36) (w 0x25c41ad856a8967 0x204c3e6880912fa 0x3234145886e86b7 0x18a2437c97d05e6))) (q (q (w 0x15a2314c6ef051e 0x248245bc53709e6 0x235e1678679171e 0x1dda46fc36d0de9) (w 0x464662490381de 0x335a482c83910ea 0x1a5c65f49098df2 0x13b428b85251892)) (q (w 0x195422e8453039e 0x174c37c82c51212 0x28b408741cf8c06 0x1be416285d70436) (w 0x21c210dc6a5039e 0x13b410d852590fe 0x1f342b5856908ba 0x2024409886b12fa))))) (q (q (q (q (w 0x14fc16d81f1034a 0x22c2484c4d910ba 0x11440484b3146a 0x87434982fb0d6e) (w 0x21ac6da87ef10d2 0xd3c114872101c6 0x14fc42d8a9702ba 0x1492458c4d910ba)) (q (w 0x69c435897d163e 0x7c448481a51012 0x217429f88b105b6 0xf3c203452589b2) (w 0xc1c29248b18baa 0x12ee2ea84ba9213 0x87406880e30fdd 0x244e39082fb1412))) (q (q (w 0x1c2c42b81d90485 0x25c43908913020a 0xcbc1c7424392fa 0x15ac69782ab1602) (w 0x205440987750f9a 0x197c4ae86270d6e 0x1bcc52789690dea 0x25f4601824306c6)) (q (w 0x149443680ed12e2 0x242442d852910aa 0xf3c576424389b2 0x1adc3498869040e) (w 0x242442d82431012 0x1bca121c4d910e2 0x1adc32f8661170e 0x20240828363065f)))) (q (q (q (w 0x1b646f2821f19aa 0xb3c438824310d6 0x90e26c890910b6 0x21a434984b31659) (w 0xab441b80730976 0x1a4c35b42ad8c36 0x21a4259c809071f 0x335408283270b6e)) (q (w 0xab44358de5043e 0x216c16782430c6e 0x14fc29284d91212 0x136401d85248487) (w 0x90c0e088550a52 0xc24121c4d90a4a 0x1174276821a855b 0x204c3e6856b0ad2))) (q (q (w 0x73e0e78b7b0d6e 0x22c210dc97d10fd 0x2dec039839107ae 0x117441f865f0cc2) (w 0x20242b58a830d6e 0x73c46c821b0f8a 0x234a0e7c2ad118a 0x73c26c81a5055a)) (q (w 0x18c03687ba839f 0x90c18581ce855b 0xf5c2d641cf8a7e 0xd3c11481068723) (w 0x4242c788968a4b 0x31c09e458f820a 0x12f411f83b300ae 0x123c39889710bae)))))) (q (q (q (q (q (w 0x1adc59188151012 0x239c1038d60818f 0x36b410b80c70d26 0x14942c7834714ae) (w 0x1b1c32786e88b5b 0x31c15a8dad04e6 0x239c3ce8693043a 0x16b44e78db501c6)) (q (w 0x149443d8bb50b1e 0x14a439082430d4a 0x15a42768d2f039e 0x202c2f58860818f) (w 0x15ec46b86b70dd2 0x7dc4a387bb0d26 0x8a46008db501c6 0x23bc1a78bff14b2))) (q (q (w 0x1a942b484ed018e 0x251a063c1cf0e42 0x163c1a785251b6a 0x1adc33086930972) (w 0x1f143e48971142a 0x31e0e78243018e 0x9ce35b821b1011 0x9cc32f86610321)) (q (w 0x1ba410e85e68323 0x644082892105f6 0x29641148db501c6 0x18dc352834f17fe) (w 0x15a427681cf0e42 0x1adc34988e68323 0x86c03988090976 0x15ac23281911082)))) (q (q (q (w 0x1f122d6c1cf018e 0x31e06385ad0436 0x20cc4a987cd0321 0x31c475840b0a4a) (w 0x31e121830b039e 0x31a0c8c5d51485 0x14944a740c78a7e 0x4142c78de50b5b)) (q (w 0x16b62d688e88b1f 0xd8c2db8809065d 0x163c2d6821f19aa 0x73c16780c70486) (w 0x12f42a58850865f 0xd6c08489710f9a 0x1adc45288091026 0x1f44349803913de))) (q (q (w 0x2ffc6da80e31282 0x90c4a588e9069e 0x31e0e780c70e42 0xc9c2db84b311cd) (w 0x87c0ae810519aa 0xcbc31b80c71bca 0x90c18581cf059e 0xc242f140c78a7e)) (q (w 0x22543fc883e839f 0x69c3f981cf0612 0x7140d881bb038e 0x314a0e7c243018e) (w 0x273c554887513de 0x6c40e785e50a52 0x90c06381c70376 0xa4451a40c78d4a))))) (q (q (q (q (w 0x21ac2df8870839f 0x23a42de88e68487 0xcbe26c82428523 0x61429283090f31) (w 0xd6e26c80c70522 0x1d6417e880f0301 0x1f9467244b38df2 0x12cc3ff454b891a)) (q (w 0xd742ca867b0d12 0xd6c30183cf1ad6 0x31c2dc86a509b2 0x206415a82ca86b7) (w 0x2b242008d2c8597 0x288411f813101c6 0x12ce6f2821f0d62 0x12cc15a864f0e11))) (q (q (w 0x14943528aeb052e 0x1ac410f82cf05fa 0x12cc094872e8967 0x11742b484ed0596) (w 0x14fc1ea849f0f8a 0x21ec42e81050376 0x1c8429485251bca 0x16e425884d9034a)) (q (w 0xb2e1ad821f018e 0x1d448180c70fbe 0x31c12c80c70b72 0x136401d42598596) (w 0x85c11c435b8596 0xd1c52b8dad093f 0x9641ad82071b6a 0x191a12cc0c70b72)))) (q (q (q (w 0x1ddc14482970c96 0x1145758a03047e 0x1ac436e812900a2 0x87c1678cd51bca) (w 0x38c2ad80d0852f 0x1c8435886a5052e 0xe0406385b906b6 0x23a212cc2590596)) (q (w 0xe2a14bc8ef0b7e 0xcbc1e7835d0612 0x96406385b90186 0x25ac1b8894c8597) (w 0xd1e26c89fe865f 0x57447785c111cd 0xb2c1a38133021a 0x5aa1a3c259018e))) (q (q (w 0x964063834709b2 0x136410381a4818f 0x31e16580c7085a 0x5ae06384d910cd) (w 0xc24467425989aa 0x96447285250597 0xb2a1a3c4d5018e 0x22845bf81450e42)) (q (w 0x186c5b88d0b0426 0x20244b88a1912fa 0x24d449e86930d6e 0xd1c0618259018e) (w 0x135447242cb89aa 0x1fba165c0c70596 0xf6c25e434781ee 0x123c61f410b8216))))))) (q (q (q (q (q (q (w 0xb2c185825886b7 0x233c10386448597 0xc2c06386cb0612 0x966165825909aa) (w 0x96449b84d710d5 0x30cc12d42cb818e 0x1a1436387b713a2 0xc24469834f116a)) (q (w 0x24dc28e86a50df6 0xd761658259018e 0x9641ae830b11d1 0x57408642598596) (w 0x964472816b0266 0x1cac6f2410d818e 0x219c4678d1f0b86 0x31c086830b060e))) (q (q (w 0x3662063c4d504b2 0x1d52086c21f0d62 0x72441c415d8e1e 0x286c2f0416b8382) (w 0xacc3d8823684b3 0x77403b82050ab2 0x173c2d941dd80de 0x175c69e42b387ce)) (q (w 0x3dc5b442cb80da 0xf6e267892c86bb 0x87c0938d5b0f25 0x254c4a582c5027e) (w 0x1adc2dc85c10b7a 0x102c349882f142a 0x229c6da85471286 0x23ac45c8bb30496)))) (q (q (q (w 0x24b416786b30616 0x2352216c93910da 0x134c1ed842d000a 0xcdc4ba4005925a) (w 0x110c33484b687b7 0xa643fe442d98c6 0x14a618588e08967 0x156e47080c711c5)) (q (w 0x21922c7c3091195 0x6bc41d45ad8612 0x6b442041af8386 0xc120d6c1af112e) (w 0xdc466405380a6 0xdc3cb41af9196 0x31c46541c3818e 0x179637d8a168bc3))) (q (q (w 0x149452c84371289 0x1c0c05782cf069e 0x79437d8bff086f 0x17822f2c4d50bca) (w 0x218c2f285e18612 0x33dc2f045e589aa 0x17862f284d510c6 0x17962f088cd0b5a)) (q (w 0x2964114892f0371 0x147437d85e5069e 0x49c4a241b98992 0x163c1678a590e06) (w 0x245c43186b30bf6 0x6e637d85e10372 0xe4e1c98a0916c1 0x10de5ff8cf7086d))))) (q (q (q (q (w 0x17ec21b85ad1199 0x6e401b86fb093a 0xd5404641b9899e 0x6e626d81b8811b) (w 0x10de61880370f81 0x147634a86971195 0x163e1e785d50b31 0x26d22f0c071107d)) (q (w 0xd0c67945e586ee 0x49c05e45e78d8e 0x5a05ec49905ae 0x13f42818797107a) (w 0x4471464589da 0x192e2318baa8c8f 0x2952066c1db0199 0x1ac36e40298052))) (q (q (w 0x170c10f823d1886 0xdc06389188c9f 0x15863da85608cc3 0x6be46680c7035d) (w 0x2ab22abc7ad0aad 0x11244f046858d2a 0x1b1e40684a48d4b 0xaba381cb27136d)) (q (w 0x197c637415d82ba 0xabe2b48c5b0f92 0xf762d483dd0b4d 0x365232fc4f118a9) (w 0xf0c32047098a6a 0x17b42dd861b0d76 0x1b1e34a86c68787 0x1f42385c6af0565)))) (q (q (q (w 0xc2c3f7472b8d5e 0x1d562698d068e5f 0x1bd43e886191ad1 0x1dde1dd83bf191a) (w 0x105c208830b0ea9 0x1acc2634755883a 0x16bc14e86328f27 0x134c0ea45af8b66)) (q (w 0x16cc6cc88068b67 0x18ce1b186b3043e 0x132c3cb85bf1991 0x1ae4573882f142a) (w 0xb3c44d868d0a8e 0x2f0c1de83bf1766 0x18cc3e886b30eaa 0x104420b84cf1a9a))) (q (q (w 0x1c5c40547ad883a 0x30c35b84fd0d76 0x1aac3cb87b90f2a 0x1eb434786ad0d4e) (w 0x107431b84cf1a9a 0x18ce3198411082e 0x16ce31985b3100d 0x1e44319c78307b9)) (q (w 0x1c5e0448a9e8d1f 0xe9e1d389f90759 0x1abc2d785b91471 0x206c4be8d730fa2) (w 0xeec1df86370da6 0x1a4435d85b3082e 0x353426487968f5b 0x5c3d686450a12)))))) (q (q (q (q (q (w 0xc941a7834d0f72 0x105c3aa8bc30772 0x305a264c411083a 0x18dc2dc85c114a6) (w 0x19143558c168c8b 0x1abc6b446458b82 0x1bc46b986190fa2 0x191435b880912fa)) (q (w 0xefc3dc86bb0d22 0x107420b83bb0772 0x2f0a3d6c5b30822 0x107420b87550372) (w 0x29da3d8c7ad0822 0x323435c87d10d5e 0x1a9c1de83bf0de6 0x226a3d6c5b30f5a))) (q (q (w 0x2f0c3d685471766 0x105c3d88d4d0eaa 0x1f423aac41d0822 0x18dc2dc85bf0b5e) (w 0x1eb620b83bb077e 0x1eb41c78db5182d 0x105c20884c90d66 0x1d544178a15083a)) (q (w 0x16fc39587ac8993 0x1adc4c987768e57 0x1acc09084c70a6a 0x201c34b83091a0e) (w 0x10742d9872b0992 0xef420884170776 0x1cae1258db48993 0x7523aac309100e)))) (q (q (q (w 0x16fc2c2477789b2 0x30c43cb83bb0002 0x104420e84c90eee 0x314c2574585882e) (w 0x1dde35684ed0a06 0x17b457a8bd10da9 0x18dc52987ad8f2a 0x1ddc40589730d5a)) (q (w 0x1e5c26a8d4d077a 0x201c32286b70002 0x1a441df83b90b0a 0x132461881c30f72) (w 0x1ec62088417083a 0x1ddc3d885d50f59 0x1adc6a6880b12e6 0x1ee434883bd09aa))) (q (q (w 0x191400087970d5a 0x30c41df83b90386 0x107420884170992 0x2bfa0e1c585100e) (w 0x13266af859d04ea 0xcac19c81f313c1 0x2d0a2c2c50b09f2 0x1b422cec6770cde)) (q (w 0x19163a885df0672 0x148c6b185851051 0x202c4b985ed0d76 0x20443fd880912fa) (w 0x2fc64588828b0b 0x34c23a8c2ed18f6 0x1d4418b8dad0bae 0x36dc3b0889f036e))))) (q (q (q (q (w 0x36a4180836304d6 0x4742ce821d00c2 0x167648b8927059e 0x5cc3e68ab11105) (w 0x19f435b87151026 0x24ac6a58a6b0b7a 0x8143e185c30226 0x249c16789cf05de)) (q (w 0x32f449489170d2a 0x25844cf8cc682e7 0x6dc0b986a71266 0xe043b0889f06d2) (w 0xc2c4328307119a 0x336a0b9c917124e 0x24cc2de888309fa 0x352c068892b0396))) (q (q (w 0x5cc08c85e91bca 0xc2c4328cbd1252 0x245c4938307119a 0x37407587c281a3) (w 0x2334185886501a2 0x25f464640d1860e 0x36dc35b87611012 0x24c4495826b0b7e)) (q (w 0x16746f2830106c6 0x47410e80611b52 0xc1c46682cf01a2 0x1a54493830b10ca) (w 0xc2c43284d9122e 0x5ce0778c9481a3 0x34418584db10c9 0x19402e87c281a3)))) (q (q (q (w 0x18403587c284d7 0x199c3358adc8b3b 0xb8e34d870d05c6 0x96a333c5010ad9) (w 0x2f62335c94505aa 0x1bf44f3470d8ec2 0x1eb62bf88b28ea3 0x37ca364c6c90e49)) (q (w 0x1c9610f896b05aa 0x2de05780b702f9 0x1b520b0c4e902c1 0xba2fac3390bea) (w 0xb1411c402f84ee 0x18561a786148f63 0x213a3c5c60d0f15 0x14fc62247df8c0a))) (q (q (w 0x2de41f0800e8ff3 0x201c5328a908ffb 0x1c9c35783b70566 0xe2c351857f0896) (w 0x32fa159c5b9121a 0x112e2728451085e 0x32fa228c97f1ae5 0x24a239c47d08e6)) (q (w 0xa8412d447d8546 0x31343608ae68543 0x13963c287830eae 0x1a3e5e5844f0d1d) (w 0x11c6238847b197d 0x11ee0978127100d 0x197432d827d0541 0xeb423f82a1862e)))))))) (q (q (q (q (q (q (q (w 0x1bda406c2c50756 0x2034407c38b0002 0x23641c58272901b 0x6bc46d869111a6) (w 0x5a240cc5530962 0x1b443678325187a 0x20d4416873712e6 0x37542f58619136e)) (q (w 0x42440c82c503c2 0x216c43c88950aa6 0x20340f481e503b6 0x6bc46d86910d76) (w 0xaec10841698962 0x5a437e880e83b7 0x194c15c863482d3 0x162412f8ca88da3))) (q (q (w 0x298a406c6930be2 0x10cc014480f8586 0xa610485970b36 0x2c6a40cc4c10bc9) (w 0x315a41cca9f044a 0x20ee27e869b090e 0x368c4bb866518ad 0x20f634d88790a06)) (q (w 0xf72368c6d10cb9 0x18b43af44e589ca 0x214623b8c82909f 0x26615c8b610131) (w 0x1d4c62584610acd 0x11862fe87e70fd2 0x10722fec6510481 0xb1410f81271ab6)))) (q (q (q (w 0x4b43c947e98fe6 0x11f622d847c8f27 0x218646680011195 0x216a43fc4d109ae) (w 0x235e0e288b589a6 0x13b462484cb0a39 0xacc41f88d7035e 0x11ac236846f119e)) (q (w 0x131a481c1af08ba 0x1acc090890987ea 0x32fc27381af0896 0x1e62489c903085e) (w 0x6ec624492f8412 0x7ac1fa87929277 0xacc24087f3163e 0x21e4489885b1276))) (q (q (w 0x146c273851d119e 0x240c65f813b0dda 0x112c276845d035e 0x7340cf413b885e) (w 0x49c20e46ed825a 0x16641048909025e 0x17ac2c386b311a2 0x199424386cf119a)) (q (w 0x112c25484a50782 0x14b427385b90d22 0x1f1c4b989a9085e 0x232c22e84ed0ada) (w 0x12a609d88db119e 0x16e448687e90f31 0x1b412047e9825e 0x8244078483058a))))) (q (q (q (q (w 0x2424097841d0fd2 0x16e422586b3017a 0x14b427384e90832 0x216c3f9813b085e) (w 0x233429f896289cf 0x12a405f813709ce 0x11742b687c512e2 0x216c46588cf09da)) (q (w 0xe8c38b81a0826f 0x2254254c2c306ee 0x20fc0e388c50362 0x4dc0d3885b038a) (w 0x14c4217852d09d2 0x4de467813b0896 0x258c00f80410b89 0x25c425284a1096e))) (q (q (w 0x159c3e387c51352 0x2332273c4870a7e 0x117427385c589a6 0x4ec46d869109da) (w 0x4dc0998163119e 0x15bc465813b0a62 0x14442358cbe826f 0x1f122b7c137085e)) (q (w 0x15fc529471787aa 0x16e448683cf0d52 0x6fc38b856c8fd3 0x13b428c8879107e) (w 0x15bc3f48481119e 0x16e409b84cb119a 0x1c5e22e842f0276 0x165456281050f01)))) (q (q (q (w 0x148c67885eb0b46 0x35ac2dc87590a7e 0x1f144be87c712e6 0x233c35483cf0ada) (w 0xea481c4cb119a 0x240c46289099322 0xe2c240883f037e 0x21e438b88d30f32)) (q (w 0x1274276845d0a32 0x15bc467813b11b6 0x1fa41c5456f826e 0x4dc2b78cbf08da) (w 0x7ba09bc13b085e 0x15be35b88130f9a 0x32fc2358717919e 0x1a4421784ed08ba))) (q (q (w 0x233409b813b11b6 0x144438b47e98996 0x117426588cd0fd2 0x236c09b869109da) (w 0x13a425447178276 0x120c29881e30896 0x133c09d852d0832 0x1c5c4658001119a)) (q (w 0x2342254c42f026e 0x14c62b68c710ed2 0x71c44a84a91189 0x134c42d85310362) (w 0x446684cf119e 0x13b422e87171196 0x236409b813b11b6 0x3122298c47f0953)))))) (q (q (q (q (q (w 0x1174240883f11ae 0x12a409b869109da 0x4ec46d8531119e 0x12a42b788cc8953) (w 0x4dc34884ed08ba 0x4ec46d8531119e 0x35cc1b186ec8953 0x22542378cbf09d2)) (q (w 0x6ec0d8883f10f2 0x117462487f30ece 0x216c217844b09da 0x1f34404897d09a6) (w 0x4dc46c86b71026 0x234c09d88db0d22 0xa9c1d6444b8952 0x23142f984670c86))) (q (q (w 0x19941928a730d9e 0x2f942fa84a50d8e 0x145446588791b46 0x11ac65f84df0a22) (w 0x112c46785730aea 0x20444d489730ff6 0x231c46c86b71016 0x1a4421784ed08ba)) (q (w 0x234c09b813b11b6 0x233a217c4d30952 0x120423f883f1af2 0x1174269885b085e) (w 0x4ec46d869109da 0x1e4c44a442f826e 0x119e28884708897 0x17cc32182a91a51)))) (q (q (q (w 0x24045f2883f15ce 0x119c43c847311b2 0x7bc467851f0a22 0x1f343fd852304d2) (w 0x204c408897312fa 0x28e435b880b1012 0x233400088cb0d76 0x4dc25488d3085e)) (q (w 0x231c09d88db0d22 0x4de276845d11aa 0x60209dca7b0d8d 0x6ba0c0c6f916c2) (w 0x34543d142a989a6 0xf64464821f0462 0xb145b083ad099e 0xaa442d87f30df2))) (q (q (w 0x1e6435783e71182 0x8c60d782b30b72 0x18bc09b83d3197d 0x2640c088510cba) (w 0x8c430185b90df2 0xea118c1af0566 0x8c446282b389a6 0x157c65f4231835e)) (q (w 0x133c46743d38aba 0x262233c1af085f 0xaa401d40998df2 0x26604c88c508e3) (w 0x1221d8c01f0761 0x19743178cbf026e 0x231437c818110a2 0x180c2e8809908e2))))) (q (q (q (q (w 0xf4c5af40498d46 0x6ec44a885b0236 0x120c27f8c490356 0xe542f186fb119e) (w 0x1ba437083a116c2 0x6bc20c84130d8a 0x26609b845d118a 0x20443fd89010c01)) (q (w 0x312435b84fb09de 0x10d441f88cf11ae 0x10fc229846f08d6 0x160c11888c7197e) (w 0x232c22e804911b2 0x1b2c0d784cb0a3a 0x1ba46b685e28237 0x11e434088cf107e))) (q (q (w 0x26408d831908ea 0x117402486a30462 0x4dc265851d1196 0x10d44804099835e) (w 0x1fec5c281818c32 0x1adc404881112fa 0x178c0a988950a8e 0x1474351823110f2)) (q (w 0x12446c81af0996 0x31240dd88b48743 0x13fc11881af0827 0x132c28e88cb0742) (w 0x46c2178435835e 0x117409b80990862 0x133c0d74099835e 0x2f2c5db86008237)))) (q (q (q (w 0x8c4463846511ae 0x1240c088d90b06 0xd209bc6cb035e 0x16542cb81250256) (w 0x19e43408683098e 0x32b2218c6a30dd2 0x17ac308864106f2 0xf4c0eb808d0862)) (q (w 0x1adc40887fb035e 0x11ae3b488d288a7 0x151c37786630d1e 0x231c5db8453112a) (w 0x25f450c84b111aa 0x4dc41f81811012 0x1f3440887fb087e 0x12446c86b71026))) (q (q (w 0x46c467851d0462 0x6bc26588cb118a 0x4ac2d944538132 0x68c37a8c65024a) (w 0x19041bc8565054e 0x10c42f586110c7e 0x23444a83d30116 0x216c22981a70362)) (q (w 0x60409b883f09a6 0x26465f87fd087e 0x204c3e6880912fa 0x236435b88110ff6) (w 0x232c08d88cf0092 0x6bc265851d0462 0x84c290408d918a 0xd0c30d85a900fe))))))) (q (q (q (q (q (q (w 0x1ba4469820306aa 0x15e42bf8599005a 0xc641e5843d0d02 0x1adc4048a190c1e) (w 0x1474118804911b2 0x1fe35181af0996 0x4962a381ab055d 0xadc0eb80890141)) (q (w 0x6ac2a38ab08143 0x2d842f180a1112a 0x1adc40987cd06aa 0x132c28e82311196) (w 0x11aa050c8c5035e 0x151c377866307ba 0x23543ab87850962 0x56c3d942b7918e))) (q (q (w 0x54c0eb8a1f0046 0xa9c15b889507a6 0x10d4320846308be 0x1ba42f586110302) (w 0x20244be8a190142 0x236435b88110ff6 0x132c28e82310092 0x125c26f86a3118a)) (q (w 0xe82011c6c5035e 0x8c41f84651ada 0x46c467807f011a 0x6bc26588cb0a3a) (w 0x231402488d90462 0x8c420940238132 0x146c43c81af09da 0x1fe01185170a3a)))) (q (q (q (w 0x23634283b10941 0x1abc1f3857f0b5d 0x12c40c083dd11a6 0x10640248231035e) (w 0x235426f87570f0a 0x28640468669118e 0x2024231845f1352 0x147435b807f1016)) (q (w 0x146c28b88791196 0x160c11888d509be 0x12446c802309da 0x25f427288d280ff) (w 0x20242bc857f1432 0x1a5429786b70632 0x12c446a88c7093a 0x6042b186a30462))) (q (q (w 0x236422f8463035e 0x8c40b184130092 0x132c465851d09da 0xde40d0408d835e) (w 0x1cc04f817700f2 0xaba050c1e30116 0x28444a85470362 0x4dc41f84d310b6)) (q (w 0x21e42958cbf087e 0x1f340c084ed011a 0x1adc40887fb1026 0x132c28e82311196) (w 0x1292046c049035e 0x199436084a10762 0x159c377846308be 0x25f43e6808d0a6a))))) (q (q (q (q (w 0x202c40488131352 0x8c446a81810d6e 0x12446c84ed0b06 0x6bc26588cb0a3a) (w 0x8c04c88c500fe 0x1260dc88ce8047 0x15aa011c8c50046 0x8a03fc5470362)) (q (w 0x8e0d782b30baa 0x23634582f5098d 0x26643c8da30d09 0x54407f82bf1789) (w 0x14ac23c81831b4e 0xafc56140a180f6 0x6740d1815106f2 0x28465f846f0116))) (q (q (w 0x20fc43c85e3112a 0x216c46b81bb0362 0x18dc01184d3097e 0x19d43418471118a) (w 0x6bc24884970932 0x1dc1a44137834e 0x2840e18cbf00d2 0x21e42f188950256)) (q (w 0x8c42d81bb0362 0x1a0c23888c50c6e 0x124424b84990cea 0x4dc46b883f034e) (w 0x6bc09b8121035e 0x8c4512809880d3 0x232c242802316f6 0x2b1a050c1af0922)))) (q (q (q (w 0x151c26088950116 0x32fc29a88c5035e 0x78c05f8da70a56 0x119441f84a50ad2) (w 0x1a0c31b8b7b1892 0x23141aa8497090a 0x204c3e6880b1352 0x1a415480a1071e)) (q (w 0x234411884710cea 0x6bc24888cb0046 0x151c40c88948117 0x6bc23888c50d16) (w 0xe6426082fe8257 0x78c6d380ff178a 0x2a0c2b5883f08ba 0x22c27686e50256))) (q (q (w 0xd541c788130f9a 0x8c403482a90142 0x231431b802311a2 0x19d4341867d08e2) (w 0x6bc24884990d16 0x12623888c50092 0xe3a034cbb70d1d 0x21ba045cab10a66)) (q (w 0xa14361824d0eda 0x139422f85431186 0x240440685a90c96 0x12c446a88c70312) (w 0x15ec0d784710c6e 0x25f450c880b12da 0xe3c40887fb1012 0x8c408d88cf11a6)))))) (q (q (q (q (q (w 0x1a3a07fc02311a2 0x22540d88bad1202 0x204c50c87cd01fe 0x234c2bd838f1012) (w 0x8c425888d5118e 0x233c31b802311a2 0x216c26588cb0236 0x322207fc1af09a6)) (q (w 0x18c441f85cf00e6 0x8c41c788130f9a 0x11c4462802311a2 0x4ae07f811b119e) (w 0x60c0cc81510849 0x178c276807b80f6 0x232c045856910f2 0x20fc23c81d70996))) (q (q (w 0x204c3e68535199e 0x8c4688231071e 0x134c42d8471118a 0x6bc1e9811b119e) (w 0x178c295807a8117 0x11e404581bb10f2 0xf4c667883f03ae 0x1f34269885b0a6a)) (q (w 0x23140d7838f1026 0x8c408d88cf08e2 0x22543c9802311a2 0xf9c0d780490256) (w 0xf62024c1af01fe 0x195464e812d0726 0x1be40d785d7058a 0x11c4462804911b2)))) (q (q (q (w 0x29844c7407b8c32 0x2dec468823100f6 0xf9c46983d70046 0x132c465407b835e) (w 0x5340c7408b9562 0x130c0d74085810a 0x2c0415582cc81ff 0x25bc697856b149e)) (q (w 0x16ac146854706d2 0x25f43e6898f089e 0x204c3ba896d1432 0x1adc40a880b1012) (w 0x2dec11888d5118e 0x234c2bd83d70092 0x6d401188d107ce 0x1ec44a81af08ce))) (q (q (w 0x1d64152411b907e 0x263c2d586190426 0x96c35b88091432 0x1b9c0ab860b1632) (w 0x1ff424b851b143e 0x8c40b185e30fae 0x234c2bd83d716f6 0x23c01188d107ce)) (q (w 0xf8407f83e900f6 0x46c46286f9035e 0x22a07fc04911b2 0x1adc40987cd0a8e) (w 0x6d40118b7b0462 0x1ec44a81af08ce 0x1ee07f8879107e 0x22e24085d71995))))) (q (q (q (q (w 0x1cc32b8ded0475 0x186410985d7058e 0x25b450c898f0b56 0x8c435b880b1012) (w 0x234c2bd83d716f6 0x8c46881af07ce 0x12446c807b0902 0xf0413384a680f7)) (q (w 0xe4031871d080e 0x54c3eb8cbe8073 0x6c40dd889510f2 0x119c02488d9035e) (w 0x340a07fc471118a 0x21e42f1811b87b2 0x3fc2b48ab109da 0x132c26988cb10b6))) (q (q (w 0x236423888c5035e 0x1adc40987cd0092 0x8c5bd823108ce 0x14d424b879281ff) (w 0x119c07f8547112a 0x1e4a095c1af00f6 0x4ac65f87d70142 0x14d42a384d3112a)) (q (w 0x6bc23888c501fe 0x119c03d804911b2 0x1ec2a3844a8143 0x6ba07fc1af08ce) (w 0x1c72095c07b0f26 0x99c25380c1010a 0x175c03684070782 0x2fbc3a987330fce)))) (q (q (q (w 0x34bc5588bb71642 0x1f344b785690ad6 0x1cdc4d4896d12fa 0x205440588091026) (w 0x6c435b88cb100e 0x132c0828127025e 0x1acc26984c710b6 0x231c07f812b112a)) (q (w 0x234411881af11aa 0x1ec365802316f6 0x284236843f08ce 0x46a042c04911b2) (w 0x1fca060c1ed0726 0x2fbc04a80c1163e 0x232c5588bb710f2 0x235446384cb098a))) (q (q (w 0x12446c843f0ac6 0x13b4697856b0266 0x1adc40987cd0ad2 0x6c40118b7b0462) (w 0x2840d7855f112a 0x22d404284670a6a 0x2fb45f14085835e 0x201c03684070782)) (q (w 0x1d4c20687e70072 0xe62bd88d5118e 0x2ac3a5879b0811 0x159c25281c5062a) (w 0x14e45278bb70cda 0xe44d486c109de 0x25b414f897d0f9a 0x202c40488131352))))))))) (q (q (q (q (q (q (q (q (w 0x1ec5bd82310d6e 0x1264242846d087e 0x119c0d784911196 0x8bc469857b0d96) (w 0x28402488d90d0e 0x8c46880850cfa 0x12446c85d710b6 0x1bca011c1af09a6)) (q (w 0x17435f40398c52 0x1b3c12489b68093 0x2024188897312fa 0x1adc5978a391016) (w 0xd8c39f405d8d76 0x25f44db89610c32 0x76c11e407b8f8a 0x42e24085847e))) (q (q (w 0x28d41c589910143 0x139a055c21d00c2 0x13f441f88cd08ca 0xb0c2bf88d90e4e) (w 0x3f451a85c711b6 0x87409980231442 0x2ae34a80ab00c2 0x3062bf85c90e4d)) (q (w 0x77c05580e91a4d 0x2322055c0ad10f2 0xe2c2bf80ad87d6 0x16e411f8085058a) (w 0x3f610e80610016 0x3f446680011321 0x524266810081fb 0x3f40058011023e)))) (q (q (q (w 0x3f6055816300c2 0x28d4624846511b1 0x6bc46d86910a06 0x18e446c40ff8962) (w 0x1aec162897718b6 0x236c11f86910a06 0x12c407f81af0b72 0x3fe07f85c48203)) (q (w 0xe2c08080c11199 0x8fc04282c50a8e 0x20fc44a80ff0b72 0x69c50781e703a6) (w 0x18410e80ab01fa 0xc02042c00b0702 0x2ae35982d7024e 0x30669a858d11a1))) (q (q (w 0x4f40708507003a 0xecc00c805b100e 0x87410f88d30216 0x12f446a80011196) (w 0x7c060401d89da 0x201c09e80e101b2 0x356c02b806303ee 0x1c8c00e8a350472)) (q (w 0x110427687910bae 0x12f42b585691a5e 0x1cc44b689710f9a 0x232c2428669091e) (w 0x205440588091026 0x231c35b80011646 0x233c0b182c511aa 0x197200ec109009a))))) (q (q (q (q (w 0x1e6422a8df30736 0xb5c24a80e11a6a 0x11742768063100e 0x233c0d3856b0ad2) (w 0xb146ad823f009a 0xf543cc401f8b72 0x16e424a80e11a6a 0x24ba02dc4cb119a)) (q (w 0x201c036823d07aa 0x132c46685b900b6 0x28d426c874280b7 0x16e41ea838b00c6) (w 0x16e02d84cb119a 0x30603183e51161 0x1eb446985a31a15 0x73444a86eb07ae))) (q (q (w 0x216a06cc5b90fe6 0x132c46680d909b2 0x1e641f1890c81b3 0x149c28c8cbf01b2) (w 0x1f144b8897d00b6 0x3660368ba480b7 0x338c243805b1195 0x384257405b8b4a)) (q (w 0x232c35483cf092a 0x233402d84ed09fa 0x16e406c88070156 0x232a02dc02311b6) (w 0x151c03d8b17003e 0x22540d38799121a 0x16e40f288cf039a 0xe5c392838a803f)))) (q (q (q (w 0x16c031823f146a 0x22540f288cf003e 0x8c46d85b9039a 0x13f424385a4803f) (w 0x13b42f5897680b7 0x232c1e78d350b2a 0x49c05788cd00b6 0x1a0c35c8547128a)) (q (w 0xc8c6b286790ce2 0x1d6412d82d702aa 0x236c1048203100e 0x85c54f821d0046) (w 0x1a043ac857081fb 0x34d40c88d6b02ea 0x2a7c1e7849501c2 0xff432e40ff85ae))) (q (q (w 0xbfc6b586070736 0x23343598127128a 0xb5c07f88cb00b6 0x3f4120806d100e) (w 0x87c3cc838b058a 0x236c00f821d042e 0x73444a81a70046 0x7e2dc81e5119e)) (q (w 0x3f642d87f30d6a 0x236207fc02311b5 0x1adc00e88131126 0x42446d86911956) (w 0x40646681af0a82 0x46e0f382c90149 0x1cb208fc69101fd 0x6ec02e412b81e6)))))) (q (q (q (q (q (w 0x54e2a38cd2826f 0x1f342b481c7026d 0x4de34886b71026 0x2b2c4f0833106dd) (w 0x1aec37989b7051e 0x4da0aac75b0ee2 0x2a7c1d141578a06 0x6063488a4082b7)) (q (w 0x1aec281869d07b5 0x6460e98d4a8307 0x2bc01280450f2d 0x676220842c8333) (w 0x68608e81130f2d 0x76e48d88fd19b1 0x7b618b826f0525 0x70468d4231846e))) (q (q (w 0x92634c865e8477 0x12f425b8669007d 0xbaa01fca1912e2 0x99e106859704fa) (w 0x273a142c49b1489 0x2ec5ba428d862e 0x2d635580b5051a 0xc741908b39139d)) (q (w 0x15fc35880b50d1a 0x96a05ac6ab059e 0xb3c2bf822504ce 0x22fa05dc0b50d56) (w 0x99e35880bb059e 0x8342cb827d05e1 0x2dac12d420d8d56 0x2ec2d88267041a)))) (q (q (q (w 0xb3c2bf86b1016a 0x1ac4113809a816b 0x2d436e82cf0afe 0x1eea04dc57f041e) (w 0x171c04d40b58386 0x2ee19988548137 0x1aac3ac87b514a1 0x83e08e8b58841b)) (q (w 0x2d2113c12f16b1 0x2192133c0df01e2 0x2282146c863006e 0x21e20d9c8490366) (w 0x236c465885b1bba 0x122427a86bc8527 0x8fc16a89f8853f 0x193c03a813f05f6))) (q (q (w 0x38c1a342a98b9e 0xaa610f82a88557 0x236a123c311048d 0xabe46888d9160a) (w 0xade4b0828f136d 0x4aa15fc6ad13c9 0x3bc155412b81ea 0xb361a587b68557)) (q (w 0x1792178c69d1b19 0xdcc2f342f5825a 0x8361ba820c862b 0xe3a18cc69b1b3d) (w 0x7b4150431d8b82 0x91e2ed82468543 0x45a190c5dd0e31 0x93c08741178c4a))))) (q (q (q (q (w 0xcc637c8512821f 0x16121a1c5411099 0x102c0aa43478b82 0x9665f9825882ab) (w 0x374c1a280630431 0x61465e8db50693 0x21540828de50486 0x16e42438b651712)) (q (w 0xdce01b88730002 0xe3e45285bd1145 0xe4e4a885bd1291 0xc9456f834910a9) (w 0x26c6da80bf0486 0xec18585b9197a 0x4a46ab86de8693 0x4341b988570246))) (q (q (w 0x21cc1a481851bca 0xdc18584db0076 0x42dc84870d2a 0x148c4bf89b68693) (w 0x7846ea85eb0c32 0x215442b85090aa6 0xc4c37e82c50c26 0xdc439800113fe)) (q (w 0x90c37e8b508627 0xd2c3da8a91053a 0x354a14ecd1913a2 0x8e4120829d008e) (w 0x3464355820713a2 0x42dc885d0626 0x2cc3aa429d8692 0xba41758da1166e)))) (q (q (q (w 0x9040238d470d56 0x16e468c89d10472 0x2a646ee40b3840e 0x127a189c6950a12) (w 0xc941898357056a 0x1aec04d8db5052e 0x42dc803711e2 0xd2400080b3040e)) (q (w 0x16f435888888167 0xc4e1a688870496 0x2e2c1c986b10495 0xdc00083250626) (w 0x1d640ff87b08627 0x24441c98751043e 0x274460643578b72 0x87c08683710eb2))) (q (q (w 0x2e74525896286e7 0xd8c2a981090743 0x30c3098751071e 0xdc189835706e6) (w 0xa7405980010b72 0xd5e2a983a08627 0x4a436f806d0db9 0xd8c1ab88970246)) (q (w 0xa446f2810d020a 0xa74059831311e2 0xd2400085b9006e 0x7842f5801a8167) (w 0x1bf4162804d10aa 0xc2443982430d76 0x2cc243803702d2 0x2a6200dc0010b72))))))) (q (q (q (q (q (q (w 0x1aec5ca8509066e 0xa76184887310aa 0x25f44548d0b1129 0x2e2c3d0832512e2) (w 0x216c46d88790526 0xdc24e85fb053a 0xa4e05984870d2a 0xeec189c2d71be5)) (q (w 0x356c3cf8327008a 0xa4c3b586fd047e 0x1ac44648d710c32 0x16e400d857f043e) (w 0x115432e42938002 0x243423f86fd058a 0x1344ff43a18b72 0x87c1d08309053a))) (q (q (w 0x1a5401b801b0526 0x1ffc0598001090e 0x6e26d83490166 0x236a059c5bf12a1) (w 0x3352067c873019e 0xc9c05683bb0172 0x15fc67e879f043e 0x2ce059895a8527)) (q (w 0xec214ec7591be5 0xd2625084a517c2 0x152a1d0c7e5136d 0x32f406743b18a92) (w 0xaf465243d3817e 0x121c1d043d98c0e 0x2304339857c87b7 0x148a1f1c6b11192)))) (q (q (q (w 0x1a442ef86450a1a 0x1d4c3de840d0d76 0xfa6281898087cb 0x330a1f5c0371235) (w 0x1d6417e43fd8232 0x238400d88e28813 0x18ec22283208817 0x26dc2b38b01051e)) (q (w 0x31c48e4321965e 0x11241af4413806e 0x111422189b686bf 0x10966a4825a8833) (w 0x1092216c7811412 0x10b2212c68905aa 0x321a218c2ff05aa 0x10d623281b50a82))) (q (q (w 0x81c68c89d10471 0x2b6c10388da887b 0xdcc1c944418d2e 0x1c1c1d144458b72) (w 0x356a224c1a70362 0x22b439e8b1b0c92 0x7140d883ab10a6 0x85c5e782c5034e)) (q (w 0x174c21e444b86ea 0x113e34b8adb11b6 0x1f341a184ed0f4d 0x204c492834d12da) (w 0x459189cf1016 0xe4c45680af0d6e 0x7dc39e87b91292 0x1dbc11c8d5b087a))))) (q (q (q (q (w 0x14fc2eb8a3500c6 0x43420486b31266 0x2bbc22782c5059e 0x1bf449f82fb020a) (w 0x113e18488da8687 0x2bbc16782cd0685 0xd0e3b78873089e 0x1ee2229c30b11e1)) (q (w 0xbbc0228067015e 0xf244ad4067846e 0xe4c39e8b1504e6 0x19c2208207040a) (w 0x25441618aef05f6 0xbf435989331be6 0x34f2033c453089e 0xf4c222444180da))) (q (q (w 0x4067830b11e2 0x36d422240cf8266 0xc2444888db069a 0xc2c62b88f109fe) (w 0x24fc243853f019e 0x33e00086950036 0x2a7a1e9c6770861 0x214c16484490896)) (q (w 0x22440e388f1038a 0x6c49f80cf0376 0x112437f80068893 0x71c0dd88f11122) (w 0x6c49f80cf034e 0x87c06c8292819f 0x42dc89110166 0xb3c39483e281b3)))) (q (q (q (w 0x224446d8d9701ce 0x170c3e28cb5060e 0x42dc83d5043e 0x6c49f80cf10e6) (w 0x310c3dc41c78d62 0x236c25a88f9040e 0x16e40e38393060e 0x71e06788730002)) (q (w 0x315c22280bf1979 0x13fc53e81ab11b6 0xa4c3bc88ac8527 0x23c416280091122) (w 0x1a5424380d9038e 0x14fc06788730002 0x22b206cc01b127e 0x434a84870526))) (q (q (w 0x364380893f0a7e 0xbc20341c78036 0x1bc22e811b0482 0x6fc3e3885303de) (w 0x2fc3428c571352 0xf5c08281c70322 0x1a542438aaf12c6 0xb1429f80010b72)) (q (w 0x21cc06c87010dfe 0x24fc44884ff019e 0x814407406f8036 0x352c45688530222) (w 0x2fc0d381ab037e 0x29e43428ab111b6 0x1ebc4b889a90f8a 0x16e4243889100de)))))) (q (q (q (q (q (w 0x1c0449f853f0002 0x33c439801b01b2 0x87c104839280df 0x1ee42a88d5b0482) (w 0x352c2dc87ab0226 0x77c37f82c50002 0x21cc06c870100de 0x1ee2088c01b019e)) (q (w 0x39406d85511a0a 0xb1400085b90222 0x6c06c87010dfe 0x1be03780cf10e6) (w 0x1c6a067c2090481 0x134c49940d984aa 0x39626c892500de 0x260a088c1ab1561))) (q (q (w 0x87c1974191859e 0x10345d38666838f 0x956660853d0a6e 0x25b42fc82650301) (w 0x59402e426592e6 0x13c427185691472 0x14fc40987cd142a 0xade29f82b68527)) (q (w 0x1ada197c1b11169 0x119461343938716 0x1f3416188cd107e 0x2182224c85b1026) (w 0xc641e3444b89a6 0x108c3a789e10efe 0x6dc2a38a68878f 0x168c67f442386d2)))) (q (q (q (w 0x6021c3c53f070e 0x33c40aa80390c76 0x1404278853f0d76 0x71c0368806889f) (w 0x1a4435b85b903b2 0x113a229c1a511b6 0x304c3ad87f11042 0x28544be87cd0ad6)) (q (w 0x176422988091026 0x168446388d5112a 0x1404278853f0d76 0x13f4465850310f2) (w 0x345a227c1a511b6 0x1e0c0a6818f007a 0x1fc20687910e66 0x1f341ad86eb1826))) (q (q (w 0x204c39b897112fa 0x42429f88151012 0xbec5a2813080ff 0x87c0e3868905ae) (w 0x1fc35b85b91be6 0xd8c227818906d6 0x1a4425886b10b42 0x231c18588c50d76)) (q (w 0x140c28084f111aa 0x1fe09981a511b6 0x1bac223803d0db5 0x113a01ec109032a) (w 0x15ac01e889506ee 0x20cc39b8a490f9a 0x1fc3798835105e 0x1aec2d084f10a02))))) (q (q (q (q (w 0x236c18588c50a7e 0xf646a8133034a 0x4dc2b485b900f5 0x69446d88d5007a) (w 0x114a01ec53f0266 0x1b4a03dc3770626 0x1aec3488523048e 0x1bfc41c83a880ff)) (q (w 0x158c25886370892 0x25f4678861906ee 0x5360d288db1012 0x1fac1af81390979) (w 0x1fc2788501029a 0x25f467882b712c2 0x202c404897312e2 0x20fc43c889500f6))) (q (q (w 0x69c0e281bb0362 0x14fc18588c5007a 0x236c2d088c711aa 0x1bda01ec133034a) (w 0xf4467807b8036 0xdb41b583c6807b 0x1bc431f84fd0aae 0x1fec5f38319136e)) (q (w 0xf144b9826512fa 0x358c40588091022 0x17b435b82af159a 0x24342bc86bb0c32) (w 0x1c2c46d8a0511a2 0x8c1f387690b9e 0x147446588c711aa 0x236410f88cd0996)))) (q (q (q (w 0xfbc0b3407f807a 0x2ac6ad8807025e 0x4e62e6821f058a 0x1fca0a6c6770849) (w 0xf4466807f0272 0xb9c1b18960807b 0x484154407f8a7e 0x25c44be807f119a)) (q (w 0x216c34886b71012 0x1fe07f821f007a 0x216c03f887f119d 0xd5c4c8407f807a) (w 0x236c0e388c506d2 0x23340d7806b112a 0x4140908b9f0232 0xf442d807f0b72))) (q (q (w 0xf601e885b0552 0x1bc46781b7070d 0x23340d788610036 0x127401e88d30566) (w 0x12742df844a80ff 0xd209cc03d11a6 0x90420f802f1b3a 0xb1c2698087014a)) (q (w 0x1d40e88481100a 0x7241c385c4805f 0x136c467802f107e 0x2842dc802311b6) (w 0xf4469813911b2 0xbe01d807f112a 0x1a4467889930725 0xbc48440359202)))))))) (q (q (q (q (q (w 0x1fe4c8885a805f 0x14042b384270d9d 0x1fe671807e8143 0x6bc46d84fd1321) (w 0x27c440340a58962 0xb140428bc5173e 0x1fc2f080010716 0x6d40d5883f10f2)) (q (w 0x159c2b4845d034e 0xbc462803d014a 0x10fc049407f8a82 0x2fbc051821d042e) (w 0x117404a80730792 0x125469a40858c6e 0x28d4022812b0262 0xd0454f842d042e))) (q (q (w 0xf3c6b587590746 0x20fc00e87990d52 0x231c46a82c5010a 0x216c0c4802f118a) (w 0x6bc46d8691007a 0x20a4468401d8962 0xf5c5ef88b1064a 0x25cc01f82c300e6)) (q (w 0x20243a3883f0cca 0x95421a8b231016 0x7446c838b0726 0xbc46288c711aa) (w 0x232c6558d2f0ac6 0x15ac22e84ed00b6 0xf446981090362 0x140c43c86910a82)))) (q (q (q (w 0x236c03f885b19c6 0x40200ec4b1035e 0x740f1883f003e 0x6c4671850310f2) (w 0xbc462807f10b6 0x12c40d788db0d22 0x7e07e81ea803b 0x236c26c83db1195)) (q (w 0xf446984b1035e 0x120403988b080ff 0x1bac2d18cf0810b 0x285435b807f10b6) (w 0x1f143e4897112fa 0x6bc46d8691003a 0xf446984b10a82 0x311c3a48a68803b))) (q (q (w 0xb1427e86bb0a8e 0xf41c5802311b6 0x2334265851d1196 0x24e01788c5003a) (w 0x204c3e68cb101fd 0x13f41978568814b 0x7446684cb1196 0xcbc04940fd8a8e)) (q (w 0x2334265851d0d6e 0x3f407f4093803a 0x24e04988130f9a 0xf2421f82171a89) (w 0xb242dc8c2d0902 0x9a42c3842b0c6e 0x1b4c25183930d6e 0x17ac4d48973142a))))) (q (q (q (w 0x1f1c3e486650912 0x23542b48c57107a 0x69c28e803d118e 0x3fc0f3885b150a) (w 0x24c0f1887909fe 0x7446684cb1196 0x20fc2a3802f118a 0x534101894481fb)) (q (w 0x1d41628bcf0482 0x16e43cc801f0242 0x158c01e83930d6e 0x132c28e86b30312) (w 0xbc462801d119a 0x29407e80950126 0x132c4658093034e 0x351200ec01d119a))) (q (q (w 0x17a416285eb07c2 0x199424286cf098e 0x132c09688cb0132 0x25cc4d4803d0d66) (w 0x117429a86911016 0x23640d385690ada 0x8c46d85030ece 0x74c42d81cd10f2)) (w 0x7444a81d7107e 0x204c3e6802f118a 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,106115557105821),(2,876630),(3,140750441676957),(4,140750441652377),(6,954862087519273109),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,15100207189),(14,98962556485663),(15,113949818756301887684485172),(17,16980017204),(20,76171329727821077555200133),(21,123155503644725),(23,12080128052),(26,72544035489868315789811764),(27,16979255381),(28,115465919339359775612452942),(29,12080840769),(30,15503622196),(31,124832438029156795909070918),(36,62870046294220767264604295),(38,132506252222621),(41,9076694405056497369223),(42,131956899356846),(45,4612122915425703157785),(46,2535588434585944577161134527119388),(47,7674638256169192398983),(51,76169337200201650504957977),(52,32705024220259803067879527145844846429849164202016),(55,138546787311701),(61,123707138433076),(63,945889559813124555826463957044),(66,1085493418573480081),(69,140753663541393),(70,9076798001593164652711),(72,113260906021007),(75,74357793388417197140197542),(77,15504023733),(80,940940819941250617650820399181),(83,279807698175895012607363776544),(84,77380587377115861690359832),(85,14429765779),(86,127558852821127),(89,1135039062928752745),(90,131951194325124),(91,6936696433976968110220),(93,5756068766864579731480),(94,118207835963539),(96,1031441426616541319),(97,131956832239721),(99,16980287575),(100,954848886466486293),(102,132506252222623),(103,1044961019443609733),(104,14362001473),(107,13208620941484076343320),(108,77380550483643112669634716),(114,16912687228),(116,689132662241525788),(118,548888),(124,6641530511650326749316),(129,15385147564608570695757),(131,1139543209829449916),(133,12618036868861837647879),(134,15503704245),(135,1044960469956559023),(136,12986944728738130288669),(138,689133764974657566),(139,3837386691975114776598),(141,72845455346594921403482248),(143,12080554036),(146,4058752123909836103709),(154,15503376516),(155,309517050192924524576573390873),(157,4612154443371874058260),(159,15503605910),(161,959366238378950809),(162,1008893737839919200),(165,1153027619224281241),(166,132506520543406),(169,1585320401322631193),(170,7748189982017836973216184903639070),(171,309517050192924524573888847897),(173,7121298993149788815517),(174,32038895664264827462058000),(175,869294244556415124),(176,995397782834733202),(180,70126184053338429637451828),(181,702640713217089569),(182,16577765509),(183,1540282755714834454),(185,959370086871089305),(191,123155503644737),(192,208915598770236),(193,4612122919271846379549),(194,1035953268822188056),(200,118209648050326),(201,16108019862),(204,954846144130785364),(206,108211478896886720404004943),(208,954847243776589908),(214,864777999537676313),(217,8264852992934283845665),(220,16980385985),(225,80273342496881),(227,127558852550792),(231,77380144848956863546777736),(234,684627416702812213),(236,12751986823),(237,1693478818444795988),(238,815237854485684357),(240,1153054011597529264),(246,12819341489),(247,1585320401323090000),(248,25233784885),(249,115465993126336620609208367),(250,1085463728202440849),(254,1315079681447600132),(261,99517413433477),(262,125907034955957),(263,127005539639431),(266,161631296610310),(268,1085495065290276999),(269,15237519568823500128343),(275,127008022872199),(276,139101174489269),(279,1108018014988288207),(280,860291443818004616),(282,2535576054278599099717986134999084),(285,37783433390982036237852701),(289,1080990364607520792),(290,1108019660899664020),(291,32945590051500394952376348),(292,14020088505353087230043),(293,135252883775669),(294,1769972931565568044),(297,881516070503235683983752314957),(299,13208337187768711503919),(300,520010609654045720836650860347833543065631),(301,12483674284),(306,126035128903318257009442861),(307,1080963426908545158),(309,7895895594564756512854),(310,124809201172684),(312,66800826099900788803485832),(313,4280153589040026468439),(317,105558753935384),(322,74357940935341589365407891),(324,76471605598141298865512584),(326,1139528367697231896),(328,1035953271506542656),(329,62642404889798746455182579100908257332),(330,132504104272007),(331,1080990367291875392),(333,34156139369264188121022502),(334,127006546477228),(335,15385147559110341468186),(336,9445818460806795747517),(340,15503401110),(341,959366236432547864),(342,131951194349680),(347,1720443783642538031),(351,117110606307475),(357,132502963724421),(358,1098984424098644141),(367,37782695435645196773670965),(369,37782326446705681499455508),(372,103366241058964),(376,1711436585125765173),(377,15237519568823500128294),(378,118210453455007),(381,12752044182),(385,135252682383510),(394,9334921798841399500947),(396,1711436585126027349),(398,25233858661),(400,34897276692589544863308474438519316375935929237548),(403,131956899356863),(408,9335137996364538454204),(413,7748514366741540756574026067214458),(414,71635791567149200395419796),(417,77682782154726699909300348),(418,103915996954781),(419,113945870693662265891635229),(420,517285692445235756161040922959525739872332),(425,5756068777312087449624),(427,4612077878328374321174),(429,1540282755445891091),(430,1031441424804364421),(432,1153027619224289430),(435,574473699359187614263772512390),(441,127558852550837),(444,106115691282591),(447,14094852772111974023247),(450,13245325257006199382081),(451,309516747924576128923100258336),(453,1080990366486569012),(455,1035953269224841246),(456,13208765033582005379110),(457,13873032533796069474356),(464,945889557783766533836787867730),(467,9445602263833949544608),(471,67),(472,14094852761117931561047),(473,262474421489161483201370275844),(474,127004734423173),(475,1139538264443338925),(476,108311694327940),(477,109411205955716),(478,116008275722372),(479,124804368744580),(481,4612194981816908087344),(489,9076883577682129215638),(490,1860114204955779159),(492,9445818460808205312173),(494,886463599641382996314285588558),(495,74357830281905344559399084),(497,72846340961471986729722004),(498,4237311747681774479715133414076786582412017710),(500,309520072249174090526969028637),(501,1139536064278200407),(504,1035945575865442438),(505,9445872502353861918877),(510,720663361822556305),(516,1107991623152009382),(517,1013427578131185728),(518,15053020595190753755202),(520,112709740839044),(521,139103656788055),(522,29319845718422571964424214),(523,113809252466820),(524,210015110176847),(525,7748348669620493910163),(526,120406322233476),(527,38552277361872608387087029389998825608),(528,815235655193903188),(529,549492487027695647),(534,9003096601387291066518),(535,118209580367924),(536,9076897095080698429590),(538,35063018201412597824348177),(539,9335034403677772824780),(541,13208422761659592663110),(542,1044961020584829094),(544,127555161399429),(546,9298185939979674288233),(550,8560226112736332939399),(552,1715940185089040446),(554,8744801651408284024998),(560,3925083619554651878946711555997535714371010577),(564,831929559901757939104627564577),(573,968372886065676340),(574,131402243891334),(581,6896281739058667973788143892611076),(591,127555161415844),(598,73753035317191154666340501),(601,1153027619224346784),(602,125906229338245),(605,139103590326408),(612,4949474988141426546028659145416852),(624,7748727293939270622022410609287230),(629,1153054011261837488),(635,1139534413736353945),(647,7121298999746992775313),(657,208915598770268),(658,139104395731125),(660,116561118134297),(679,1085495069049110703),(684,815247201072816281),(685,1139528366354497600),(688,1098984424098611348),(699,114852565098911131977089069),(704,15436906723),(708,1657386792527913008),(711,129757741752484),(713,1139543212245295257),(716,1062977070777794724),(718,963854442695827542),(719,1071984270166614182),(726,117657945423925),(730,15973802199),(731,15238051027663786270742),(738,98966314860596),(748,117108659953811),(756,11745353878),(759,1153027620096696477),(765,140752589430941),(766,8892398124197066604680),(767,13429788193594314162220),(772,14020088513050473570349),(778,8855504620655411175605),(779,1135037413527748780),(782,14020088513050138124341),(783,14020088513050473963612),(789,1040437629278322841),(792,1585329197751197713),(793,983032594112199574789814927438),(794,131407076245678),(803,963875880353570880),(812,633898146602645627224366383278),(816,139103254085719),(821,1107991622883573910),(850,2150170653798176453410861072367660),(862,126035128804232467466305562),(868,8080529691580627828895),(870,125907034873992),(872,633898146602654646518383493313),(874,1711436585126035516),(875,6678387956154769383516),(876,1860119152758104151),(878,1044962116941955204),(879,8560329686729186533512),(883,1153060608667254972),(891,123707138408500),(897,563013732478550110),(898,48665057206258985411313694),(900,1720497661591560295),(902,64683361083517087601360928),(903,1751958533056086060),(904,1112516666678870180),(905,1842008532686258180),(906,7748447747163028619411),(911,9335151509363719110844),(912,14295670917),(915,1044962122311327879),(917,135255299727541),(919,684627416702812225),(920,3547417),(922,7121253947805786996788),(925,3252517),(926,1134994527406293116),(928,3252519),(930,13577600837514064363600),(931,3350823),(932,869291495843684413),(934,3910970977696532979718),(937,14352044320389790793794),(939,14499618272979467206722),(940,12953575596),(942,127006546428054),(943,633901471333153050184327233708),(944,117658348167263),(945,37783212016542352371523604),(947,12987016787981905371153),(951,132504104517785),(953,127555161415816),(955,527425932573040667241065750621),(957,1139543209829195929),(958,77380144848956866029813934),(960,15235268758),(961,3252551),(963,3318087),(964,3318097),(965,9445818460806594298029),(966,574471884568356999188819706008),(967,17614319690372888063741565640496234533),(968,14610298737421724516418),(970,1026900988382969956),(971,954843394345042004),(972,1035953270701236276),(974,864771401797632064),(978,1535796200195457084),(980,1035953273654026336),(984,1085495066498482340),(986,106115557138606),(988,1134987379439861884),(991,114852565098911131977130029),(992,981901280825409620),(993,963850593599782998),(997,279807698323500492044639010848),(998,3514721),(999,623995531359238162279860240532),(1000,1035908187637710950),(1001,15385052987366054699085),(1002,3449189),(1004,37782769240641937435402317),(1005,309521886228302928163606331430),(1007,9445818459157528420528),(1008,3481959),(1013,2271904730338006202848682145497134),(1014,3006791),(1015,684627416702812184),(1020,37783211944482009554321440),(1021,3481969),(1024,15237560107816880586802),(1025,1008886589873487968),(1027,810728206269186100),(1030,13578406981846893895725),(1031,1044941227429077125),(1035,657604719426961424),(1038,25569427560),(1039,15503491208),(1044,14020088513050473963580),(1045,75566940623001156840734867),(1053,37782510954693660795731988),(1057,864775251229179968),(1063,5192920853160968421677524556570796),(1068,7221260810945623479514783197593604),(1071,1612349146651205670),(1072,963886880570277940),(1083,106114013454489),(1086,131957436039345),(1094,140750441906336),(1101,711649014467035166),(1111,15827743311141397766173),(1113,1044962122311188646),(1115,12986944727088997072925),(1116,14429864071),(1117,127006345150599),(1118,8117436686676624883865),(1121,1720442134777831503),(1124,127558852821190),(1135,1720435537103675423),(1142,115465624317555935716106334),(1146,14021056788617746849869),(1148,125906229338259),(1150,15302557813),(1154,5756073283106241740816),(1155,1153027620096696473),(1157,139100368830597),(1162,1080989269122424916),(1168,1139548706582134934),(1186,1107991623152009366),(1199,103366241001605),(1200,210015110283326),(1201,1540282755446382614),(1202,6383316631413488566420),(1204,210013029818430),(1205,1044941228905644168),(1206,3416421),(1207,210013029621791),(1208,3383639),(1209,3416445),(1210,309521886338924840862301519904),(1211,309521886338974382107604516896),(1214,3383679),(1215,3137917),(1218,135802303979668),(1220,2535603292889062664220725840937040),(1223,13208364209916567396422),(1224,98966314844212),(1227,1080989269927731296),(1230,29319919527919614859411478),(1232,36876406926330942429200416),(1233,10268442708),(1235,10268442710),(1236,3416405),(1239,105563384610880),(1240,3579082729299630407712),(1241,1711436584387518493),(1243,210015110414430),(1249,4612122919272450531357),(1254,57429843203460139597349006),(1255,134153036538004),(1256,12953534641),(1257,1153054008711544992),(1261,4612194981816908103728),(1264,262470492037476332793191841836),(1267,1153054008711561404),(1269,37783433336941040001228877),(1270,12751913095),(1271,12953313415),(1273,135252682129555),(1275,287231409033704604446746714132),(1276,105015844151461),(1279,1080989265095893016),(1284,12752117910),(1285,3514709),(1286,9297843613625530097688),(1288,7895931627206777421888),(1289,725165861937872960),(1290,3449209),(1291,140754468479136),(1292,3383655),(1297,131407076188334),(1300,1044941228570157192),(1305,1085495066498482312),(1306,132504104517768),(1307,9445872482559699689625),(1308,68726456811580),(1309,959366238379032733),(1313,1044961022799683748),(1316,3449175),(1319,210013231210558),(1323,139100905971886),(1324,139101174407341),(1325,309521886338924839761984585760),(1326,131956831232101),(1327,63145550647122476797166260155119534116),(1332,4501442454832206561312),(1333,9076897068139441995924),(1336,139100368904339),(1338,139100368904325),(1340,12544222866021097578525),(1343,102763306875732796166021140),(1344,1153027619291390109),(1347,8892402627796626964589),(1348,114852565098911131373248581),(1349,134153036538020),(1350,1044934630493560965),(1352,127006076666023),(1357,73752740007131645353918492),(1358,619028357250264050324376600726),(1359,106115557081245),(1360,1098981675319574661),(1361,1098977826827509908),(1362,1044931881580273797),(1364,864776896871931929),(1365,869298093987987615),(1368,12986944728738130296861),(1369,12987070831177568067609),(1370,1540314091997552710),(1371,135252078149695),(1372,7121298999746388861088),(1373,1878069771875614780),(1374,1855536379099578400),(1376,135256373444758),(1381,210013029638203),(1385,1153027619626934417),(1386,563003283292282909),(1388,7822122132367738052740),(1389,16913301621),(1392,4612068869479717904404),(1393,135802303979653),(1394,138553766846531),(1395,1720442135448969310),(1396,12544348966810663755796),(1398,1139543212245418148),(1403,7822131103828367581207),(1404,1153027619291398301),(1408,33551491928950896100589612),(1411,4612194981816907989030),(1413,1153054008711487648),(1418,1135024764445753439),(1419,12987070831177568526368),(1420,132504104681649),(1426,563007133730701341),(1429,77378373745324965554774164),(1430,27649802344),(1431,68726456827966),(1432,27918237800),(1433,123705259376664),(1435,103366240837765),(1439,1080990368634101844),(1440,1035945576267300947),(1445,124807187701924),(1449,1067447680156934276),(1452,127005539614855),(1454,954849988797194324),(1456,139101174472878),(1457,64986330637898063820193927),(1459,114852565098911130903347229),(1462,135252078354582),(1464,13208364209916567396390),(1465,127006345150639),(1470,15975173134796821102623),(1473,35062427860559644097486873),(1477,4612077878328240087065),(1478,7121298999747663880337),(1480,12544348967910376710164),(1483,1720443782971269151),(1484,9261364533069014925476),(1486,1720443782971244575),(1488,7121289985950399848601),(1490,1044961018772521093),(1491,123314603042287727034376258),(1492,64079746868077093224218708),(1494,12986944727088862855199),(1495,968373436358566035),(1496,4612122919274463871008),(1497,118210453479583),(1500,287231409033736142290602426388),(1505,981897982156210240),(1506,7674638256169058181253),(1507,13577871053491706593360),(1509,12987016787981436035104),(1511,12953444502),(1513,968379483134885918),(1515,107599010140684363347304516),(1517,12987070831176964505632),(1518,1711436585461653564),(1519,76171182081789450612244640),(1521,107598678076773038438522948),(1523,1711436585461653596),(1527,277330608654923736974124138512),(1528,72539681652918763341316112),(1531,1135025313731870844),(1534,869298644079050780),(1535,139101174407316),(1536,139101174407332),(1538,7121258454154327588892),(1539,139105066647702),(1540,134702322122836),(1544,8892375587506359509128),(1546,869294245563105428),(1548,563007134536024095),(1549,118210252152982),(1550,76170185763930494244798588),(1553,103912238284892),(1554,210014103388219),(1560,981902380337037398),(1563,194071185047614),(1564,1085491218207908000),(1565,117110941851805),(1568,1134993975838253151),(1571,37783211944482007742152735),(1572,4280113052794351124512),(1574,14610298741271156064322),(1576,9445602263833278390417),(1577,959366236432547868),(1580,227057339318334),(1581,4501501003276764282912),(1582,636376747059503477259805360316),(1583,12544348966810663755801),(1584,1139527816666587289),(1585,13208337187768711651407),(1589,1044934631164543109),(1590,12544240884268098854917),(1592,194072191836261),(1593,1819512527936544812),(1595,139100368904345),(1596,12986944728738130567197),(1608,35062686128492424259174429),(1613,2687563784453180771310811903937357165066682520),(1616,14093875484396838723671),(1619,1031423832416821381),(1620,107598678099293235598630948),(1623,127555161342105),(1625,711654512695975969),(1627,12987016787982039638033),(1630,15369412756),(1633,720660063086346385),(1634,716156463458975889),(1638,1044931881714524295),(1639,12987016787982039588881),(1640,104464746012807),(1642,127006345150630),(1647,4058720597062372016160),(1652,968378385436033174),(1653,135251071516819),(1654,127558852313224),(1655,4612172460519766794272),(1656,1720443784515035223),(1661,127554490237063),(1662,15504023750),(1663,4612181467719021535264),(1664,711647912471830561),(1667,981897982155882520),(1668,959366236768223379),(1671,1135026966690889852),(1672,96768164536453),(1674,9445872506202622533789),(1675,1468229559052197894),(1676,125907034923189),(1680,8855162322339282550812),(1682,135252883685551),(1685,117110136520837),(1686,1022438075987951764),(1687,1585320401457225760),(1690,1031445275242807444),(1691,262463237744553761983627837444),(1695,83572077821968),(1698,596758434119235748101247860910),(1699,106115557138599),(1700,1099010815599329453),(1701,87971199107220),(1708,8523188486857896902680),(1713,13909394532861196697679),(1715,1540278906819698713),(1717,132506520682669),(1720,15973802213),(1721,1720443784716410942),(1727,1044961019443912840),(1733,8892123365033083240584),(1737,107598678058758090038738980),(1738,1720443784716410974),(1744,135802303979684),(1745,810733705034899477),(1749,8264848494286016135264),(1754,15369470133),(1755,12819202207),(1759,1085481872694739080),(1761,84122707066913),(1766,981897982155915292),(1767,1008887687103119412),(1769,6678405983748827086872),(1770,1153054011731746992),(1778,15503630486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691014 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a400f853f1199 0x8c46d8503034e 0x7444a81cd10f2 0x204c3e6802f118a) (w 0x140c3b388d90bae 0x204c3e6802311b6 0x75c41f81d310b6 0x7444a81cd10f2)) (q (w 0x17a00fc02f118a 0x1cd202fc2c90902 0x176401788c50032 0x140c27e88cb10f2) (w 0x230a049c02311b6 0xecc20684b70cca 0x42c1ad80930e26 0xf446988c711aa))) (q (q (w 0x1404404897d12e2 0x13f44c8885b09e2 0x8c46d801d112a 0xec414940938a7e) (w 0x1aec05086d302aa 0x234c46388d50832 0x25cc00e802f007a 0x20244be89711016)) (q (w 0x159c01188db0d22 0x24c29f88130f9a 0x59424486bc8127 0x1b4c3138155048e) (w 0x1aec4db89610a46 0x15a42b388f50832 0x7401e88d3118e 0x25f440589731352)))) (q (q (q (w 0x1a4440987cd1012 0x233426588cb09fa 0x8c46d802f0126 0x21c5e288068133) (w 0x20fc0a782c90902 0x2960dd81c510f2 0x2c041878b190745 0x1e0c2de857b07ba)) (q (w 0x9a45f78c4d08c2 0x1aec29186d3064a 0x13f434885390a86 0x25cc4d48bdb11ea) (w 0x68c269885b014a 0x232c04c8535033e 0x24c46684cb025a 0x234c46388d511b2))) (q (q (w 0x7444a8377007a 0x2864405802f118a 0x7c40987cd1012 0x1a2049c02311b6) (w 0x2f9c30d83490cd2 0x2f6c5e584430a72 0x233426588cb09fa 0x25cc4d488c711aa)) (q (w 0x1f344048a191016 0x8c46d86911026 0x24c01e88d30b7e 0xf446980351b2a) (w 0x8c46d880912fa 0x233204cc0930c6e 0x8c46d812d006a 0x7444a8637007a))))) (q (q (q (q (w 0x15943a240a58126 0x1bfc6ca861b0752 0x7444a83770ac6 0x20244be802f118a) (w 0x236c00f88110ff6 0x24c2df86370046 0x22454f803d11a6 0x71441f802f118a)) (q (w 0x225404c81bb10f2 0x1c240d14099803a 0xf446980a50132 0x231400e889506ee) (w 0x7c404897d005e 0x7e049802311b6 0x7c42d80350b89 0x8c46d80930c6e))) (q (q (w 0x47c1c9401f807a 0xf4c17a40358c6e 0x24e1bb86b3025a 0x2665e7814d05fd) (w 0x216a052c06d019d 0x6ec4b8897d00fe 0x140c36989751036 0x2a741928a9f10f2)) (q (w 0x19e42168d4902b2 0x1e045e782ff0cde 0x29440382d70246 0xb1404988cd0a7e) (w 0xddc01a88d90d76 0x1adc4f787990b72 0x7c01188db0d22 0x231400e8895007a)))) (q (q (q (w 0x1ec466401d805e 0x1d64052809908f6 0x1bf416285b907b2 0xf43cc802f118a) (w 0x1acc0b488cc803f 0x231401e85b9003e 0x175c0b4401f805e 0x233c01788c5007a)) (q (w 0x17ac19d4023803a 0x142436986cf064a 0x1a4416285fb10f2 0x6e446d86bb0dfa) (w 0xbc462801d119e 0x8c46684cb1196 0x20244be880b12e6 0x236c34885d70d6e))) (q (q (w 0x7c01788c50372 0x10ba00fc01d119e 0xe2c24e8861003a 0x233c37b803d003e) (w 0x9fc5a9401d803a 0x190c131815c803f 0x32c43840238c7e 0x1d84088402f911e)) (q (w 0x17c62e4035913e 0x21c3da801f04e2 0x9ac3e182230092 0x374075866f0cf2) (w 0x4641fe82fb0606 0x227c01ecad306ee 0x6ac22e8865108e 0x238c0d381bb037e)))))) (q (q (q (q (q (w 0x1f3463c85690ace 0x126493888309fe 0xf60e981630079 0x17e5c682d10d91) (w 0xb436b85991251 0x39404e808301d6 0xd3c1cf86150112 0x2b4c0e987b50696)) (q (w 0x30c41bb805f1262 0x11bc1fd84790806 0x58c27f803d0902 0x136448b892700e2) (w 0x5f40a88b8c807b 0x454105807706f2 0x220c1a680e71986 0x136c0e98189007a))) (q (q (w 0x28d414c8560807b 0x1a7c5dc80bf00ea 0x164c48b892909fe 0x69c0e9876109b2) (w 0xe941d6888306c6 0x13dc1628927146e 0x17e353834f0df2 0x69c1b187611761)) (q (w 0x3941c08a110a06 0x241c0ef888300be 0x311a038c9e713a6 0x74c508889f0a06) (w 0x220c1928381034e 0x3940388691069a 0x12cc3b7407780be 0x1c603887b500ee)))) (q (q (q (w 0x28e431585bd1255 0xc3203bc325067e 0xa3c03dc24d0eca 0x25d453482690656) (w 0x24b40d58cef19fe 0x227c27e86bb0d22 0xbdc1d1407f8ec2 0x220c07381df1a96)) (q (w 0x28a403b8ba100fe 0xb6c03a8a350bae 0x13f416281330702 0x17c07284d9122e) (w 0x1c603886fd124e 0x81c2e9859d0481 0xb14038892911f2 0x1de3da801c80e3))) (q (q (w 0x7203fcd190039 0x10a45444087869e 0x158415f8c1c8113 0x7aa049c6ad0f6a) (w 0xb141a183ab09aa 0x39443980671876 0xb343ac82fb0e7a 0x19e39086ad059e)) (q (w 0x19c4ad80b304e5 0x1d6417d873d162a 0x12c41678721059a 0x19e06389510d5a) (w 0x19c56d85d50879 0xb3414e4067818e 0x24a04ec6ad059e 0x2740338217043a))))) (q (q (q (q (w 0x12b41744067818e 0x249204ec6ad1696 0x19f453540b389fe 0x31c1f540fd8cea) (w 0x40615480c281ff 0x42e10f832719a9 0x50a088c43b15cd 0x199452d4115859e)) (q (w 0x26a434d833714f2 0x47e27e856d0f8e 0x4ae499806f1249 0x122a09cc9b3111d) (w 0x20ea0a1c4fd18da 0x10140e7414d8a7e 0x53e162865d0efa 0xca414780411a6d))) (q (q (w 0x31406a8a69066a 0x1aec3fc8cff133a 0x1a8429f814d1362 0x248a062c4fd090e) (w 0x256a06ac0c7006e 0xdcc52e415982ae 0x1f2450a86b70b72 0x15044ad85030ad2)) (q (w 0x1a4c269893101aa 0x223c00e81a7128e 0x1d4366415d83be 0x59e26c892282cb) (w 0x5940ae41698002 0x351c21e415d803a 0x6566da85d5031f 0xd343da839d0f19)))) (q (q (q (w 0x24c400089228347 0xc8a0d2c0ab057e 0x7ac33c898502e2 0x28a41cb82c30812) (w 0x694156823f12d6 0x7aa0b8c1a3059e 0x6be102895f101e 0xd8c1148c1912b5)) (q (w 0x24c435981270606 0x2d415f89230002 0x68c0b8821d035e 0x24f40c483730186) (w 0x223c2a38c9082e3 0x248c11682e904ce 0x16e400882bf034a 0x14ec3ec8bf08023))) (q (q (w 0x324404a8c490a8a 0x223c0f5895b0a06 0x8144af89231802 0x16e434981890e42) (w 0x5c42e7894f0af6 0x740ae8195128e 0x223a04ac93d034e 0x256c49181571876)) (q (w 0x24c43b080d50002 0x7416789531172 0xe7410b8236834b 0x2d410280950f6a) (w 0x5c42dc81a5055a 0x574438801d032a 0x1c3204ac93d0312 0x256c44786b30a06))))))) (q (q (q (q (q (q (w 0x441a7834d0496 0x6240b885b9012a 0x5740ca89470d26 0x4649e81a7003a) (w 0x1ba04ac2d70169 0x24c406a85411076 0x69c49e80d309a6 0x5760b381df111e)) (q (w 0x440ae830910e1 0x2b54004888e8023 0x3544ad893d0dfe 0xc2443884d31262) (w 0xd843da888c8013 0x24c40aec0d50dfe 0x27445ef417189a6 0x306c12583710452))) (q (q (w 0x5760ae89310d66 0x6962dc83730185 0x3542a08ab312b5 0x73c2658930839f) (w 0x73e61d888f10e2 0x15145f780590285 0x2ac409e810317b6 0x3004447802f12b6)) (q (w 0x2d4125820512be 0x24c4359812f024e 0x73c4918001175a 0x204c39889a90f9a) (w 0x69435b88151016 0x6c40ca89470d26 0x414487895310e2 0x12d40d28168805f)))) (q (q (q (w 0x4740898931016a 0x740ae802f09a6 0x2649e80110012 0xa2008c0db0271) (w 0x4405a816d1582 0x2fc53f8a0b104a 0xddc3c08d4b13de 0x1a5c06a895b127a)) (q (w 0x4042dc8171003a 0x24c426c89230002 0x4608c81d309a6 0x35429f81a502b1) (w 0x2ecc3da89311b6a 0x34841848953003a 0xa65e788ab0702 0xc0c3da8ab91b41))) (q (q (w 0x2f3c0148309003a 0x21c41bb893d05f6 0x2014c8ab0022 0x34ac3668923034a) (w 0x72017c2cf055a 0x21c401780598612 0x4a40918931016a 0x22ac0088029025a)) (q (w 0x67c22c819a8023 0x2600480108053 0x4609781270169 0x59a017c5cf038d) (w 0x135449140db8036 0x133c49841018036 0x19aa080c0090202 0x1acc60d82fb01b2))))) (q (q (q (q (w 0xcdc42a40d98eb2 0x4e600d8af68207 0xd9a0a1c2c10f15 0x2c2eb806d005e) (w 0x2192005c3cd081e 0x2a0acc8630036 0x185a005c4cf08fe 0x175c0f08441014a)) (q (w 0x2c37e81b9058a 0x6c440400b8202 0x6c3e0415d9106 0x11417d41679862) (w 0x142448b4169808e 0x25cc09e85230272 0x1bc441a882d0e62 0x15c05f83630d76))) (q (q (w 0x9f451482e913ce 0x4ac2f580cd04f2 0x1bf42fd815d0372 0x10b2066cc39034e) (w 0x346421e86ab05f2 0x3343ac86170e56 0x13540ac8309003a 0x136c6ea81e10c32)) (q (w 0x1bf40dc82c50bae 0x1962066c4cf0202 0xb043c5860d0b96 0x6e402680d9049e) (w 0x136207847f0dfa 0x13409781270821 0x24ac00d891c809b 0x172c0a1829c81b3)))) (q (q (q (w 0x1bf416b84d501b2 0xbc26a80d88273 0x4e609c8411008a 0x103c1ff84330da1) (w 0x5c623f86fd1b7e 0x5c20cacb0b00b1 0x66e2d08051008a 0x5c20cac6fd0329)) (q (w 0x5c62d0840f07e2 0x285409e80cb03b5 0x60441388210e62 0x17ac3ac83a5064a) (w 0x7840a1815d034e 0x175c2fd87df032a 0x5640b88057058a 0x4e40cd84110226))) (q (q (w 0x4ac082847f0dfa 0x375202bc1b909aa 0xb1409a8bcf0c6a 0x13402b840f0dfa) (w 0x2e080800b019a 0x142c27c826513c1 0x13608b836b1016 0x4ea02bc24b00b1)) (q (w 0x62c14f4059866e 0x2b2c2b480a10642 0x25f435d8547165e 0x9a440987cd1012) (w 0x1adc40589730a46 0x2782066c4fd0d2a 0x30ec00e413985e2 0x50e292801c827b)))))) (q (q (q (q (q (w 0xdbc0c482c51935 0x4dc12685b90eda 0xcac2f58363051e 0x18642ee83250672) (w 0x316c4ba897714d2 0x1aec34881330702 0x36d20b8c1bb02c6 0x2864319418b831e)) (q (w 0x20245808c4d031f 0x1adc4f583390656 0x15ec2de8c491472 0x1a4447b892b1252) (w 0x150c29c853f0d76 0x226c0d783a2832b 0x22e45d98c1b024e 0x2c0462c419b859e))) (q (q (w 0xce4195880906c6 0x1adc2bd819b13d6 0x22944518c491472 0x2ecc02b838f1132) (w 0xdcc0c581950d66 0x1a4409982c50bae 0x14e42a381bb0d76 0x4040b8853f000a)) (q (w 0x220a02bc01d0016 0x5c65d98aab069a 0x28a40cac3f9098d 0x226c3ac8499024e) (w 0x22e41a6895f0336 0xb3c3b088750d66 0x734441419b8a6a 0x175c0cd8bb302e2)))) (q (q (q (w 0x4042a3853f058a 0x2aaa0b8c1330016 0x4da0cdc34d039a 0x222444588870b7a) (w 0x29a41478246826f 0x6c46238c5b12ee 0x229c02e419f8d76 0x62c09b819b071e)) (q (w 0x7416285d706e6 0x5c41c08691033e 0x15e00e810100ae 0x5c2b08123179d) (w 0x22043568d2b18a6 0xb3c16289ef0336 0x7402b84fd0a06 0xdb44f041378202))) (q (q (w 0x202c597826506d6 0x15ec0ed85bd022e 0x246c2eb8373123a 0x247c34881091b6a) (w 0x2cba084c54711e6 0x1e5c2de8127156e 0xdcc4af88b9123a 0xd34167891b0bae)) (q (w 0x36d461d89170d66 0xd3444e85470212 0x4c412241099876 0x45e356867d092a) (w 0x1ddc20082171469 0x314c17687b5022e 0x140c26586ad059e 0x4c60318294822f))))) (q (q (q (q (w 0x4dc0848881022e 0x140427e850309e2 0x4cc00e810100ae 0x24cc033812a80af) (w 0x16e40c5844480cf 0x24c64889248213 0x62c45c8d2515b6 0x19c35982cf0bae)) (q (w 0x1a5464840938212 0x24e0dd80928213 0x37c33581ff1809 0x34944af87b917ee) (w 0x24c4488bfd1172 0x19c3598bb31882 0x74167810100ae 0x24e072887280af))) (q (q (w 0x45e2dc83730309 0x4de4328bb310ad 0xe0402e80010a8e 0x218c27e886d0d22) (w 0x17600e88551876 0xd3402e8db5022d 0x4da02ec01d10aa 0xc8209bc5470a7e)) (q (w 0x25f43e685230142 0x2024409829312e6 0x1adc19c832b1016 0x140c35d86911472) (w 0x3244265886282e3 0x21945d988570356 0x17440c5419b82e2 0x45c0cd419f803a)))) (q (q (q (w 0x21b402e8137033e 0x1a44076801d0702 0xa3c134807a80bb 0x25dc4ba83110bba) (w 0x1a441c08a6918b6 0x77c6a5407b8d76 0x13f428180e91102 0x2cbc3a48a38822f)) (q (w 0x116c5ac8634826f 0x16e432b82a308fa 0x46c051801f026e 0x51c65982c90902) (w 0x69c6e180eb01ce 0x1d8426c811700f6 0x7402e84d3059e 0x28e5e787b480f7))) (q (q (w 0xb141d14117803a 0x74c0808377022e 0x1ee080805d00f6 0xbdc3da81410745) (w 0x45e162876f042e 0x46e27e85031101 0x24c02e811700f5 0x15e00e810100ae)) (q (w 0x202ec0011345 0xdcc0b289190f52 0x1ee4d385d709b2 0x42dc83730f51) (w 0x45e35586ad1232 0x13c401824b057d 0x137469582cf0812 0x31aa0a0c2cf0962)))))))) (q (q (q (q (q (q (q (w 0x92c59b82c50bae 0x50449381271006 0x13e1678409009e 0x18c17480af1005) (w 0x175c51481ff0882 0xbb20a0c34b0582 0x49c0578927022e 0x5040274147859e)) (q (w 0x5060228a34809f 0xbe457181471006 0x1adc0268b2e828f 0x68c3d4857b026e) (w 0x2bc2eb818b1b9e 0x22842a981411006 0x1a4449c88fb028a 0xcfc58c8937020a))) (q (q (w 0xd3444287b50506 0x2e2c48c8d2b003a 0x51c192834d110a 0x1acc35882f9124e) (w 0x219c00e82cf009e 0xafc0988802809b 0x16e40c587a8809f 0x249c02789190002)) (q (w 0x652027c6b30d62 0x45c4938b2f0a6a 0xb3451487a90cea 0xb3c4a285d706e6) (w 0x45e181820d06c6 0x45a027c0a3009e 0x134051804f15c6 0x40402b893f00f6)))) (q (q (q (w 0x74292801d0016 0x34540f5404d8202 0x87c03a83f71166 0xcc43be8481038e) (w 0x2c6430585d7142e 0x40437c800b0eb2 0x2d841ba837706e2 0x104c495404f86ea)) (q (w 0x1ee330892680af 0x65c0258481011d 0x1a24152865b060a 0x153c316822509d6) (w 0x402025c5cb0d62 0x24a2047c04f020e 0x180c0a740a381fe 0x175c50b810f0096))) (q (q (w 0xb6c0478b610572 0x13c08086f9009a 0x13e28082348097 0x25942cb827d0679) (w 0x561428014821f 0x15a208bc037124d 0x9d411c4141986e 0xdc441414584de)) (q (w 0xdd45b941479102 0x6561bb8cd0829f 0x140c42b81cd10a9 0x69c2b5856d0a82) (w 0x66e0df8182832f 0x297a0cfc69b0ec5 0x17b434c896d12e6 0x5860b0817c8347))))) (q (q (q (q (w 0x6be44080f11751 0xdc037869b14fd 0x5be29b816e839f 0x4e204ec2070139) (w 0x45c48c41398c12 0x3e00783bc822f 0x746470803711c5 0x52007c013001d)) (q (w 0xb0c628401385b2 0x75e4bf8bdc802b 0x97c63941e19b2a 0x35cc65486410f0e) (w 0x25f43ea87fb07ba 0x206c410882318c6 0xe142bd8be71312 0x1aec2dd85ed0c36))) (q (q (w 0x25c44be83a083c7 0x22c0fa863483d7 0x22e0d381c51082 0x2c020e2c34d0039) (w 0x16ec5eb41f58656 0x8d6550801c845b 0x12f40b785a30fd5 0x13f40668a38848b)) (q (w 0x93e30c8a86849b 0x7207ac0f50039 0xb4c00e40e781ce 0x97e3388b9884ab) (w 0x98e4ab80c7123d 0xbc48e85bf0435 0x45c667884500e6 0x12c406380370372)))) (q (q (q (w 0x343c1998bc2805f 0x7fc00e421b9b9a 0x9a6175801c83ff 0x72135c2ef0039) (w 0xc0c00e420b8416 0x9c6176801c84df 0x7213ac34b0039 0xba400e40ef81de)) (q (w 0x9fe4af801c84f3 0x72078c0f10039 0x37400e40df81be 0x38e071801c81bb) (w 0x72075c0eb0039 0x1a9c00e40f781ee 0xa16356801c8507 0x72149c6ab0039))) (q (q (w 0xb3c00e4205840a 0x81e103801c852b 0x72108c2db0421 0xd6400e429985ca) (w 0xa7e514801c853b 0x72151ca8b0039 0xd1400e42a594ea 0xab659b801c8553)) (q (w 0x72157caa30039 0x295c00e42b38f9e 0xb06535801c8573 0x72167cb6d0039) (w 0x242c00e42d1975e 0xb96604801c85a7 0x72173cbff0039 0x273c00e42e99802)))))) (q (q (q (q (q (w 0xbb65d9801c85d7 0x72177ca3b0039 0x2cac00e42f998a6 0xc36653801c8607) (w 0x72187cc610039 0x2a3400e43138842 0xc8e45e801c8643 0x72195c7150039)) (q (w 0x32f400e432f9a12 0xce652c801c8663 0x72006c2db0019 0x12d400e433b8e42) (w 0xcfe490801c867b 0x721a1cc770039 0x92c00e43458dae 0xd26366801c8497))) (q (q (w 0x721a5c2db1b45 0x379400e434d9ba6 0xa26144801c869f 0x721accc150039) (w 0x30e400e435b9b6a 0xd8654d801c86bf 0x720afc15f0039 0x29c400e43678ab2)) (q (w 0x8a6114801c86db 0xea0b9c1730039 0xb3400e403b85b6 0xdbe16d8454859b) (w 0x72086c10d0039 0x77400e438b8976 0x3e616d80f883bb 0x7215fc2bf0039)))) (q (q (q (w 0xf8c00e420d841a 0xdce1b9801c85b7 0x72155c2ab0039 0xd7400e426784ce) (w 0x26e04d801c86bb 0x720c8c1910039 0x45400e438f887a 0x126024801c822b)) (q (w 0x720c5c18b0039 0x1c400e405f80be 0xf601e801c80e3 0x72033c0670039) (w 0x3f400e41a5834a 0x6be0d7801c81fb 0x7204ec09d0039 0x18dc005401d82ca))) (q (q (w 0x964129878e82cb 0x25b44d486950b82 0x1bcc33189691016 0x25f437a86230c42) (w 0xd1c35b42539012 0x1a542de800b0727 0xd6c2dc8c22873b 0x173c1b9439f8316)) (q (w 0x24a41ce83739256 0x57428485ad073e 0x23dc49681e903ca 0xe760dc812b122e) (w 0x24a40d2881d17cd 0xf721cfc931073e 0xdcc1d0c57b0c36 0x358c50c87910f06))))) (q (q (q (q (w 0x6942f686b71012 0x5740e2835b1252 0xe7c28484f50a0a 0x24b41af89310d76) (w 0x4ac48b869511ee 0x4e21b9c39d0372 0x17b46b1831903e6 0x25f440589730d76)) (q (w 0x4e640887fb1012 0x16b202cc50900b1 0x1f0a18cc37309b6 0x4ea1b9c1290246) (w 0x19a42d4439d8a12 0x249c26b8318873f 0x31c01b889c874b 0xec608088ee8753))) (q (q (w 0x1b7c36e81450559 0x43409181291b6e 0x10d20a2c21f069e 0xf1647e8923122a) (w 0x21c0f382290745 0xbc43141e78586 0x202440987cd03ce 0x246c1e2831d108a)) (q (w 0x21c1ad85411246 0x6e448c402f922e 0x2c46038a9c83cf 0x27bc11a80b5015e) (w 0xa0c14a82eb0672 0x79c017889d010e 0xdc037402f8286 0x96c16a82fe80df)))) (q (q (q (w 0x19bc33f826a8163 0x1a6c19b8b6683cf 0x1c603889308453 0x9441a88161030d) (w 0x18142e8859482c3 0xc6449343398796 0x238a1a8c49d09fa 0x114430e43c5874a)) (q (w 0xc0417d829506c6 0x1aec1c28b710426 0x35ca1c2c5ed0c36 0x7447141d783ae) (w 0xa1416643c781a2 0xf2618388e2859b 0x1d6405280f90131 0xc1c42e8d6b058a))) (q (q (w 0x2662e884d9079e 0x302015c4d90055 0x125400783bd08da 0x3061fa8cfc801f) (w 0x1d8444185ef11c5 0x13c43540f98a7e 0x1f144be86ef0612 0x22c0d643bd8d76)) (q (w 0x15ac0d383ad10ba 0x120422e80f9077a 0xbc4326865108da 0x26cc35d861d0a46) (w 0x17ac0c08335064a 0xebc26580c109b2 0x65c1d5408b840e 0xc1c432885d0eb2))))))) (q (q (q (q (q (q (w 0x22c41287cd0612 0x117426c86510c9a 0x81c26583cf1ad6 0x140408282448117) (w 0x33c415b88c3128a 0x21ac42e81ef0a7e 0xc24183886510da 0x25f450a87cd03e2)) (q (w 0x206c410882512e2 0xde40ec40f98d76 0x6d40708857083a 0x14fc28c856b1a5a) (w 0x219441b885d10aa 0x14fc0e4856a835b 0xc244328837035a 0x2ad44a241ad9366))) (q (q (w 0x217429f8cf10b46 0xc24183886510d6 0x25c44be8a1503e2 0x19ec0d687c50f92) (w 0x1a2413680f90d12 0x1aa404585950cf6 0x132c2e8863709b2 0x11b423b848108ba)) (q (w 0xebc06083cf1ad6 0x1662045c209040e 0x10142e8808b0bfa 0xd24478408b879e) (w 0x101443983090616 0xe2a045c4d90116 0x136404580c70b5a 0x2392045c4cb080a)))) (q (q (q (w 0x1014184830b0692 0x135404584d910ce 0xae26a802a8117 0xc2c04e824b11c9) (w 0xf3c01582070e22 0x136426a88670ba2 0x105c031844c8057 0x11c0228304813b)) (q (w 0x14402940c1880e 0x3e249800e80a3 0x25da029c4d90075 0x3e635d8c5b049e) (w 0x1c44115841f06a5 0x10b417d88570682 0x12f4082818d0862 0x2584678886b0b46))) (q (q (w 0x206c4b8897d07aa 0xe8c09b83250da6 0x14fc35d80f9034e 0x14c42e82c50eb2) (w 0x1aa443280c710e6 0x22c26585d109b2 0x35ac34b84ed0056 0x101a029c309079e)) (q (w 0x194c11982b51446 0xcc207cc7010cba 0x302029c0530956 0x4c36e405180a2) (w 0x1ac411783df015a 0x21cc0c188548027 0x69c04f83528183 0xfc422b83090182))))) (q (q (q (q (w 0x27e2d6853f07f2 0x36dc65983090181 0x101c042822b05f6 0x16b400f853f013e) (w 0x22c26c80af01c2 0x4c01586030996 0xc41e785950c0e 0x1aa42e883391486)) (q (w 0x290c01884d903aa 0x28d442e40138ba2 0x18c18484d90076 0x3512009c013043a) (w 0xb1469280e1013a 0x2194063809901f2 0xf3c01885910612 0x22c26a85d109b2))) (q (q (w 0x15fc344867b0996 0x8741df401f8026 0x26442e80e10f62 0x4c33d85d10076) (w 0x26200fc4d9003e 0x4c33d801f01e6 0x82400740138612 0x34b469a8a430672)) (q (w 0x17441e786a90026 0x4e198800f80a6 0x2bb42ca82990e3d 0x17441e786a90c06) (w 0x7e009800f00a6 0xd6a015c00f040d 0xefc02887010542 0x7c01587111486)))) (q (q (q (w 0xa5400980e301ee 0xf3c045800f009a 0x3e26a85d10c6e 0xbea009c0e304d5) (w 0x25f4650401f841a 0xc629f81708057 0x1d3201dc54712dd 0x1f3403440518086)) (q (w 0x186c40488131432 0x3241a5886280a7 0x1864202865680d3 0x87c435818516e2) (w 0xaf411c82410426 0x175c434830703fe 0x21ac30d80d6810b 0x22e43881930322))) (q (q (w 0x7fc3f7833f1055 0xd6c15182350b02 0x22e409f82830572 0x26635982cf052a) (w 0x2fc43981850275 0x96c2008d6a813b 0x174c18b81ed0482 0x142404e835b040e)) (q (w 0xaac1a688630666 0xbfc45c813f0582 0x21cc35982cf052a 0x27642e83070132) (w 0xe7204fcabb0fb9 0x30605f834d0666 0x27c04240c9860e 0xaa413e88550a12)))))) (q (q (q (q (q (w 0x96c0ff8279064a 0x614064832b063e 0x274142829310c6 0xbfc45c813f0932) (w 0x1a4435982cf052a 0x2174183809910e6 0x7b4165825a810b 0x30413c409d862e)) (q (w 0x2761028185013a 0xcc42e981ed1549 0x814431809d06b6 0x21cc04287ef0676) (w 0x22e417f82cf0132 0xc1c14a813f0d66 0x7b4052408590ba 0xa4c1ad816d0862))) (q (q (w 0x218c00085b9030a 0x27614a813f0676 0x219c27e87a514fd 0x27e34a806f0036) (w 0x87411c81ed05f5 0x2fc04f88630556 0xcc410385d3064a 0x8e204fc30706b6)) (q (w 0xbec0f680a58bae 0x218c1558299043a 0x4fc04f81850002 0x2144328307052a) (w 0x154c59740c190ba 0x35e1b18db710ae 0xa5415780c710e6 0xc1c0008863050a)))) (q (q (q (w 0xc6c19740e190ba 0x282410e825b0fde 0x30415780e105f6 0x44318285013a) (w 0xa5409f809f030a 0x2174183808510ca 0x87406b82fa813b 0xa8c13881ff0556)) (q (w 0x31c1428873013a 0x27c0c2800110c6 0xa5409f808510ca 0x219a042c85d060e) (w 0x215c1b483e909aa 0x3d4439812910aa 0x217418380c70556 0x215a04ec693010a))) (q (q (w 0x61427e8145082a 0x424388670b72 0x27204fc06f0036 0x217418380f50176) (w 0x9c404ec0c710e6 0xa5404f8863050a 0xd6c4348085020a 0x61205dc85d060e)) (q (w 0x142409d85b919da 0xa0c05f88730666 0xab4431827910aa 0xcec102827f046a) (w 0x34445c81270fde 0xc1c14a835b0176 0x29205dc08510ba 0x21541548217056a))))) (q (q (q (q (w 0xc1c1028c230a12 0x61410f83b4814b 0x1fbc05280ba8183 0x49c18382951172) (w 0x296042885d01a2 0xb4c10b82b51a21 0x30405288730572 0x22e409387ef040a)) (q (w 0xc1c14a809f01a2 0x2ec042810510ba 0x2ac45c87ee813f 0xae4063821701a2) (w 0x296183833b052a 0x30645c81270fdd 0xf5c2dc82db0309 0x285452484bd0d6e))) (q (q (w 0x1a4c5cb8553105e 0x61459740d790d2 0xacc086855306d2 0x2ec052887301c3) (w 0x21a40608865013a 0x48c42b8295050a 0x27c431833b0fde 0x35c042885d060e)) (q (w 0x4143f7812310ae 0x27405d80a510e6 0x21419d80c110ca 0x218c42e8307052a) (w 0x86206bc869013e 0x38414a82ef0bae 0x35c094804510ae 0x21cc0608865013a)))) (q (q (q (w 0x218c142833b014a 0xc1c14a8869013e 0x27605d808510ba 0x11610e80450479) (w 0x218c258801b09b9 0x209c5be8856813f 0x3444398181025a 0x20dc04f8aed037a)) (q (w 0x9042f582a7058e 0xd3401980250b32 0x2bc02287ef0556 0x27419882070ba6) (w 0xc1c04280bb064a 0xa9c14d404590ba 0x90410985790bd6 0x94190859b0b32))) (q (q (w 0x81c14988710066 0xce14a810b10d6 0x30404c80c910e5 0x90c00080d10066) (w 0x11418382950216 0xce2ea885d10c6 0xae410b828905f9 0x2640088235004a)) (q (w 0x21635982950506 0x27640f81e310d5 0x1424000869510da 0xa54060808a813f) (w 0x814012809c8117 0x1b5440d8a190116 0x21cc2f683330a12 0x27fc00080d1010a))))))))) (q (q (q (q (q (q (q (q (w 0x21b41a6803310d2 0x114438885d060e 0x27fa019c8630d2a 0xed2042c2430136) (w 0xd3c10f8011040a 0x27611882fc8117 0x85c154809f10a9 0x9e4439806d013a)) (q (w 0x1acc14a820505a6 0x21ca04ec33110d2 0x2740608099070a 0xcc4434808b10d6) (w 0x34435988b90066 0x21c414a88630002 0x21741838045010a 0x21cc0d18b308067))) (q (q (w 0xc9405281f70d26 0xcc4138826b10d2 0x1140428871052a 0x21741838033050a) (w 0x2f744bf8b968117 0x27634883928133 0x21a410385d519f5 0x21940638873013a)) (q (w 0x3d410e88b910aa 0x214019808b0556 0xc1c14a804510e2 0xce42e886d01da) (w 0x4bc111837d19d1 0x22e2658864810b 0xffc2cb409d818e 0x1a04264818704ee)))) (q (q (q (w 0x1a8c37386e90736 0x80c140409f8c22 0x90a057c177014b 0x50462486191ae2) (w 0x1e441b81b508ca 0x1be443880af02fa 0x151c1b183990736 0x1a8442b81b910ce)) (q (w 0x13b4308820d10c6 0x1d641ba8b61013e 0xffc12f40af86ee 0x2ee0bc8277021e) (w 0x2ec0b083970149 0xddc146809f017a 0x184405786e31a2a 0xdd45b086a30eb2))) (q (q (w 0x2ec0ba80068177 0xdd45b0809f015e 0xd2c4fb40078eb2 0x218c350800710aa) (w 0x6e4433854706c6 0x274106837710ae 0x1adc2dc83b6800f 0x1ae4379882f142a)) (q (w 0x5ec052409f8d02 0xe6434b809f0dd2 0x151c1ba8b6106c6 0xddc42b81b910ce) (w 0x1d6430886a3041a 0x2a4534409f800e 0x13b435c81b910ce 0xd8c04f83f30dc6))))) (q (q (q (q (w 0x219c2a3837516c2 0x1a8c1bb88570372 0x3204fc7590c22 0x834003809f013a) (w 0x94c0fb82e8800f 0x25f401d8a4f04b2 0xc74405880912da 0x21b4076887113fe)) (q (w 0x219c434869f0a8e 0x18dc047400d8372 0x1c04e8863001a 0x215c1ba836316c2) (w 0xa54166400786ee 0x342fd8102801b 0x20b44b9800b1052 0xd8c2678865173a))) (q (q (w 0x1aec1bb88570eb2 0x23e003887310d2 0x117410f836f0cb9 0x65c2dc89ff030a) (w 0x258441987cd165e 0x2764e1885515f2 0x61410f80ab1ab1 0x3404e8865165e)) (q (w 0x151c3ac837113a2 0xddc42b808f10ce 0x36003887306c6 0x1ec442a8277016d) (w 0x219c09a89c31ab2 0x1354220804d043e 0x16e42e089ff030a 0x285443486990d6e)))) (q (q (q (w 0x21cc2a98b9d105e 0xe541cc839b0116 0x1c00683630eb2 0x152006c37710ae) (w 0x11945e34055801e 0x1bfc00a88370b1e 0x258441887fb0486 0x186c43988670a8e)) (q (w 0x2154101886b10e2 0x21cc43385471386 0x270c42a8a9f001e 0x15426a88670a8e) (w 0xdd41b1800d041a 0x21cc1bb88570eb2 0x1e441b400d800e 0x80c0da8a9f0502))) (q (q (w 0x181c4e18a6910aa 0x13f42a386bb1632 0xc9c121405590c6 0x15443180ed049a) (w 0x1c439800d041a 0xdc43ac837710ae 0x56202ac36306ea 0x3402a8867099e)) (q (w 0x25cc2828be680ab 0x16d203cc80b0272 0x35cc378886b0c32 0x1e435b408f8d76) (w 0x1e634d886d01da 0x187c40d897d011d 0x22e41ac834d0a12 0x1e414a86bb03fe)))))) (q (q (q (q (q (w 0x21940b2887113fe 0x1e643488630036 0x6140da8d3f038d 0x13f41268a690b72) (w 0x15403c88670a8e 0x21cc35d800d10c6 0xddc3ac8857000e 0x1e1b180ed06ea)) (q (w 0x2a441c7400d8066 0x224202ac5c900fe 0x47a03cc11b0166 0x6fc2b6407f837e) (w 0x2444e6408f88ca 0x211a014c1cb0052 0x1c201bc845006e 0x1c61e389290b82))) (q (q (w 0xd444b98be70099 0x1a4c03886b71016 0x245a048c3c71252 0x246048809d89b2) (w 0x204c3e680350139 0x24a434980710d6e 0xd0c4414035878e 0x2444998035013b)) (q (w 0xd4073815e806b 0x27e1878916806b 0x24cc2b180350092 0x1c435b88130122) (w 0xd61e389290d26 0xd601a803d0ec1 0x6fc62484ff013d 0x24c401a884708ca)))) (q (q (q (w 0x1c4048893300be 0x2741e389290d26 0x134c1d280911266 0x37412a826a806b) (w 0x17e17380e4807b 0xd12038c53f165d 0x246448d892300f2 0x2440d280008123)) (q (w 0xa5417581730526 0x17e02f86cb006a 0xb421c80150101 0xc0c128832302fa) (w 0x1bfc0ef8279074e 0x5626d82e700be 0x54016c6370099 0x16e40c587a8802b))) (q (q (w 0x246403b814f0002 0x17e14a8015006a 0xcc451c802d0349 0x5404380e5064a) (w 0x3940e2805f0236 0x17e26c8015010e 0x154c0f0409189ae 0x464048891b113a)) (q (w 0x5404380e5064a 0x282401a805f0036 0x5413a875900ee 0x24448e89230662) (w 0x6c03b835f029e 0x5414a805f03d2 0x16fc0004015806a 0x246026803500bf))))) (q (q (q (q (w 0x39404ec3470639 0x3a448f802f1236 0x3b400e804d0122 0x4cc00a80ef0962) (w 0x1f1c047402f806a 0x2ba416189a91096 0x221c49a8ccd09fe 0x39c05f80550442)) (q (w 0x1bc00d8487002a 0x15601a8061053e 0x170402a801d1281 0x37407580b50012) (w 0x6c2dc802f002a 0x83a004c02d006a 0x24000401d852a 0x7448e4009806a))) (q (q (w 0x5407780090626 0xc446124009805e 0xb6065839c802b 0xbe43a81dd1135) (w 0xcec0ee815d1109 0x200c0e08016806b 0x7040db887480ab 0x2461998ae0811f)) (q (w 0x19bc157409f890e 0x5a40238db70602 0x6dc44d4047852a 0x34040d940a59006) (w 0x6a40db80348153 0x44c05280a90242 0xd626d8119023a 0xd445081c1005d)))) (q (q (q (w 0x46408e81130152 0x6f4442402f89b6 0xb3c1b3816b1092 0x524032802703ce) (w 0xbc26d81a701d6 0x11c20d8802806b 0x196073814901fa 0x22140de8cc51091)) (q (w 0x69c017803500ca 0x392052c4db0702 0x246408b8927013e 0x2be13b8b62813f) (w 0x37402a88b9013d 0x221405280bf01de 0x69c14a88a100ca 0xd401784db0702))) (q (q (w 0xa8c4fc80ae80cb 0x9bc15c8db706f6 0xa0c0a386b3010a 0x7ac3d04085852a) (w 0x4243853f039e 0x3a405f84d31106 0x39c14a8b591112 0x5ac02a808501ca)) (q (w 0x39c07780dd011e 0xd401784db034e 0x70448240558382 0x21603280550392) (w 0x2a4023841b102d 0x52407e80851986 0x69c03281c900aa 0xd401784db0702))))))) (q (q (q (q (q (q (w 0x22140738cc2806b 0x6240d481b70152 0x69c26d802f006a 0xd61858032805f) (w 0xbe01780478702 0x1ee405a83090285 0x31c26687c280ab 0x105c02a8d0700cb)) (q (w 0x1563dc8411083a 0x1e7439780650f71 0x134c21b405580aa 0x105c208841d00aa) (w 0x1960ea80558f72 0x98a042c3070f39 0xb6418a408f80de 0x29617c81ae813f))) (q (q (w 0x1ba054c12d06e5 0x19fc04640af9722 0x2ce0a6806e811b 0x1ba05bc2df00dd) (w 0x1a643df40bb962e 0x16e02d806e817b 0x1c0a060c2950811 0xd5c03740c98d22)) (q (w 0x35e34982648197 0x1ba070c30902ad 0x16fc13940c5818a 0x3a62dd83a081cb) (w 0x8a44128487115d 0x1cba079c06f0d76 0x50c3ce405580aa 0x1943dc80b500aa)))) (q (q (q (w 0xa4c103859a80ab 0xc24026879c80cb 0x304207cc1c30616 0x1fba07ec5d700e6) (w 0x40e26980f981f2 0x42e0ef875902b5 0x1fc00b8217010a 0x117440188170406)) (q (w 0x136c07e8241047e 0x1e540328075080e 0xee402a85b90b7a 0x1e5c05a83bb077e) (w 0x1aec2118704802f 0x7fc07e8081030e 0xc9410d80e704f2 0xeec3ce83b9016a))) (q (q (w 0x1074208852d082e 0x200c02a86cb0012 0x7243fc406589b2 0x3f408188170f86) (w 0x15434883b9016a 0x200c03283bb0f3a 0x40c0b340658012 0x107420884d900ca)) (q (w 0x13440b34065882e 0x1e5c03284fd1006 0x1074208805509b2 0x23243e84055882e) (w 0xc1c3ce82c5002e 0x40c3e180010b72 0x15426c8797077e 0x75400bc0b50776))))) (q (q (q (q (w 0x19610f82fa80ab 0x85c54f407f86ee 0xddc17d83a30103 0x5c07c4085825a) (w 0xc2c03388f0802f 0x2ac00b40b58612 0x1d411e4027804e 0x3354100875881f3)) (q (w 0x1f8c08840fd847a 0x31c43141039066 0x1a24270410d90e6 0x41417d830106c6) (w 0x25c4358821f0b6e 0x45e596810f92fa 0xbea08fc2090471 0xf12090c21d025e))) (q (q (w 0x81408a4123860e 0x1ea410f8a32822b 0x3f2094c5b9132e 0xac4108825b05aa) (w 0x87c11f823d0576 0x81413c40fd8b9e 0xaf411c40eb81d6 0x20941148008826b)) (q (w 0x2bc0488a0b11ca 0x12c403d893f0d76 0x34c1984091890e 0x136448c8091017e) (w 0x24602e85a10f52 0xc1c10e8a3311c9 0x5a057c0e71b56 0x90410e81130412)))) (q (q (q (w 0x284c1628a330292 0x2bc198830711ca 0x24f403a8091110a 0x1742dc87a90b7e) (w 0x2e94094405d8b42 0x22842a981170b72 0x47408981191006 0x12c403d893f0d22)) (q (w 0x24602e8937043e 0x228406581151231 0x44c08c83631006 0x7418082fd020a) (w 0x24dc10f86b1052a 0x16e408b40af80ba 0xaec450823f0aa6 0x24417d875d06ee))) (q (q (w 0x239449b821f0d22 0x24fc02e80af060e 0x33aa048c4b100f6 0x18403580170226) (w 0x24dc358821f0122 0x1860bf805d80ba 0x1ae17e81ed0471 0x263c4db82570d49)) (q (w 0x1aec2bd8b010de2 0x17e40fc858a8123 0x6e447040af8d3a 0x39e0ff82a28197) (w 0x37608980dd0581 0x642089c3090065 0x39a08bc21d025e 0x2382073c283053a)))))) (q (q (q (q (q (w 0x174493411d8c8e 0x29605282788253 0x73a02cc0d300b1 0x70445b412f85c2) (w 0x4e617b8230826f 0x8fa09dc2c30a1d 0xb0c039813b0102 0x4fe00d831880e7)) (q (w 0xeca0a0c12910cd 0x64332848f0142 0x6840b784b9097a 0x21a200cc91f020a) (w 0x33a082c8e70012 0x152067c06d0baa 0x21202ac01113e6 0x4b442b4085839a))) (q (q (w 0xaec15881b50cd6 0x1c09d83a3106e 0x50e42e81a70d66 0xe8a014c1510051) (w 0x36dc058414583be 0x239427e88f08163 0x248a0a6c8e10293 0x24720a8c95b09fa)) (q (w 0x218a0abc95109fa 0x144081415f941a 0x1b0c2f8828705e6 0x29c66f87c50f9a) (w 0x186c2b589a10f96 0x21f408f40a78b76 0x2ac2d883ed002e 0x15fc10f88c90e4e)))) (q (q (q (w 0x151c05340ab8d66 0xaec15880b0814f 0x2163598085025a 0x5c03e82010501) (w 0xbfc10b82d70cd6 0x1f6359812105f6 0x215a058c5d51afd 0x33c04a4103810a)) (q (w 0x25c1ba82b116e6 0x87c2e7857f015a 0x7340ad40958d62 0x8942cf814e812f) (w 0x15da056ca9f0c5a 0x33c401d8b01066a 0x17ba08fc69d0d76 0xe37f8a810006))) (q (q (w 0x52e483814b153d 0xe8c16480291631 0x77c1bb811905f6 0x18603088e48053) (w 0x56e50c897d11d9 0x18e0368063002d 0x159a0b0c00f10d1 0x4b403f416588d2)) (q (w 0x84c1c8808c80ff 0x4b40ad82fb0a6a 0x186c50c837705ea 0x15e02b8950811b) (w 0x24920adc1b911c5 0x1442d440cb8196 0x56c49940518b4e 0xe8c16a89d082b7))))) (q (q (q (q (w 0x89a0b3c37705fa 0x8e401387270d12 0x87c2e682c51466 0x23a436c88e4804f) (w 0x5b6330893e82d7 0x1acc09382d71289 0x5c62a388de82df 0x24620adc15b124d)) (q (w 0x12c47141738196 0x16047800482eb 0x56c00d80c70195 0x18c3b9407b80f6) (w 0x23e1bb85d9012e 0x25e29e819d0ad5 0x5de493800b11c5 0x59e10f86b102cd))) (q (q (w 0x22604485f717c5 0xca0bcc31911c5 0x18a005c3090016 0x7dc17a824105ae) (w 0x132c431806905c6 0xc242eb88550a06 0x219c4388085058a 0xc24183885d0016)) (q (w 0x34039883680d3 0x25d456a81b510aa 0x215c2a384cb02be 0x1a5c183885d00d2) (w 0x1aec36588710bae 0x1a6184800b10ce 0x2172039c3090115 0xcdc42a832d0206)))) (q (q (q (w 0x216184886500d2 0x33c03e8127002d 0x4c467781850bd6 0x3340a1800d004e) (w 0x1cc43180850a8e 0xcdc42e8855058a 0x219c0348325065a 0x21c443280ed0016)) (q (w 0x12c42e400b8612 0xc240058873060e 0x9e00383a28017 0x21ac121808d1659) (w 0x219434b811300fe 0x1a600586370612 0x27fa03ec3091665 0x4242dc82430156))) (q (q (w 0x151c0d5807310c6 0x1a442b807d10ce 0x18dc184886510aa 0x2ac07e40738016) (w 0x186c064407f8b9e 0x218c029831c810b 0x21cc1aa84cb0286 0x21b4076857b010a)) (q (w 0xbcc3fa405390ca 0xa9c2f582130b12 0x8240678599047a 0x14c43485d507a2) (w 0x151c03f886b0486 0x154036807d10ce 0x44c00386b30242 0x1cc0348857060e)))))))) (q (q (q (q (q (q (w 0xc24432800b0c6e 0xae01588088017 0xbf2029c06f0219 0x1ac410f80630172) (w 0x56202ac0fd00ca 0x2c258886709aa 0x1540c240638612 0x156184800d0226)) (q (w 0x1b4c43581eb1035 0x21540138325015a 0x3cc29f86bb034e 0x218c0af80c5090e) (w 0x3b434b8055001e 0x175c03186cb10da 0x2c0298113058a 0x1b64404400f8612))) (q (q (w 0x3c03186970d6e 0x23c42b40278016 0x28442a84f1023e 0x14fc35d89b31472) (w 0x44c16285d701da 0x4431816100a6 0x20244be880b12e6 0x3c35b88130f9a)) (q (w 0x21ac00580630d2e 0x24202ac309004e 0xb741948801091a 0x14fc35d80550142) (w 0x9c435857b015e 0x25cc50c897d0f9a 0x2024409816112da 0x435b88631016)))) (q (q (q (w 0x21b40768697001e 0x2c031830900a6 0x90c04a89fe801f 0x9e00783090226) (w 0x1adc40485cf07a9 0x2c0318697004e 0x154015886a80ab 0x18c34b86b700a6)) (q (w 0x2c013800f10e2 0x3e091800b8612 0x2a013c4db0015 0x3e007802b89a6) (w 0x3c005802700b9 0x9e26c800a801f 0x4ac02ac30703a1 0x18e09786d280bb))) (q (q (w 0x43c032c81b0f42 0x14fc18388e1029a 0x1aec00785630d2e 0x1541e480270256) (w 0x28cc04a4055804e 0x25cc031406981fa 0x18e27e86971352 0x2c03a821f00d1)) (q (w 0x2c26980550b9e 0x1a618388e880ab 0x1b60a2808105f5 0x121c032c1eb00c9) (w 0x1f619b82e280e7 0x238408e814900e5 0x158c35d86cb0d2e 0x15403483070a7e))))) (q (q (q (q (w 0xc1c2054069804e 0x2c01380690252 0xe202ec02700ba 0x10468b863d0fda) (w 0x258c0f78cf106fe 0x18c3d787c7105a 0x55c05b853f0002 0x154007891d1682)) (q (w 0x3e35d86cb004e 0x26cc00c806d1101 0x204c4b989710f9a 0x1adc1b1880b1012) (w 0x404162802700e2 0x2c34b853f01ca 0x211200cc05d001e 0x66c04181a71b16))) (q (q (w 0x220433783390306 0x1d64085866b0f02 0x246c06780b10342 0x28cc10b80190b7a) (w 0xb1401380750bae 0x1a5c29f80e50202 0x6602e800f0016 0x121c00084fd00c9)) (q (w 0x1aec34b853f0032 0x6c4d1400f801e 0x3e005800f0252 0x5cc29f80e50095) (w 0x3c095805700de 0x9c34b805d0702 0xa437f400f80aa 0x227c44183250296)))) (q (q (q (w 0x3b412680591472 0x2c09486cb0266 0x34c03e401986a2 0x85c0fb810b1106) (w 0xb1451982410162 0x16f42df89291262 0xd4403a80190b72 0x2c183817911c6)) (q (w 0x3c4958027122e 0x119401b401980aa 0xe8c15382c30c86 0x85c4988b610c36) (w 0x21dc3bd837703a6 0x4ac0e8815b1256 0x20443fd80190016 0xc1c02a86970d6e))) (q (q (w 0x2e9a014c027001e 0x1b0402182150e8e 0x44417981710046 0x5d430d8cb715ce) (w 0xa444f87610076 0x28644be87cd0ff6 0x1adc40488131022 0x2c09980ed0d2e)) (q (w 0x4ac02a892b125a 0x9c007830702b6 0x16fc025400b8032 0x4ac18381d10016) (w 0x9c007892b0032 0x11a005c02b00aa 0x1c44035400f89b2 0xa5410383cf0baa)))))) (q (w 0x26a00cc00b06b6 0xf1c43240238016 0x95400940278016 0x87400c40138016) (w 0x8f40f681688033 0x5a014c21d0472 0x4c14a835d0032 0x4e0058293040e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,9298240000218438557853),(2,1015915),(3,106115691118616),(4,12953264180),(5,53),(6,12819038232),(7,1744961),(8,131955824976004),(9,1876181),(10,210014103380027),(11,9798992004),(13,15100207189),(14,127003861770292),(15,1031430428681224244),(17,1892581),(19,125908443381784),(20,127556033740935),(22,4612154439521905385497),(23,4362502177),(24,2535563675180437673791798980804637),(25,12886147096),(26,12886147137),(30,1098968479300739124),(31,124832438029156795909070918),(34,132504037294104),(36,1062220261448663771869608583220),(38,12952928308),(39,309518561313305554164122075180),(40,7261375016956312401913240065785900),(41,83571205922840),(43,126458199507046),(45,436896998315253785),(47,62129319895125),(48,123158187999319),(51,1135024766794563636),(53,9076843023294444912804),(55,8322211925),(59,106115557081140),(60,1135023664799686749),(61,1139528361791193152),(67,139101174472756),(68,7708197100479039342841568797958221),(73,16912449560),(75,7261974251261949883228864740188192),(76,37783101282029215551029279),(78,4612194983466175578141),(79,1139516821147476115),(80,940940819941250617650820399181),(81,139103523487844),(82,6936714435726596800540),(83,279806489213199925878546759711),(84,87421308928086),(89,436896998315261972),(90,138552827412505),(93,12986944728738264948768),(94,14020088513049668362285),(96,1107991622749306932),(97,131956832239721),(99,16980287575),(100,68726859563102),(101,1013426472713093184),(104,14362001473),(106,139104327958615),(107,15385147564608570802221),(108,1035951623716372582),(109,1080987615895617623),(110,9076897068137562923060),(111,86321663205428),(112,37782843041128482003460121),(113,117107988783156),(114,522479686094930007),(115,16979959860),(116,108210888641608759284252750),(117,103364361756724),(118,548888),(119,117108257234996),(120,86321663090740),(122,117108525670452),(123,117107988668468),(124,127554490237081),(127,139103522553943),(130,1026875694917255192),(131,1139543209829449916),(132,3837359668178192695325),(135,227064654053463),(138,117108257103924),(139,14429511732),(141,954848891298914397),(142,963886881375584320),(146,4058752123909836103709),(149,138552828133500),(154,1085495065156305060),(155,12986944727088997343261),(156,860291443683680392),(157,869299194304897169),(158,117110941655092),(159,1013427578131193941),(160,123159664394264),(163,1139528367697264668),(166,9298167936027263213632),(167,127006546477231),(168,9298239993615932465245),(169,1585320401322631193),(170,7748189982017836973216184903639070),(171,9298194957618987671645),(173,963838496421363776),(174,1013427578130890780),(175,9298113859840010592280),(178,58492846981491014088483053172825792545),(179,1040437629412442271),(181,124830483214765866785366080),(182,123153624596567),(183,118210453405843),(187,963831899351597120),(188,1013427578130317376),(194,1035953268822188056),(199,1022658462396072986221040287822),(200,118208641286196),(202,106114013454471),(204,954846144130785364),(207,4612194978517433884692),(208,954847243776589908),(210,1080989267847356468),(226,106115556941876),(232,1139528367697559616),(235,4612194981816908103740),(236,12751986823),(237,1693478818444795988),(249,115465993126336620609208367),(250,2535576054278340768734262642180125),(254,1315079681447600132),(255,11611185204),(258,11074052148),(259,15369281588),(261,95118292983860),(278,13134644792563942072388),(282,1098981675117879348),(285,37783433390982036237852701),(291,32945590051500394952376348),(292,14020088505353087230043),(293,135252883775540),(294,4612154446120653176863),(307,1080950232232017972),(308,1098981675118133300),(309,1098976176620339252),(312,1098981675118002228),(316,103365100077108),(317,105558753935384),(321,16980549684),(322,16443416628),(328,1035953271506542656),(329,16443547700),(330,1466420),(331,1080990367291875392),(336,9445818460806795747517),(337,134153036398644),(338,139098758094900),(343,1098976177224319028),(345,623995531359238160629116338228),(348,139100905914420),(351,117110606028852),(352,9076897068137361604660),(359,135251675496500),(360,968361341596360756),(370,134698496589876),(371,139101174136884),(372,139101174267956),(374,118210453299252),(375,959364588843016244),(381,12752044182),(390,1031422181739896884),(393,689132665597231156),(398,25233858661),(408,15369142324),(414,125904350126132),(417,139098758258740),(418,5460799257900634308660),(419,113945870693662265891635229),(424,7896075727001489162325),(429,15369470004),(432,73752740007113499922038812),(438,139098758209588),(451,309516747924576128923100258336),(457,309520072839555492371090653213),(463,13208364209916567248934),(468,139098824826910),(472,16107044928),(481,4612194981816908087344),(498,4237311747681774479715133414076786582412017710),(517,1013427578131185728),(591,127555161415844),(660,116561118134297),(685,1139528366354497600),(756,11745353878),(767,13429788193594314162220),(792,1585329197751197713),(903,1751958533056086060),(925,3252517),(928,3252519),(937,14352044320389790793794),(939,14499618272979467206722),(940,12953575596),(943,633901471333153050184327233708),(944,117658348167263),(947,12987016787981905371153),(964,3318097),(968,14610298737421724516418),(998,3514721),(1001,15385052987366054699085),(1005,309521886228302928163606331430),(1008,3481959),(1020,37783211944482009554321440),(1021,3481969),(1030,13578406981846893895725),(1057,864775251229179968),(1063,5192920853160968421677524556570796),(1068,7221260810945623479514783197593604),(1071,1612349146651205670),(1117,127006345150599),(1150,15302557813),(1162,1080989269122424916),(1186,1107991623152009366),(1206,3416421),(1208,3383639),(1209,3416445),(1214,3383679),(1236,3416405),(1239,105563384610880),(1261,4612194981816908103728),(1264,262470492037476332793191841836),(1269,37783433336941040001228877),(1270,12751913095),(1292,3383655),(1308,68726456811580),(1325,309521886338924839761984585760),(1364,864776896871931929),(1369,12987070831177568067609),(1374,1855536379099578400),(1381,210013029638203),(1388,7822122132367738052740),(1394,138553766846531),(1411,4612194981816907989030),(1426,563007133730701341),(1431,68726456827966),(1439,1080990368634101844),(1454,954849988797194324),(1473,35062427860559644097486873),(1478,7121298999747663880337),(1496,4612122919274463871008),(1513,968379483134885918),(1518,1711436585461653564),(1521,107598678076773038438522948),(1523,1711436585461653596),(1554,210014103388219),(1571,37783211944482007742152735),(1572,4280113052794351124512),(1583,12544348966810663755801),(1592,194072191836261),(1593,1819512527936544812),(1620,107598678099293235598630948),(1623,127555161342105),(1642,127006345150630),(1655,4612172460519766794272),(1663,4612181467719021535264),(1687,1585320401457225760),(1713,13909394532861196697679),(1715,1540278906819698713),(1721,1720443784716410942),(1737,107598678058758090038738980),(1738,1720443784716410974),(1755,12819202207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691014 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2c432800911c5 0x140c0e280a48033 0x9a2015c00b0236 0x2c13540378016) (w 0xee005820a8073 0x9e2020c00b04e1 0x2c07a40438016 0x12e00580e2808f)) (q (w 0x7f202ac00b01ed 0x2c14140598016 0x18e005828480bb 0xa52032c00b0525) (w 0x2c04340698016 0x1c600582a280db 0x1da039c00b0549 0x2c15740778016))) (q (q (w 0x1fe00582b280fb 0xb3a040c00b0571 0x2c16840838016 0x21e00582e4810b) (w 0xba2045c00b05cd 0x2c177408d8016 0x2460058234811f 0xcf204ac00b0619)) (q (w 0x2c1a1409b8016 0x2ae0058344814b 0xdb2056c00b06c1 0x2c15f40af8016) (w 0x2de00582c08163 0x216205cc00b048d 0x2c06040c58016 0x33600581908183)))) (q (q (q (w 0x19a024c00b0091 0x2c0d240678016 0x136005804c819f 0x4f2018c00b0061) (w 0x2c06f40d38016 0x38e005831281bf 0x3ba079c00b05d9 0x2c0e240ef8016)) (q (w 0x3de005826681eb 0x7a078c00b01e1 0x2c103401f8016 0x26005800881fb) (w 0x81200ec00b0039 0x2c01741018016 0x40e00581fe805f 0xd6a01ec00b0079))) (q (q (w 0x2c198410b8016 0x3ae00580ea821b 0x39a06ec00b01b9 0x2c08b40e78016) (w 0x44e005824a8223 0x41208ac00b0229 0x3c400b400b8016 0x28641cf8c5e81e3)) (q (w 0x41640588091352 0x218c07185d30051 0x42c07e80131246 0x85c0354117821a) (w 0x5a035c5d30102 0x3f4032809b007a 0xce1c08032807b 0x502032c111007a))))) (q (q (q (q (w 0x43405f801b0166 0xbc08b8065004e 0x37c00b40278616 0x1960868069012a) (w 0x256162849f00ed 0x4c49188e10ba6 0x26e013810b01fa 0x44c477806b11e1)) (q (w 0x9c08580fd00d2 0x4ac04688e280d7 0x4c037806b0d66 0x1ae04d802701fa) (w 0x2f4c22e82a105fd 0x1aec623870114b6 0x1a6c365832500d2 0x21ec28488ef0ba6))) (q (q (w 0x2394554809b00d6 0x1acc089885d00ca 0x9c088803d0216 0x2aa4059406b899e) (w 0x25447188e510ba 0x174c014803d00ca 0x43405f810b01fa 0xec4035809b004e)) (q (w 0x25420540b3804e 0x42c07e80130ba6 0x9e059806b004e 0x2cc013801b1261) (w 0x4e2013c09b00d6 0x17540144025804a 0x42c07e8035007a 0x9400840298702)))) (q (q (q (w 0x1a410b808305fa 0xa5c59240118d66 0x21ec008808111e2 0x444089806511c2) (w 0x3f401180130d66 0x18dc0858325021a 0x742008c029004e 0xa407e8013011a)) (q (w 0x66400f40258022 0x1dc1588217046e 0x42c07e801311c2 0x28e200fc029021a) (w 0x24ac47183510b7e 0x17c0cf8936807b 0x42c1928023007a 0xa4013810d017e))) (q (q (w 0x4c00880250256 0x4fc2054023803e 0x4401480130046 0xdac6124011803e) (w 0x2c404880168027 0x134c01a401f80c6 0x9608080388047 0x342013c06300aa)) (q (w 0x49c05b40298046 0x44401380170096 0x238c359806300d2 0x238a014c02911c2) (w 0xec6db403d81a2 0x4b404282ff002e 0xee08886b300d2 0x12e0578073002d)))))) (q (q (q (q (q (w 0x2e2032c4d310b9 0x33fc6778bb1051e 0x23c40d88547188e 0xec0258897029a) (w 0x444472849d02c6 0xa4410f82fc8077 0x1a45c1810906c6 0x412035c0110d2a)) (q (w 0x202c3e9802d03ea 0x39c35b8c4911e2 0x36dc474829104ba 0x33417f8213043e) (w 0x151c29c889717a6 0x2aa443d84ff00d6 0x237447280650076 0xa434a802311ce))) (q (q (w 0x8e00886b300d2 0x12c6db80a913d9 0xf2014c0e700e6 0x1b408340238046) (w 0xee0808042805b 0x1acc0888113003d 0x24431801f80d2 0x5c02a803a807b)) (q (w 0x15600f80228077 0x2444a2804b15b1 0x1acc088808b01ce 0x12e036800900d2) (w 0x8c0438055124a 0x4040b7801680ab 0x132032c1110206 0x194015815318e2)))) (q (q (q (w 0xae008891b0222 0x7c01580f31139 0xae011803d00aa 0x246201dc0b10075) (w 0x7e011802b003e 0x87c04981850499 0x19442b82fd011a 0x1a435980f3000e)) (q (w 0x1e008800901da 0x134021863701ed 0xae07a811100ca 0x54c4518be71159) (w 0x202c40989730f9a 0x33c35b403d8022 0x1e40268637007a 0x1c34a849d0056))) (q (q (w 0x37c07840078022 0x1c02e804a8057 0x8c00f80f3093a 0x1342e08392800f) (w 0x10c49f802b110a 0x4440898065011a 0x24d447d89390d66 0x7c34a8023000e)) (q (w 0x27402640078022 0x44496892911ee 0x13cc0c78790803f 0x49422f84631012) (w 0x15ec30d80a70d6e 0x24ac0618931113e 0x87445d802d032a 0x1b4073803b0eb2))))) (q (q (q (q (w 0x220c0dd801f1266 0x1a4c49688f701a6 0x1a41c080191252 0xc01e402b8022) (w 0x1344418637063a 0x24a40958351003e 0xe0400c802b122e 0x440038023124e)) (q (w 0x227c31888468007 0x24c403680290276 0x7e0738759005a 0x27c3b38b8d108d) (w 0x12407d84ff0ec2 0x204c3e6801f1106 0x1d640168931063a 0x1b404580e70122))) (q (q (w 0xac48b800300ba 0x64494892700d2 0x8c0048381000e 0x7ec2ff40038022) (w 0xf040628d9317c6 0x1f9c01f83d7080e 0x1d4c22e873b0e82 0x15ac2eb80750f22)) (q (w 0x1f3404b81371a5e 0x204c4b689711432 0x76c2bd880b1012 0x14037853f0b7a) (w 0x3fc349802f01aa 0x12c406380a5028e 0x4040d040058022 0x1ac407183010072)))) (q (q (q (w 0x1402b801d043e 0x14c2ad80c700d2 0x17403780ed0962 0x32ba002c0030126) (w 0x23c10b82b50bae 0x5942b4400780d2 0x284639804f0f12 0x18944b980d70f9a)) (q (w 0x202c40983650bba 0x15ec35b8b2f0192 0x1a4435d853f0b7a 0x7e1c380008033) (w 0x7c43480071235 0x644a38887005e 0x1a4429f823b01da 0x5a00cc0110d76))) (q (q (w 0x74358811501ba 0x440318941003f 0x87c03f8cd48047 0x253a014c88900d2) (w 0x3bc0148007003e 0x14fc11d86cb00c6 0x2ea003c6bb0d22 0x246c087802f0f8a)) (q (w 0x7e008853f1282 0x55c5d883830ff1 0xa634886cb0a7e 0x684015c10101f1) (w 0x17343e283010176 0xa4087821f0d62 0xa629f8069005e 0x544087802f1579))))))) (q (q (q (q (q (q (w 0x14fc0038029129e 0x3417e40078d96 0x21ac10f86b100d2 0x26ba003c019000e) (w 0x4447385bd0002 0xc040158842801b 0x23a410f86b10b9a 0x23bc42e8069001a)) (q (w 0x160018005000e 0x1e25880c70169 0xc002806f0a52 0x1f415a875e801b) (w 0x21ec30c8047011e 0x16f407080c90bae 0x239c03486cb0a7e 0x66008806311d6))) (q (q (w 0x23c03e82b5109d 0x1f14559887b008e 0x64474816b0b9a 0x1b2c001853f00c6) (w 0x4d200cc01100d2 0x87c66a8db70206 0x16c2dc8291112e 0x23bc00c88e1023a)) (q (w 0x1425880690616 0x3436587010006 0x31c04940058022 0x31c478400d8006) (w 0x12c406380668033 0x1602680048053 0xae00880a31291 0x32016c10f00ad)))) (q (q (q (w 0xb2003c003000e 0xc7440484b101ca 0x12c4015800711fa 0x4400280030a7e) (w 0x8c34880e4800f 0x36008853f10d2 0x2844f080bd04f5 0x17745ee82491596)) (q (w 0x25cc4be87cd051e 0x204c6b18b2f0192 0xc742e0880b1012 0x3b424e86bb0a7e) (w 0xc00685ed0d32 0x239a006c007000a 0x359a011c0110616 0x27840aa80d70cd2))) (q (q (w 0x2f741248acb0142 0x25f43e6828f0bba 0x2cbc064897312e2 0x202c40488131ac6) (w 0x14fc572831d0b82 0x17b434c86bb0d96 0x34011802d8022 0x3600380050006)) (q (w 0x239c48d805f003d 0x43c59f401f8022 0x170440480010192 0x7c31b853f063a) (w 0x140018007001a 0x340148002801b 0xc40698854803f 0x3b4005886d0b82))))) (q (q (q (q (w 0x8e00880090702 0x33c0698031110d 0x441c088ff1286 0x18dc0018023005a) (w 0x7e00f800d000a 0x57c0cf80bf0155 0x241c0800b10c6 0x2004c0110d96)) (q (w 0xb4008891b019e 0x7c00380090c6e 0x160018005001a 0x1e002816d0005) (w 0x26001800500c1 0x2b4004400b809a 0x1adc1a38885008e 0x18c49c88fb0b82))) (q (q (w 0x24d4003800b0d32 0x2003c011000a 0x1c48c800b0b82 0x440018005126a) (w 0x16f434980888003 0x1626780008007 0x158c00280d102ed 0x76407140078002)) (q (w 0x39c0408db70082 0x17a4034812b010e 0x19c00c40098232 0x12c42b180cb00f6) (w 0x1354000400b8036 0x11426d8000801b 0x102a00cc30b0702 0x1c258800d009a)))) (q (q (q (w 0x200cc0190002 0xd400c800701b6 0x1e00c83b10702 0x34400084d10065) (w 0x276c1c681d68033 0xe241e1401f800e 0x7c1c18007003e 0x661858018803f)) (q (w 0x8e387873900b1 0xa6003861b10bd 0x7cc00a80210045 0x1fd4418822d1952) (w 0x28643f0826112da 0x1f6c0148b070fba 0x17b434886bb0c36 0xc1f24021800e))) (q (q (w 0x1aec47b896d12e6 0x186c009828b093a 0x2a444f854d0aaa 0x84c6b9836305f6) (w 0x24a42e0892d0042 0x36540bc8069004e 0x42b1800502b6 0xe00880070032)) (q (w 0x18fc3c289eb0ead 0xc3ee87f701d2 0x2a444f85550a9a 0x35cc6ca836305f6) (w 0x1a401386bb0bda 0x15ec30d88f702f2 0x170449680210426 0x140ad8929000e)))))) (q (q (q (q (w 0x4400080190ac6 0x7dc19280368007 0x25b44b98ca917ba 0x17b434c8003105a) (w 0x158c0ad80071252 0x1a4000817900c6 0xe00880050032 0x1dc060810300e1)) (q (w 0x24ac0a7821f0d62 0x5e403180690006 0x6400288e30002 0xea42a980e48007) (w 0x24c02980c70012 0x1c34980010036 0xc2c00184b10056 0x1600180010016))) (q (q (w 0x26001800b0001 0x3740718025002d 0x241c08035003a 0x1402b80690d62) (w 0x400d84b1010e 0x59c5ae40058006 0x135c48d4009821e 0xd400080030036)) (q (w 0x262005c0110702 0x68444e80eb064a 0x1ac410f83010232 0x2c00f800f01b2) (w 0x1c1c0803500d2 0x14001801b0962 0x54028400b8002 0x247c30d857b101a)))) (q (q (w 0x25cc5ee8a1912da 0x20443fd81f31016 0x25f448d85ed0d76 0x1434886b71012) (w 0x1c31b800d122a 0x4400180010036 0x3c00480d8801f 0x20240ae80f503ca)) (q (w 0x23cc48d86b7068e 0x34205891f122a 0x6c00286910016 0x12c400386370002) (w 0x110006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h60 h63 h64 h81 h84 h91 h100 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2691014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z921 84),(R u108 (R u100 Z1859 100) 108),Z2778⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u100 Z2056 100),(R u121 Z2939 121)⟩,⟨⟨Z510,Z4088,Z510,Z510⟩,(R (R u91 Z1391 91) u92 92),Z2343,(R (R Z3313 u124 124) u127 127)⟩,⟨Z720,Z1606,(R Z2537 u81 81),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z972 84),(R u101 (R Z1904 u69 69) 101),(R u63 Z2814 63)⟩,⟨⟨Z403,Z3972,Z403,Z403⟩,(R u85 Z1170 85),(R Z2138 u44 44),(R u57 Z2956 57)⟩,⟨⟨(R u91 Z548 91),Z4119,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1488 85),Z2369,Z3412⟩,⟨Z774,Z1648,Z2594,Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3903,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u84 Z1041 84) u92 92),(R u37 Z1959 37),(R Z2881 u64 64)⟩,⟨⟨Z463,Z4009,Z463,Z463⟩,Z1223,(R u108 Z2200 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u108 Z598 108),Z4141,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1529,Z2389,Z3501⟩,⟨Z793,Z1712,(R u60 Z2658 60),Z3752⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3927,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u21 Z1078 21),Z2020,(R u57 Z2917 57)⟩,⟨⟨Z492,Z4068,Z492,Z492⟩,(R u28 Z1300 28),(R u37 Z2278 37),Z3205⟩,⟨(R Z670 u69 69),Z1551,(R Z2429 u127 127),Z3569⟩,⟨Z816,(R u100 Z1796 100),(R u37 (R u21 Z2720 21) 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z925 84),(R u37 Z1875 37),Z2793⟩,⟨⟨Z334,Z3954,Z334,Z334⟩,(R u21 Z1133 21),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨Z519,Z4092,Z519,Z519⟩,(R u60 (R u28 Z1410 28) 60),Z2348,Z3319⟩,⟨Z724,(R u28 Z1611 28),Z2562,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1016 84),(R u37 Z1910 37),Z2829⟩,⟨⟨(R u1 Z408 1),Z3976,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1192,(R Z2143 u44 44),(R u121 Z2980 121)⟩,⟨⟨(R u91 Z555 91),Z4125,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1507,Z2374,Z3425⟩,⟨Z780,Z1656,(R Z2616 u59 59),Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3909,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1053 21),(R u37 Z1969 37),Z2890⟩,⟨⟨Z471,Z4037,Z471,Z471⟩,Z1228,(R u108 Z2250 108),(R u121 Z3150 121)⟩,⟨⟨(R Z612 u92 92),Z4146,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1536,(R u63 Z2394 63),Z3517⟩,⟨Z797,(R Z1735 u36 36),(R u84 Z2677 84),Z3760⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3932,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1085 21),(R Z2034 u36 36),(R u57 Z2926 57)⟩,⟨⟨Z498,Z4072,Z498,Z498⟩,(R Z1335 u92 92),(R u101 Z2311 101),Z3209⟩,⟨Z681,(R u63 Z1563 63),(R (R Z2458 u44 44) u64 64),Z3602⟩,⟨Z822,(R u100 Z1800 100),(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z934 u81 81),(R u101 Z1890 101),Z2797⟩,⟨⟨(R Z349 u69 69),Z3959,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1156 85),(R u121 Z2093 121),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z539,Z4096,Z539,Z539⟩,(R u21 Z1449 21),Z2356,Z3325⟩,⟨Z747,Z1634,Z2574,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1022 84),(R u101 Z1934 101),Z2851⟩,⟨⟨(R u65 Z437 65),Z3987,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u84 Z1213 84),Z2170,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z560,Z4129,Z560,Z560⟩,Z1515,Z2378,Z3439⟩,⟨Z784,(R u37 (R u1 Z1666 1) 37),Z2642,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u101 Z1986 101),Z2901⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R u121 Z1268 121),(R u108 Z2256 108),(R Z3180 u64 64)⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,Z1540,Z2400,Z3525⟩,⟨Z808,(R u100 Z1754 100),(R u100 Z2685 100),Z3773⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3936,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1105 85),Z2045,(R u121 Z2931 121)⟩,⟨⟨Z502,Z4077,Z502,Z502⟩,Z1339,Z2332,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z698,(R u91 Z1580 91),(R u108 Z2474 108),Z3611⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,Z2766,Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,(R u84 Z968 84),(R u101 Z1895 101),Z2806⟩,⟨⟨Z366,Z3967,Z366,Z366⟩,(R u85 Z1166 85),(R u121 Z2106 121),(R u57 Z2951 57)⟩,⟨⟨(R u91 Z544 91),Z4115,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1478 85),Z2362,Z3333⟩,⟨Z765,Z1641,Z2590,Z3689⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,(R (R u84 Z1037 84) u92 92),(R u101 Z1940 101),Z2860⟩,⟨⟨(R u65 Z446 65),Z3999,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,(R (R Z2193 u44 44) u59 59),Z3105⟩,⟨⟨(R u28 Z571 28),Z4135,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1520,(R u63 Z2385 63),Z3488⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),Z2647,Z3735⟩⟩,⟨⟨⟨Z146,Z3920,Z146,Z146⟩,(R u85 Z1073 85),(R u101 Z1999 101),Z2909⟩,⟨⟨Z484,Z4046,Z484,Z484⟩,(R u121 Z1280 121),(R u108 (R u100 Z2264 100) 108),(R Z3184 u64 64)⟩,⟨⟨Z656,Z4159,Z656,Z656⟩,Z1544,Z2412,Z3559⟩,⟨Z812,Z1782,Z2700,Z3782⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,(R u85 Z1109 85),(R u100 Z2050 100),(R u121 Z2935 121)⟩,⟨⟨Z506,Z4084,Z506,Z506⟩,(R u91 Z1387 91),Z2339,Z3305⟩,⟨Z712,Z1587,Z2488,Z3632⟩,⟨Z901,(R u108 (R u100 Z1853 100) 108),Z2771,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z922 84),(R u108 (R u100 Z1861 100) 108),Z2790⟩,⟨⟨(R Z298 u69 69),Z3951,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,Z2061,(R u121 Z2940 121)⟩,⟨⟨Z511,Z4089,Z511,Z511⟩,(R (R u91 Z1392 91) u92 92),Z2345,(R (R Z3315 u124 124) u127 127)⟩,⟨Z721,(R u28 Z1607 28),Z2541,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z979 91),(R u37 Z1906 37),(R u63 Z2815 63)⟩,⟨⟨Z404,Z3973,Z404,Z404⟩,(R u85 Z1171 85),(R Z2139 u44 44),(R u121 Z2977 121)⟩,⟨⟨(R u91 Z550 91),Z4120,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1496,Z2371,Z3415⟩,⟨Z775,(R Z1653 u92 92),Z2600,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3905,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1045 21),(R u37 Z1960 37),(R Z2884 u64 64)⟩,⟨⟨Z466,Z4013,Z466,Z466⟩,(R u84 Z1225 84),(R u108 Z2201 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u108 Z600 108),Z4142,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1530,(R u63 Z2390 63),Z3503⟩,⟨Z794,Z1729,(R (R Z2670 u20 20) u36 36),Z3756⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3929,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,(R u21 Z1080 21),Z2025,(R u57 Z2923 57)⟩,⟨⟨Z495,Z4069,Z495,Z495⟩,Z1313,Z2299,Z3206⟩,⟨Z671,Z1553,Z2435,Z3570⟩,⟨Z817,(R u100 Z1797 100),(R u101 (R u85 Z2736 85) 101),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,(R u37 Z1879 37),Z2794⟩,⟨⟨Z335,Z3955,Z335,Z335⟩,(R u21 Z1140 21),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨Z521,Z4093,Z521,Z521⟩,(R u60 (R u28 Z1413 28) 60),Z2349,Z3321⟩,⟨Z727,(R u28 Z1612 28),Z2563,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1018 84),(R u37 Z1911 37),Z2838⟩,⟨⟨(R u1 Z414 1),Z3977,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,(R u108 Z2156 108),(R u121 Z2981 121)⟩,⟨⟨Z556,Z4126,Z556,Z556⟩,Z1510,Z2375,Z3427⟩,⟨Z781,(R Z1657 u92 92),(R Z2618 u59 59),Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3910,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1057 21),(R u37 Z1970 37),Z2894⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,(R u57 Z1254 57),(R u108 (R u100 Z2251 100) 108),Z3158⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1537,Z2395,Z3519⟩,⟨Z804,(R u100 Z1750 100),(R u100 Z2679 100),Z3761⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3933,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1102,(R u100 Z2042 100),(R u57 Z2928 57)⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,(R Z1336 u92 92),Z2325,Z3210⟩,⟨Z684,(R u63 Z1569 63),(R (R Z2460 u44 44) u64 64),Z3603⟩,⟨Z825,(R u100 Z1801 100),Z2753,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,(R u101 Z1891 101),Z2802⟩,⟨⟨(R Z352 u69 69),Z3961,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u91 Z541 91),Z4099,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u21 Z1452 21),Z2358,Z3327⟩,⟨Z748,Z1635,Z2586,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1027 84),(R u101 Z1937 101),(R Z2856 u127 127)⟩,⟨⟨(R u65 Z440 65),Z3990,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u84 Z1214 84),Z2185,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,Z1516,Z2381,Z3449⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),Z2644,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u101 Z1987 101),Z2906⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R u121 Z1271 121),(R u108 (R u100 Z2258 100) 108),(R Z3181 u64 64)⟩,⟨⟨Z648,Z4154,Z648,Z648⟩,Z1541,(R u63 Z2401 63),Z3534⟩,⟨Z809,Z1755,(R u84 Z2686 84),Z3776⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3938,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u85 Z1106 85),Z2046,(R u121 Z2932 121)⟩,⟨⟨Z503,Z4081,Z503,Z503⟩,(R Z1340 u92 92),Z2333,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z700,Z1582,Z2475,Z3613⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),Z2767,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z969 84),(R u101 Z1896 101),(R u63 Z2811 63)⟩,⟨⟨Z395,Z3968,Z395,Z395⟩,(R u85 Z1167 85),(R u121 Z2109 121),(R u57 Z2952 57)⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,(R u85 Z1481 85),Z2365,Z3337⟩,⟨Z771,Z1642,Z2591,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3897,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u84 Z1038 84),(R u101 Z1941 101),Z2862⟩,⟨⟨(R u65 Z447 65),Z4001,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u84 Z1219 84),(R (R Z2194 u44 44) u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u28 Z577 28),Z4136,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1521,Z2386,Z3491⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),Z2648,Z3737⟩⟩,⟨⟨⟨Z152,Z3923,Z152,Z152⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2000 101),Z2910⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,Z1288,(R u108 (R u100 Z2267 100) 108),Z3198⟩,⟨⟨Z660,Z4163,Z660,Z660⟩,Z1545,Z2417,Z3560⟩,⟨Z813,Z1785,(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩,⟨⟨⟨Z288,Z3946,Z288,Z288⟩,(R u85 Z1110 85),Z2051,(R u121 Z2936 121)⟩,⟨⟨Z507,Z4085,Z507,Z507⟩,(R (R u91 Z1388 91) u92 92),Z2340,Z3306⟩,⟨Z715,(R u91 Z1591 91),(R u57 Z2490 57),Z3635⟩,⟨Z902,(R u108 (R u100 Z1855 100) 108),Z2774,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z923 84),(R u108 (R u100 Z1862 100) 108),Z2791⟩,⟨⟨Z305,Z3952,Z305,Z305⟩,(R u21 Z1130 21),Z2064,(R u121 Z2941 121)⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,(R u91 Z1393 91),Z2346,Z3317⟩,⟨Z722,Z1608,Z2547,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z980 91),(R u37 Z1907 37),(R u63 Z2823 63)⟩,⟨⟨Z405,Z3974,Z405,Z405⟩,Z1180,(R Z2140 u44 44),(R u121 Z2978 121)⟩,⟨⟨Z551,Z4122,Z551,Z551⟩,Z1500,Z2372,Z3420⟩,⟨Z776,(R Z1654 u92 92),Z2606,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3907,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1048 21),(R u37 Z1961 37),(R Z2885 u64 64)⟩,⟨⟨Z469,Z4035,Z469,Z469⟩,(R u84 Z1226 84),(R u108 Z2203 108),(R u121 Z3137 121)⟩,⟨⟨Z602,Z4143,Z602,Z602⟩,Z1532,Z2391,Z3505⟩,⟨Z795,Z1732,Z2674,Z3758⟩⟩,⟨⟨⟨Z178,Z3930,Z178,Z178⟩,(R u21 Z1081 21),Z2031,(R u57 Z2924 57)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,Z1331,(R u101 Z2304 101),Z3207⟩,⟨Z674,(R u63 Z1557 63),Z2444,Z3582⟩,⟨Z819,(R u100 Z1798 100),(R u101 (R u85 Z2742 85) 101),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,(R u37 (R Z1888 u5 5) 37),Z2795⟩,⟨⟨Z336,Z3956,Z336,Z336⟩,(R u21 Z1142 21),(R u57 Z2076 57),(R u121 Z2945 121)⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,(R u28 (R (R Z1415 u20 20) u27 27) 28),Z2351,Z3322⟩,⟨Z730,(R u28 Z1617 28),Z2565,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1019 84),(R u37 Z1913 37),Z2839⟩,⟨⟨(R u1 Z420 1),Z3979,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1202,(R u108 Z2158 108),(R u121 Z2982 121)⟩,⟨⟨(R u91 Z557 91),Z4127,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1513,Z2376,Z3430⟩,⟨Z782,(R Z1658 u92 92),(R Z2619 u59 59),Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),Z2899⟩,⟨⟨Z474,Z4040,Z474,Z474⟩,(R Z1256 u27 27),(R u108 Z2253 108),Z3166⟩,⟨⟨(R Z643 u5 5),Z4149,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1538,(R u63 Z2398 63),Z3521⟩,⟨Z806,(R u100 Z1751 100),(R u84 Z2680 84),Z3762⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3934,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u85 Z1103 85),(R u100 Z2043 100),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z500,Z4074,Z500,Z500⟩,(R Z1337 u92 92),Z2329,(R u63 Z3226 63)⟩,⟨Z687,(R u63 Z1573 63),(R (R Z2461 u44 44) u64 64),Z3608⟩,⟨Z828,Z1808,Z2764,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z957 u20 20) u27 27),(R u101 Z1892 101),Z2803⟩,⟨⟨Z353,Z3964,Z353,Z353⟩,(R u85 Z1158 85),(R u121 Z2100 121),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z542,Z4100,Z542,Z542⟩,(R u21 Z1458 21),Z2359,Z3328⟩,⟨Z749,Z1636,Z2588,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1028 84),(R u101 Z1938 101),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z441 65),Z3995,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u84 Z1215 84),Z2188,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z566,Z4133,Z566,Z566⟩,Z1518,Z2382,Z3458⟩,⟨Z786,(R u37 (R u1 Z1677 1) 37),Z2645,Z3722⟩⟩,⟨⟨⟨Z139,Z3918,Z139,Z139⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z2907⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,(R u121 (R u91 Z1274 91) 121),(R u108 (R u100 Z2260 100) 108),(R Z3182 u64 64)⟩,⟨⟨Z650,Z4155,Z650,Z650⟩,Z1542,(R u63 Z2402 63),Z3545⟩,⟨Z810,Z1758,(R u100 (R u84 Z2689 84) 100),Z3778⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3940,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u85 Z1107 85),(R u100 Z2048 100),(R u121 Z2933 121)⟩,⟨⟨Z504,Z4082,Z504,Z504⟩,(R u91 Z1381 91),Z2335,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z701,(R u91 Z1584 91),Z2476,Z3619⟩,⟨(R u21 (R u1 Z849 1) 21),(R u108 (R u100 Z1849 100) 108),Z2768,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 (R u84 Z970 84) 91),(R u101 Z1898 101),Z2812⟩,⟨⟨Z400,Z3970,Z400,Z400⟩,(R u85 Z1168 85),Z2117,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z546 91),Z4117,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1482 85),Z2367,Z3339⟩,⟨Z772,Z1646,Z2592,Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3898,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R u84 Z1039 84) u92 92),Z1957,Z2865⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,(R u84 Z1221 84),(R (R Z2195 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨(R Z587 u44 44),Z4137,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1524,Z2387,Z3493⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),(R u60 Z2649 60),Z3742⟩⟩,⟨⟨⟨Z172,Z3925,Z172,Z172⟩,Z1076,Z2011,Z2911⟩,⟨⟨Z488,Z4065,Z488,Z488⟩,(R u28 Z1289 28),(R (R u108 Z2272 108) u124 124),Z3199⟩,⟨(R Z668 u69 69),Z1546,Z2421,Z3563⟩,⟨Z814,(R Z1787 u36 36),(R u37 (R u21 Z2716 21) 37),Z3786⟩⟩,⟨⟨⟨Z290,Z3947,Z290,Z290⟩,(R u85 Z1111 85),Z2052,(R u121 Z2937 121)⟩,⟨⟨Z508,Z4086,Z508,Z508⟩,(R (R u91 Z1389 91) u92 92),Z2341,Z3310⟩,⟨Z718,(R u91 Z1596 91),Z2511,Z3637⟩,⟨(R Z904 u20 20),(R u100 Z1857 100),Z2776,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u84 Z924 84),(R u100 Z1867 100),Z2792⟩,⟨⟨Z331,Z3953,Z331,Z331⟩,(R u21 Z1131 21),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨⟨Z516,Z4091,Z516,Z516⟩,(R u60 (R u28 Z1407 28) 60),Z2347,Z3318⟩,⟨Z723,Z1609,Z2553,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z982 91),(R u37 Z1908 37),(R u63 Z2824 63)⟩,⟨⟨Z406,Z3975,Z406,Z406⟩,Z1182,(R Z2141 u44 44),(R u121 Z2979 121)⟩,⟨⟨(R u91 Z554 91),Z4124,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1504,Z2373,Z3424⟩,⟨Z777,(R Z1655 u92 92),(R Z2615 u59 59),Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3908,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1052 21),(R u37 Z1962 37),Z2889⟩,⟨⟨Z470,Z4036,Z470,Z470⟩,(R u84 Z1227 84),Z2222,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z606 108),Z4144,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1533,(R u63 Z2392 63),Z3506⟩,⟨Z796,(R Z1734 u36 36),(R u100 Z2676 100),Z3759⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3931,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u21 Z1083 21),(R Z2033 u36 36),(R u57 Z2925 57)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,Z1334,(R u101 Z2307 101),Z3208⟩,⟨Z678,(R u63 Z1562 63),(R (R Z2456 u44 44) u64 64),Z3598⟩,⟨Z820,(R u100 Z1799 100),(R u101 (R u85 Z2745 85) 101),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z929,(R u101 Z1889 101),Z2796⟩,⟨⟨(R Z348 u69 69),Z3957,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z2946⟩,⟨⟨(R Z533 u27 27),Z4095,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1447,Z2353,Z3323⟩,⟨Z746,(R Z1630 u64 64),Z2567,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1021 84),(R u101 Z1933 101),Z2842⟩,⟨⟨(R u65 Z434 65),Z3983,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1203 u20 20),Z2168,(R u121 Z3039 121)⟩,⟨⟨(R u91 Z558 91),Z4128,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1514,Z2377,Z3432⟩,⟨Z783,Z1659,Z2641,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u37 Z1972 37),Z2900⟩,⟨⟨Z475,Z4041,Z475,Z475⟩,(R u121 (R u91 Z1265 91) 121),(R u108 (R u100 Z2254 100) 108),(R Z3179 u64 64)⟩,⟨⟨Z645,Z4150,Z645,Z645⟩,Z1539,(R u63 Z2399 63),Z3524⟩,⟨Z807,(R u100 Z1752 100),(R u100 (R u84 Z2683 84) 100),Z3763⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3935,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u85 Z1104 85),(R u100 Z2044 100),(R u121 Z2930 121)⟩,⟨⟨Z501,Z4075,Z501,Z501⟩,(R Z1338 u92 92),Z2330,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z692,(R Z1574 u27 27),(R u108 Z2472 108),Z3609⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2765,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3866,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u91 (R u84 Z967 84) 91),(R u101 Z1894 101),Z2804⟩,⟨⟨Z363,Z3966,Z363,Z363⟩,(R u85 Z1159 85),(R u121 Z2102 121),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z543,Z4114,Z543,Z543⟩,(R u85 Z1475 85),Z2361,Z3331⟩,⟨Z755,Z1640,Z2589,Z3670⟩⟩,⟨⟨⟨Z87,Z3895,Z87,Z87⟩,(R (R u84 Z1036 84) u92 92),(R u101 Z1939 101),Z2859⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R (R Z2191 u44 44) u59 59),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u28 Z568 28),Z4134,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1519,Z2383,Z3467⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),Z2646,Z3724⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,(R u85 Z1068 85),(R u101 Z1997 101),Z2908⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,(R u121 (R u91 Z1277 91) 121),(R u108 Z2262 108),Z3183⟩,⟨⟨Z654,Z4158,Z654,Z654⟩,Z1543,Z2404,Z3555⟩,⟨Z811,Z1765,(R u100 (R u84 Z2692 84) 100),Z3780⟩⟩,⟨⟨⟨Z284,Z3941,Z284,Z284⟩,(R u85 Z1108 85),(R u100 Z2049 100),(R u121 Z2934 121)⟩,⟨⟨Z505,Z4083,Z505,Z505⟩,(R u91 Z1384 91),Z2336,Z3304⟩,⟨Z706,(R u91 Z1585 91),Z2485,Z3620⟩,⟨Z883,(R u100 Z1851 100),Z2770,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 (R u84 Z971 84) 91),(R u101 Z1901 101),Z2813⟩,⟨⟨Z401,Z3971,Z401,Z401⟩,(R u85 Z1169 85),Z2135,(R u57 Z2954 57)⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,(R u85 Z1487 85),Z2368,Z3341⟩,⟨Z773,Z1647,Z2593,Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u84 Z1040 84) u92 92),Z1958,(R Z2880 u64 64)⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,Z1222,(R u108 Z2197 108),(R u57 Z3112 57)⟩,⟨⟨(R u108 Z595 108),Z4139,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1527,(R u63 Z2388 63),Z3496⟩,⟨Z792,(R u101 (R u65 Z1704 65) 101),(R u60 Z2652 60),Z3746⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3926,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1077 21),Z2019,(R u57 Z2915 57)⟩,⟨⟨Z491,Z4066,Z491,Z491⟩,Z1294,Z2276,Z3204⟩,⟨(R Z669 u69 69),Z1550,Z2426,Z3566⟩,⟨Z815,(R Z1788 u36 36),(R u37 (R u21 Z2719 21) 37),Z3787⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3948,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1112 85),(R u100 Z2054 100),(R u121 Z2938 121)⟩,⟨⟨Z509,Z4087,Z509,Z509⟩,(R (R u91 Z1390 91) u92 92),Z2342,(R (R Z3311 u124 124) u127 127)⟩,⟨Z719,(R Z1603 u127 127),(R u121 Z2516 121),Z3639⟩,⟨(R u84 Z920 84),(R u108 (R u100 Z1858 100) 108),Z2777,Z3831⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
