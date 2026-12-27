import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2743904 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030833321) (lf 123709890977949) (lf 3178801)) (node (lf 43432789811215) (lf 12819341499) (lf 7047274537) (lf 12885590080)) (node (lf 423372451981025306) (lf 140200551866527) (lf 508967238281003088) (lf 423372451981025306)) (node (lf 3837174995301750325284) (lf 15906513101) (lf 16980598971) (lf 3837174995301750325284))) (node (node (lf 4630585349) (lf 12148170899) (lf 140202833862875) (lf 3211615)) (node (lf 1269907) (lf 68723839311917) (lf 909419) (lf 16912449620)) (node (lf 1368227) (lf 141300197728433) (lf 811059) (lf 1368227)) (node (lf 1532067) (lf 14966972615) (lf 9335178535360133824700) (lf 1532067))) (node (node (lf 4764803079) (lf 1499191) (lf 6913040483) (lf 9664364560)) (node (lf 12147925125) (lf 139101174472877) (lf 139104396091621) (lf 12147925125)) (node (lf 125905424130181) (lf 13758931077) (lf 958549) (lf 125905424130181)) (node (lf 15906218125) (lf 123709085556881) (lf 141304358904033) (lf 15906218125))) (node (node (lf 1122439) (lf 3825639465) (lf 1892455) (lf 1335380)) (node (lf 120407060603027) (lf 69823350956063) (lf 69826572574799) (lf 120407060603027)) (node (lf 100617059377319) (lf 745551) (lf 8523800631) (lf 100617059377319)) (node (lf 1450033) (lf 1794139) (lf 3293455) (lf 1450033)))) (node (node (node (lf 1204357) (lf 132504104607913) (lf 139103322218653) (lf 3342661)) (node (lf 96217938927759) (lf 12819325083) (lf 7584161833) (lf 1597524)) (node (lf 999903581552459918) (lf 7084410014100092207262) (lf 9445818464107210014928) (lf 999903581552459918)) (node (lf 97318121824421) (lf 14832738445) (lf 2072701) (lf 97318121824421))) (node (node (lf 10000343173) (lf 2213861519564692815892) (lf 140202833862815) (lf 3309923)) (node (lf 29139004465171) (lf 68723570810909) (lf 1958123) (lf 15435874390)) (node (lf 55528357437477) (lf 1153027620231119024) (lf 2056437) (lf 55528357437477)) (node (lf 4094042157) (lf 16040714383) (lf 572024230805094462) (lf 4094042157))) (node (node (lf 13355786375) (lf 531455546046693414) (lf 4280131071041755430980) (lf 13087506460)) (node (lf 1499283) (lf 139100905971869) (lf 139104396091565) (lf 1499283)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 8389566517) (lf 6641602578041397330052)) (node (lf 7449485359) (lf 6107603027) (lf 141304224686273) (lf 7449485359))) (node (node (lf 11342520453) (lf 12416639157) (lf 4353927054535982596134) (lf 98967321215016)) (node (lf 51131384602653) (lf 34638307647519) (lf 140203907735783) (lf 51131384602653)) (node (lf 127005875314855) (lf 1794255) (lf 17114783975) (lf 127005875314855)) (node (lf 62126769446953) (lf 14967087323) (lf 3178785) (lf 62126769446953)))) (node (node (node (lf 1335431) (lf 1466419) (lf 52232909938719) (lf 3162443)) (node (lf 1771031555610981269512) (lf 68723839311931) (lf 16175145191) (lf 16912449603)) (node (lf 53330676293663) (lf 35738356260897) (lf 9445818463007429755056) (lf 53330676293663)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 563017031415988284) (lf 8560118005452542083208))) (node (node (lf 11074117765) (lf 4279914871868140847124) (lf 141302345490653) (lf 3211631)) (node (lf 46732801122309) (lf 106115557187741) (lf 62129722662989) (lf 16912449622)) (node (lf 55528894275589) (lf 811075) (lf 2023651) (lf 55528894275589)) (node (lf 11879686309) (lf 15101206735) (lf 9445881521099734106334) (lf 11879686309))) (node (node (lf 13356032135) (lf 35737953558581) (lf 130307766132901) (lf 126454307012636)) (node (lf 100066162524294) (lf 35738356244535) (lf 139104127393965) (lf 100066162524294)) (node (lf 30239724216359) (lf 13893165191) (lf 16980549813) (lf 30239724216359)) (node (lf 11879702695) (lf 119860928987282) (lf 3162371) (lf 11879702695))) (node (node (lf 1384585) (lf 106115288703145) (lf 8781695141208057757862) (lf 126455112319016)) (node (lf 846763051944411276) (lf 106115691405471) (lf 140203907735727) (lf 846763051944411276)) (node (lf 6715398561535624495238) (lf 5436448837) (lf 2056315) (lf 6715398561535624495238)) (node (lf 106114751783081) (lf 1810525) (lf 3211559) (lf 106114751783081)))) (node (node (node (lf 873787397950718084) (lf 3959873587) (lf 69825364418591) (lf 3342667)) (node (lf 936845489248239752) (lf 35738221977645) (lf 132506789388457) (lf 15435874388)) (node (lf 303139) (lf 292768064398032928) (lf 974899) (lf 303139)) (node (lf 1433773) (lf 7449862223) (lf 9445872513900345131228) (lf 1433773))) (node (node (lf 13221798021) (lf 9002857885867424759956) (lf 1153045214564942032) (lf 3187075)) (node (lf 12147925139) (lf 106115557138605) (lf 68726792429645) (lf 131956831289446)) (node (lf 99517413531813) (lf 1613893) (lf 1859763) (lf 99517413531813)) (node (lf 12684992677) (lf 123709085573265) (lf 9445881518900173848766) (lf 12684992677))) (node (node (lf 1188959098322862084) (lf 4362543159) (lf 8707908163813707907236) (lf 10603888670)) (node (lf 50029859676187) (lf 35738356211743) (lf 1957999) (lf 50029859676187)) (node (lf 56628540137479) (lf 114362498449544) (lf 974935) (lf 56628540137479)) (node (lf 12819226791) (lf 531476438915366982) (lf 3293443) (lf 12819226791))) (node (node (lf 95118293082253) (lf 864792845495992488) (lf 62129454243941) (lf 12080300084)) (node (lf 990895282651824268) (lf 106115691307167) (lf 9372026984762365821102) (lf 990895282651824268)) (node (lf 26940786663461) (lf 7315497029) (lf 8523833435) (lf 26940786663461)) (node (lf 132504104607919) (lf 68725718556701) (lf 3244331) (lf 132504104607919))))) (node (node (node (node (lf 155655) (lf 106114751766673) (lf 139103053766813) (lf 3277117)) (node (lf 9961593105864873598982) (lf 12685107379) (lf 7584161893) (lf 12885606464)) (node (lf 423372451981025294) (lf 140200551833775) (lf 508967238281003056) (lf 423372451981025294)) (node (lf 3837174991453258285064) (lf 14832738501) (lf 17114816731) (lf 3837174991453258285064))) (node (node (lf 4630618117) (lf 12550856883) (lf 123710025195679) (lf 3293535)) (node (lf 1728659) (lf 68723839311901) (lf 876643) (lf 17046683732)) (node (lf 1466531) (lf 869299194305118384) (lf 679987) (lf 1466531)) (node (lf 1053944579064430754) (lf 16040714439) (lf 9445872510601273245884) (lf 1053944579064430754))) (node (node (lf 4765048839) (lf 279253966913945638) (lf 106993846205060452603936802) (lf 9664380944)) (node (lf 99516339626117) (lf 139101174472861) (lf 132507057823949) (lf 99516339626117)) (node (lf 125906229502117) (lf 15369543813) (lf 958517) (lf 125906229502117)) (node (lf 1433647) (lf 16175079633) (lf 141304358904001) (lf 1433647))) (node (node (lf 11342520455) (lf 4362543145) (lf 56631493189671) (lf 704547)) (node (lf 1286173) (lf 34638576148511) (lf 69826572574767) (lf 1286173)) (node (lf 96218610196615) (lf 12175328519692063703106) (lf 7986798679) (lf 96218610196615)) (node (lf 35737416622121) (lf 6376104027) (lf 3178773) (lf 35737416622121)))) (node (node (node (lf 1335429) (lf 132503030800529) (lf 1135028616763637916) (lf 3227975)) (node (lf 113810124972175) (lf 9224227824150620029082) (lf 132506789404901) (lf 704579)) (node (lf 18144022470673) (lf 9371806279240076607646) (lf 9445818464107210014896) (lf 18144022470673)) (node (lf 101716705222821) (lf 15906480269) (lf 68726792364093) (lf 101716705222821))) (node (node (lf 11074084997) (lf 4279914871868140961828) (lf 140202699612319) (lf 3342691)) (node (lf 46732801122323) (lf 68723570745373) (lf 2056427) (lf 876630)) (node (lf 29139809902597) (lf 1153027620096901296) (lf 2007267) (lf 29139809902597)) (node (lf 7315267629) (lf 8781650092566125265038) (lf 572024230804963390) (lf 7315267629))) (node (node (lf 1171591) (lf 531458844648726566) (lf 4280131071041755430948) (lf 10469670940)) (node (lf 1302663) (lf 9298023808194401697964) (lf 132507057627309) (lf 1302663)) (node (lf 8412490009117514285188) (lf 12027664488512300269574) (lf 7852564533) (lf 8412490009117514285188)) (node (lf 4228243495) (lf 6107619411) (lf 141304224555201) (lf 4228243495))) (node (node (lf 1122437) (lf 106115288719529) (lf 131407143297191) (lf 105564391079976)) (node (lf 3394471143134332141588) (lf 69823216672815) (lf 132507192058063) (lf 3394471143134332141588)) (node (lf 127004935774343) (lf 1925327) (lf 17114783927) (lf 127004935774343)) (node (lf 62125695639569) (lf 16846135515) (lf 3178789) (lf 62125695639569)))) (node (node (node (lf 1597575) (lf 3691421747) (lf 69825364451359) (lf 3195211)) (node (lf 936828446616682632) (lf 33539064504349) (lf 132506789404841) (lf 704596)) (node (lf 35736342732817) (lf 35738356162593) (lf 1007733) (lf 35736342732817)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 563017030879117372) (lf 8560118009301034123400))) (node (node (lf 13221601413) (lf 101716973740197) (lf 1153045214564942032) (lf 3285391)) (node (lf 10182981046450943836164) (lf 139101174472891) (lf 62129722662957) (lf 17046683734)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 2023603) (lf 88253503491431971867082756)) (node (lf 12685025453) (lf 16174948559) (lf 9445881521099734106302) (lf 12685025453))) (node (node (lf 1122313) (lf 31339772813353) (lf 130307497435301) (lf 131951865233436)) (node (lf 1515657) (lf 35738356244511) (lf 8855504637150434525356) (lf 1515657)) (node (lf 30239321546759) (lf 15503777927) (lf 16443547829) (lf 30239321546759)) (node (lf 12819243183) (lf 6241820755) (lf 3187075) (lf 12819243183))) (node (node (lf 24740957921293) (lf 12953526453) (lf 9076843046387410583718) (lf 131952670539816)) (node (lf 990878240020267148) (lf 140200686117051) (lf 140203773452495) (lf 990878240020267148)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 8523849851) (lf 8486285992611741450374)) (node (lf 97318524493969) (lf 68725718605909) (lf 3227943) (lf 97318524493969)))) (node (node (node (lf 1089541) (lf 3691405331) (lf 69825364353055) (lf 3178833)) (node (lf 5570256915) (lf 35738221977629) (lf 15638241449) (lf 876628)) (node (lf 319523) (lf 292766964886405152) (lf 1007715) (lf 319523)) (node (lf 1532077) (lf 14027448519) (lf 9445872513900345131196) (lf 1532077))) (node (node (lf 7231862348606289805445) (lf 9002839869819446395028) (lf 140752589668560) (lf 3219847)) (node (lf 99516339626131) (lf 106115557138589) (lf 68726792429613) (lf 138553901154406)) (node (lf 95119098552453) (lf 55531042086981) (lf 9224480056518695862450) (lf 95119098552453)) (node (lf 11611185293) (lf 15101206733) (lf 9408965512754617893054) (lf 11611185293))) (node (node (lf 9731907719) (lf 3825655849) (lf 9003056068993060733092) (lf 10603905054)) (node (lf 10404369013426501156891) (lf 69823350956087) (lf 69826572574823) (lf 10404369013426501156891)) (node (lf 88858040197222780681601030) (lf 127556637982856) (lf 974903) (lf 88858040197222780681601030)) (node (lf 11745419407) (lf 712789) (lf 3326211) (lf 11745419407))) (node (node (lf 112710479126669) (lf 4228358203) (lf 7047274597) (lf 13087719478)) (node (lf 1302559) (lf 140200686117039) (lf 1974385) (lf 1302559)) (node (lf 31338833174565) (lf 7315628109) (lf 8523833403) (lf 31338833174565)) (node (lf 132503030849681) (lf 68725718491165) (lf 3260715) (lf 132503030849681))))) (node (node (node (node (lf 9518817198302440767492) (lf 132504104607917) (lf 139103322218701) (lf 3178821)) (node (lf 87420906365063) (lf 12685107355) (lf 62129454227497) (lf 131954281152576)) (node (lf 14966579355) (lf 140200551833759) (lf 508967238012370992) (lf 14966579355)) (node (lf 3837174995301750325256) (lf 15906480325) (lf 17114816699) (lf 3837174995301750325256))) (node (node (lf 2483200005) (lf 12550824083) (lf 140202833862863) (lf 3318163)) (node (lf 14161240211) (lf 33538661785629) (lf 1007723) (lf 15033172054)) (node (lf 1351717) (lf 1153027620231151800) (lf 4501537042519412064306) (lf 1351717)) (node (lf 1417261) (lf 16040845519) (lf 2089087) (lf 1417261))) (node (node (lf 1122439) (lf 4353710855362368127014) (lf 15504023779) (lf 86871887822876)) (node (lf 810733704834072708) (lf 103915996946589) (lf 132507057823917) (lf 810733704834072708)) (node (lf 125905692565637) (lf 1026932878448541828) (lf 8389566565) (lf 125905692565637)) (node (lf 3288719399) (lf 15101206673) (lf 141304358772929) (lf 3288719399))) (node (node (lf 9731907717) (lf 106115288719541) (lf 61029808136231) (lf 1335382)) (node (lf 33537319477275) (lf 69823216705591) (lf 110620845065368920025317422) (lf 33537319477275)) (node (lf 127005338443943) (lf 1695949) (lf 7986798647) (lf 127005338443943)) (node (lf 62126769446957) (lf 6376087579) (lf 3227925) (lf 62126769446957)))) (node (node (node (lf 1597573) (lf 7084346957107568115856) (lf 1826911) (lf 3293511)) (node (lf 927837191354310790) (lf 1548349) (lf 15638257893) (lf 1597526)) (node (lf 35736342749213) (lf 1581121) (lf 9445818464107209818288) (lf 35736342749213)) (node (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 563017031416119388) (lf 6789194545579406164104))) (node (node (lf 13221568645) (lf 4279914871868140961812) (lf 1144036915530023070) (lf 3178861)) (node (lf 29139004465157) (lf 95509714816837451367415836) (lf 1941613) (lf 1925206)) (node (lf 55528894308389) (lf 565315) (lf 2007219) (lf 55528894308389)) (node (lf 4094009381) (lf 1712209) (lf 572024230268092478) (lf 4094009381))) (node (node (lf 1368199) (lf 9076653869361651925158) (lf 4280113054993776934948) (lf 10469687324)) (node (lf 1499295) (lf 9298010295745849426076) (lf 139104127590605) (lf 1499295)) (node (lf 8412526040113556504708) (lf 12027736546106338197510) (lf 7852433461) (lf 8412526040113556504708)) (node (lf 7449468967) (lf 5839151123) (lf 141303419248833) (lf 7449468967))) (node (node (lf 11342585993) (lf 12953526455) (lf 9076870068535266394310) (lf 11274977320)) (node (lf 3394471143134332092428) (lf 69823216672799) (lf 132507192058031) (lf 3394471143134332092428)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 16577781943) (lf 127005875364007)) (node (lf 62126769446929) (lf 14698569883) (lf 3227941) (lf 62126769446929)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 69825364418639) (lf 3244363)) (node (lf 936845489248256140) (lf 68723570860085) (lf 15638257833) (lf 15033172052)) (node (lf 53330676293649) (lf 292768064666533936) (lf 958515) (lf 53330676293649)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 563013732344234044) (lf 8560118009301034107016))) (node (node (lf 11074183301) (lf 6936804533563976614036) (lf 123709958095056) (lf 3342703)) (node (lf 10182981059645553156100) (lf 103916399665309) (lf 68727060930637) (lf 131956697071716)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 2056419) (lf 88255274378863047984037892)) (node (lf 11879686285) (lf 14027448465) (lf 9445881521099733975230) (lf 11879686285))) (node (node (lf 22541129293831) (lf 3825655861) (lf 9003074085041039229124) (lf 10940039198)) (node (lf 12349243528) (lf 69823350956091) (lf 9298240007368015970476) (lf 12349243528)) (node (lf 56628540153895) (lf 1035941177349128326) (lf 1040503) (lf 56628540153895)) (node (lf 11879702671) (lf 6241820693) (lf 3227907) (lf 11879702671))) (node (node (lf 42333143965709) (lf 12416622761) (lf 9076870068535266164902) (lf 105565196386356)) (node (lf 990895282651873428) (lf 106115691372719) (lf 140203773452463) (lf 990895282651873428)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 8389615707) (lf 8486322024707295297670)) (node (lf 132503030849705) (lf 68725718605853) (lf 3162411) (lf 132503030849705)))) (node (node (node (lf 1409359877) (lf 12282405043) (lf 105784551419033653416149022) (lf 3342673)) (node (lf 369322658980069395) (lf 68723839311925) (lf 16175145129) (lf 1925204)) (node (lf 811043) (lf 106115691421873) (lf 1007699) (lf 811043)) (node (lf 1925293) (lf 14966989007) (lf 9445872513900345000124) (lf 1925293))) (node (node (lf 1105927) (lf 9002857884217955877012) (lf 140752589652176) (lf 85771570872336)) (node (lf 10537312389) (lf 139101174472885) (lf 110016382146554406048989228) (lf 16912449643)) (node (lf 99517145063557) (lf 11953868503918561476612) (lf 1024117) (lf 99517145063557)) (node (lf 15906218149) (lf 16174948557) (lf 141304359002337) (lf 15906218149))) (node (node (lf 9731907719) (lf 35737953542185) (lf 9003074083391570215076) (lf 12215148598)) (node (lf 102815008792731) (lf 35738356146207) (lf 62129856897103) (lf 102815008792731)) (node (lf 88859811084653856798556166) (lf 127557309087880) (lf 8523800679) (lf 88859811084653856798556166)) (node (lf 16040452263) (lf 794711) (lf 3350935) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 4094124083) (lf 7584161895) (lf 12214501430)) (node (lf 52229017165851) (lf 140200686117023) (lf 62129856946257) (lf 52229017165851)) (node (lf 22542605918217) (lf 14027432133) (lf 17114833147) (lf 22542605918217)) (node (lf 106114751766697) (lf 105180088500219139439820828) (lf 3309867) (lf 106114751766697))))) (node (node (node (node (lf 1106053) (lf 132503030833297) (lf 123709890863261) (lf 3227973)) (node (lf 113809185431687) (lf 16845873339) (lf 7047258153) (lf 688195)) (node (lf 14966579343) (lf 140200551768223) (lf 508966138500743216) (lf 14966579343)) (node (lf 3837174995301750308872) (lf 15906611405) (lf 16846119099) (lf 3837174995301750308872))) (node (node (lf 9463472261) (lf 1482805) (lf 123710025097375) (lf 3228003)) (node (lf 1220629) (lf 68723570810925) (lf 1941739) (lf 15301640278)) (node (lf 29140078370853) (lf 1153027620231151792) (lf 2023669) (lf 29140078370853)) (node (lf 3288703013) (lf 14966972559) (lf 572024230805094494) (lf 3288703013))) (node (node (lf 11208302727) (lf 531458844648726578) (lf 1876069) (lf 10940022812)) (node (lf 1302675) (lf 139100905971885) (lf 139104396091597) (lf 1302675)) (node (lf 125906229436549) (lf 1630279) (lf 8389566549) (lf 125906229436549)) (node (lf 4228259887) (lf 132506252353681) (lf 141304224686305) (lf 4228259887))) (node (node (lf 9731907717) (lf 101717107974313) (lf 4353927054535982596166) (lf 16912769148)) (node (lf 51129505521685) (lf 69823216705567) (lf 110621361574202983892762670) (lf 51129505521685)) (node (lf 100616656707719) (lf 1679555) (lf 7986667575) (lf 100616656707719)) (node (lf 35737416572945) (lf 4501428942933745877018) (lf 3293467) (lf 35737416572945)))) (node (node (node (lf 1204359) (lf 8855234388183685070992) (lf 69825364451415) (lf 3342663)) (node (lf 44532435656713) (lf 35738222026781) (lf 128108608659625) (lf 15301640259)) (node (lf 35736342749201) (lf 35738356260913) (lf 9445818464106941382832) (lf 35736342749201)) (node (lf 8560118009301034123428) (lf 1695823) (lf 563017031416119356) (lf 8560118009301034123428))) (node (node (lf 10000375941) (lf 4279896855820162596884) (lf 1843297) (lf 3309933)) (node (lf 46732801187861) (lf 106115557187765) (lf 68727060930661) (lf 16107044950)) (node (lf 55528894341157) (lf 581699) (lf 2056439) (lf 55528894341157)) (node (lf 7315234853) (lf 12396644407632502292496) (lf 572022031244836926) (lf 7315234853))) (node (node (lf 1630343) (lf 1515577) (lf 4280131071041755185188) (lf 125354795368476)) (node (lf 1499271) (lf 1564735) (lf 139104127590573) (lf 1499271)) (node (lf 1368103) (lf 15503843527) (lf 16980549861) (lf 1368103)) (node (lf 7449600047) (lf 14698569875) (lf 1157564759124345024) (lf 7449600047))) (node (node (lf 1187977) (lf 12416639145) (lf 9076870068535266394278) (lf 11274993704)) (node (lf 121506572181645) (lf 106115691405495) (lf 140203907735759) (lf 121506572181645)) (node (lf 127005875298439) (lf 1679437) (lf 958521) (lf 127005875298439)) (node (lf 91882494649641645491191824) (lf 9224371956933029675162) (lf 3309861) (lf 91882494649641645491191824)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 52232641437727) (lf 3293515)) (node (lf 936845489248256136) (lf 68723570860061) (lf 16175145189) (lf 15301640276)) (node (lf 10625756950164884652048) (lf 292768064666533920) (lf 1007735) (lf 10625756950164884652048)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 139104127525053) (lf 10994736881380318609442))) (node (node (lf 13221666949) (lf 9002857885867424759972) (lf 140752589668572) (lf 3252619)) (node (lf 10537312403) (lf 139100906021045) (lf 68727060930605) (lf 138553766936676)) (node (lf 88255274414894044026257412) (lf 1728707) (lf 2056371) (lf 88255274414894044026257412)) (node (lf 15906250925) (lf 132506252353743) (lf 9445881521099197104318) (lf 15906250925))) (node (node (lf 22541129293829) (lf 35737953558569) (lf 9003074085041039229092) (lf 13087522846)) (node (lf 32437673631771) (lf 35738356211759) (lf 9298226494919463764140) (lf 32437673631771)) (node (lf 56627600613383) (lf 127557309087940) (lf 974951) (lf 56627600613383)) (node (lf 16040468655) (lf 51132995510293) (lf 3252619) (lf 16040468655))) (node (node (lf 86321394720901) (lf 12953526441) (lf 1908841) (lf 12080283700)) (node (lf 990895282651873420) (lf 140200686117047) (lf 8855513644349823500462) (lf 990895282651873420)) (node (lf 1384489) (lf 6241755205) (lf 8389615675) (lf 1384489)) (node (lf 106114751783057) (lf 68725718556749) (lf 3195179) (lf 106114751783057)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 105785658228184424664121374) (lf 3178845)) (node (lf 1220755) (lf 35738221912093) (lf 893035) (lf 16107044948)) (node (lf 1351843) (lf 141300197744829) (lf 1007667) (lf 1351843)) (node (lf 1532079) (lf 16040730831) (lf 9445872513899808129212) (lf 1532079))) (node (node (lf 2617319431) (lf 9002857885867424645268) (lf 1859683) (lf 86871082516496)) (node (lf 12147990677) (lf 106115557073053) (lf 110016824868412175078228012) (lf 139654083887216)) (node (lf 125906229469349) (lf 15369609413) (lf 958565) (lf 125906229469349)) (node (lf 15906349229) (lf 132506252353741) (lf 141304359002305) (lf 15906349229))) (node (node (lf 11342520455) (lf 4362543157) (lf 9003074085041038983332) (lf 688163)) (node (lf 120407194837147) (lf 69823350956079) (lf 62129856897071) (lf 120407194837147)) (node (lf 88859811120685952352403462) (lf 127557309071496) (lf 8523800663) (lf 88859811120685952352403462)) (node (lf 16040452239) (lf 794709) (lf 3178761) (lf 16040452239))) (node (node (lf 25840603766799) (lf 4501284810151336230938) (lf 62129454243881) (lf 12214517814)) (node (lf 52231030448159) (lf 140200551866551) (lf 62129856946225) (lf 52231030448159)) (node (lf 57727649128487) (lf 14832771277) (lf 16980599003) (lf 57727649128487)) (node (lf 97318390276241) (lf 139103322218715) (lf 3326251) (lf 97318390276241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b0608682d9062d 0x1b0e34983dd0d29 0x1b0c1ef83db0d49 0x8d4296823e8d87) (w 0x1b162b985aa846b 0x68a363c56105da 0x10f2179c2f305f6 0x14a42cf46c98b8a)) (q (w 0x14ac22f459f8b46 0x544122445988b2 0x17e409a819705d6 0x17542e985d70bd6) (w 0x117e2b080050ba2 0x168e299853908dd 0x91a2e8c4db0b51 0x84c12345d38a3e))) (q (q (w 0x1b362b985908d97 0x1b3e06380cb0031 0x1a7c35084c10d2d 0x9d4139866a8da3) (w 0xbc417c81a28cd7 0xbe6220846685e3 0x1672309c63b0c25 0x171421b46d38afa)) (q (w 0x1b5e18381a28dab 0x8ba36cc47d0a09 0x15cc2d346db84aa 0x1b7e2be859a8dbb) (w 0x1b4a370c2db0b55 0x15542d446d38b7a 0x1b960fe81a28dc7 0x198434e82f30d45)))) (q (q (q (w 0x150c10986da8dcf 0x1ba6104832a8db7 0x8a2375c3c30879 0x167a114c2310a2a) (w 0x9dc33442318982 0x16aa334c66b0cea 0x189430b466b8aaa 0x19d60cb83630bfa)) (q (w 0xca2376c2210471 0x17742ff46ef85fa 0x148422645ff832e 0xb242a8859c8de3) (w 0x1bd62c081a28de7 0x1bde32580bf0ced 0xdf61ad837d06b9 0x167a37cc1b10345))) (q (q (w 0xbfc0d146fb898e 0x1bfe220844c8dfb 0x1422380c5790b55 0x11ec37f47038982) (w 0x17f62fe81968dff 0x16ba382c4290875 0x1024379470789b6 0x1c261c285088de7)) (q (w 0xe841f4838306d9 0x1662385c43b087a 0x195c00c470d8a5a 0x1b3c32d46558caa) (w 0x196232bc6650d1a 0x1b3e34486610d9e 0x1c3e06780c90031 0x912388c2d90629))))) (q (q (q (q (w 0x352389c56105b6 0x161c29d4715817a 0x1c5e291822c8b0f 0x18c61b186130c61) (w 0xb8418c471989ca 0x1c762be85b08e37 0x142fc86370ba9 0xadc16381a28e3f)) (q (w 0x1c8e109822a8e43 0x1152392c51b0895 0x84c12244cd899a 0x176a394c2510e4f) (w 0x160c29d45db8bba 0x2ee05d86ec8a77 0x16322eec12d0301 0xbbc19246ed8ae6))) (q (q (w 0xe6c265836c8e57 0x1cb619a850f0a16 0x1cbe28781b70a11 0x135a398c5670d95) (w 0x68a399c5090e5e 0x12dc2c747358b0a 0x175c2ea80048e6f 0x175e2a385908bab)) (q (w 0x8da39cc3790b19 0xb3c2d4473b843a 0x1c7c0cb473d8646 0x17e62fc81968e3f) (w 0x112239fc5210489 0x18541b147418a36 0x1d0e15781a28c2b 0xb1616282b50345)))) (q (q (q (w 0x115a3a2c1b90471 0x147c2d54747899e 0x12ae25587348e93 0x1cd62b382d90495) (w 0x90a3a5c57d0b65 0x922121c24b0a32 0x12bc2c6424b8426 0x16423a7c5450e9b)) (q (w 0x1d4e11687518a3e 0x24a3aac3010b75 0x1584370475780ca 0x1d66057822c8dc3) (w 0x163a394c2d90e51 0x18823adc4b7054e 0x1d5a309c3630c26 0xa14165462180ee))) (q (q (w 0xb2e2c28754850b 0x1d0a3aac07101a9 0xb842d547438572 0xe04285475d8832) (w 0x7dc3a143818a1e 0xbca3afc329064a 0x1d86192832b0406 0x166c29b81b1046d)) (q (w 0x136c2d34763836e 0x35c06c86748ecb 0x36627a81a281af 0xc940eb81b3041d) (w 0x6c411a47678652 0xafc0d147698656 0x10a42da476b8562 0x1dbe22084688edb)))))) (q (q (q (q (q (w 0x1dc62b983f90b21 0x52c11b47738a8e 0x8d23bac19b043e 0x11142374777824a) (w 0x1dee26d876e8ef3 0x30406a802b0475 0x1dfe20c86c68efb 0xca23c0c52307b1)) (q (w 0xbd43b5478383f2 0x1caa3c2c3290656 0x8140fc81a30ed6 0x146c233472b8f0a) (w 0x10141dd843c8f0f 0x12bc0bd844a8f13 0x5ee220877b0a8a 0xc94195820505e1))) (q (q (w 0x1e2e203843c8ef7 0x5ea3c6c06b0e29 0x1fc06b417b8aba 0x1e3e154877080ff) (w 0x113a3c8c4af0b1d 0x2fc11a4793895e 0x1e5e0e883288f2b 0xbbc17a82050345)) (q (w 0x9323ccc3250656 0x14f4366479b82da 0x68a3cfc3f10f3b 0x37414547a185de) (w 0xa2e2aa86c481bb 0x1e8e2b582f70499 0xa6014802b0469 0x166a3d2c3db0d59)))) (q (q (q (w 0x136c34c47a78982 0x155438347a98d3e 0x1adc3b9864e8e0f 0x1dcc34c464f8d2e) (w 0x1be2328c6bb0ca2 0x8fc10f86b783a6 0x1c3a11fc32b0472 0xf6c34446bb8d1a)) (q (w 0x1df437cc6bb0e1e 0x19fa3bec24f043a 0x136c36e47ab87b6 0x1eae3d5867c8f5b) (w 0x14e411b47af84b6 0x75c194452b8a56 0xca40eb85b28f63 0x176c00247b385e6))) (q (q (w 0x3b403980d68bb7 0xc92039c10b01d6 0x1d0a06bc28d059e 0x1e5c12640eb83f2) (w 0x149c3be479785ea 0xbbc35b47b58f5e 0x1d0c192832b046a 0x87412787b50f2e)) (q (w 0x1df43d747b58f5e 0x1be606086f88efb 0x1a723dac7af0f6a 0x1ed63da87a58f4a) (w 0x19443b9817b0ca5 0x1aca327c5890c9e 0x1ad2327c64f07b6 0x193a328c489090e))))) (q (q (q (q (w 0xaec18f87430f36 0x194410e824f051a 0xa41ed86ba8c9f 0x1d0a327c24f0c9e) (w 0xa434c831f0f36 0x1a5c34f870f02f6 0x35432786890d46 0x1e94328821d049e)) (q (w 0x1ed42e685c50df2 0x1ebc3be85270aa6 0x1a841ed86b082f7 0x5ec3da85cb063f) (w 0xca417a874282f7 0x157c3ae464f8656 0x194e18186fc8ca3 0x1ad62a981470475))) (q (q (w 0xc0c2d981dd0499 0x1a02181c56b0afa 0x15b43cd46bb87b6 0x1aee35d86828df3) (w 0x8ea0bdc17b04c6 0x1c06846fd8e8a 0x136c28140098012 0x1d1614687768e1f)) (q (w 0x1d72018c03101f1 0x1c823aec55f0ae6 0x16ca3b9c21d0606 0x7ac34f47778956) (w 0x12441ae477d8c82 0xbc4194479b8786 0x19941ed866085e3 0x12aa0bdc17b0f5f)))) (q (q (q (w 0x103421b47b583ae 0xb0415981a28f6f 0x9841ed86768f73 0x5ec130867902f6) (w 0x6640cf82cc82f7 0x1ee40eb874a833f 0x1e3e2a4878e8f77 0x12aa3dec3530f35)) (q (w 0x1efe2dc85b509e2 0x15a427482cb0dae 0x193c07587988daf 0xae4102832a81d7) (w 0x14dc253859a8c9f 0xaf41928239047e 0x16dc29785b8847f 0x87411080d08b6f))) (q (q (w 0xd5619a83548b73 0xf4227bc4a909ed 0xccc1a24337866e 0x5c60908170868b) (w 0x5ca0bac12102e9 0x12a427c41738242 0x134e25384d287a3 0x135a26ac4a709a9)) (q (w 0x47c0a544a7894e 0x52608f81488297 0x1ada0a6c11f0299 0x127c25f44d7823e) (w 0x12f624f84bc897f 0x57a0adc11b02b5 0x46c0ae415f8236 0x576197834a8237))))))) (q (q (q (q (q (q (w 0x4ca197c32f0699 0xcb419e41338232 0xd2e25084e6867b 0x110a1a6c4a109c9) (w 0x46409a44438946 0x4de08c8136826b 0x1742272c54f0e8d 0xb1c3b144e78aba)) (q (w 0x1ade199870a89f3 0x1dd20cec19d0e59 0x15842d541a18342 0xc8619087ba8e17) (w 0x1208cc11908bd 0x17d40cb40058bb2 0x17662fb819688bf 0xd8a0cbc5fb032d))) (q (q (w 0x185c1b145f58c22 0xd8e30c83628bef 0x110a2fdc6270885 0x18a422146118c56) (w 0x117e31c845e8887 0x17622fac6390be9 0x18dc2f245d98c76 0x17b631b85ec8bcb)) (q (w 0x181a2f9c6370be5 0x18dc30546078c6e 0x17ee31b85fa8c17 0x17820cbc633032d) (w 0x18942f345e18c4a 0x1836312860c8bcf 0x1230bc6250c45 0x18942fb40058c4a)))) (q (q (q (w 0xcce19980188bef 0x6219ac3350031 0x1a2400c436786ce 0x188e34680188c33) (w 0x62312c67b0031 0x5c1b640198c92 0x36006836c802f 0x1842009c01306d9)) (q (w 0x474221436d823a 0x47608e85fa8887 0x188a2fdc6610c31 0x197431246118cca) (w 0x6632380188c33 0xc8227cc55109f1 0xb64398431d863a 0x4b4378822a8643))) (q (q (w 0x189603087bc8c47 0x4ac10b82150e3d 0x188a313c229045a 0xd0c1af46238a96) (w 0xcca314c4970786 0xc6a315c0cf0192 0x15243c846338536 0x18e616c82468c6f)) (q (w 0x11ca31dc5450f21 0x19260b486478ada 0x197626183bf0a11 0x19ee17682550e61) (w 0x1a2612a82130459 0x97c346c2e1062d 0x18ce12f86328de3 0x1c7e1e1849d06b9))))) (q (q (q (q (w 0x1a5a378c29b0de1 0x17da396c5410a7e 0xc62208c4170822 0x964360474783da) (w 0x87409e823a8ec7 0x120c34f47758aa2 0xedc21947918d2e 0x40403f81028867)) (q (w 0xc8203fc1030102 0x6cc3da408184a2 0x152c11541018b6e 0xbec1944103825a) (w 0xc763dc831d05f7 0xc940fb82030f41 0xbd419442038656 0x80c3dc81f70643))) (q (q (w 0xc7618e83248f43 0x18de31b851f0205 0x87c01ac035046d 0x74c0d181a18342) (w 0x8fc195832509f2 0x1816302833c8f6b 0x1514225851b0b19 0xe1c0de84d28f77)) (q (w 0x14cc2cd859d046e 0x6dc37a47bd8a5e 0x16d237ac59f0b3a 0x15443da47c18afa) (w 0x68411c47b5857a 0x15e41f341a1843e 0x37610f80dc87cf 0x140a3e1c1e90635)))) (q (q (q (w 0x12fa3e2c49f0942 0x91a25fc5f70c5e 0xe1c26947c78436 0x1f2e26c85048f93) (w 0x16723e6c053030d 0x65c30147cf8b02 0x6c40a54197855a 0x180e1c3859c855b)) (q (w 0x2623e8c1530491 0x16aa033c07700ce 0x12bc22447d385ce 0xcb4198868f0d22) (w 0x12942c786bc8fab 0x15cc31d46bd893e 0x16423ecc6970faf 0x16a23edc2970aee))) (q (q (w 0x14323eec1c70392 0x18023efc5a909b2 0x1f020f7c1ef08be 0x128c2254305860a) (w 0x71e0e382448c03 0x12e41b887410b19 0x7240e2876e8fc3 0x1dbe274850e838b)) (q (w 0x1cea3f1c4410891 0x1f961328551057a 0x113e1bb837b089d 0x1f9e16a857b0cd5) (w 0xc5a300c49f0c01 0x1d042c747e985aa 0xcce01c83328fd7 0xcca3f6c5510d41)))))) (q (q (q (q (q (w 0x20c0484333823e 0x2462bd85a88107 0x12f23f7c4ef0e39 0xd32317c5f70c5e) (w 0x182c30a47f18c6a 0x18562ba85908c17 0xc623f4c2910fd1 0x4c30847f385be)) (q (w 0x1ab63568017001a 0x16b62d785170b59 0x16be123851f0dc1 0x8140fc82f30eed) (w 0x16042cd47778b86 0x1fde00983328feb 0x1fe62d8853508d9 0x68a3fdc5610b51))) (q (q (w 0x8da102c20503f2 0x8ea3fec123023e 0x15842d747ff8a6e 0x200602e835c8b5f) (w 0xdf61be834506b5 0x5c22d7c2db0b5d 0x200e239846d03ba 0x20161ae802d06ad)) (q (w 0x8e2403c2d90631 0x13bc3994035806a 0x7160e283189013 0x119a0aec04302b9) (w 0x163a405c3950722 0xf6c337480d853a 0x25c013807c901f 0xec421d4027812a)))) (q (q (q (w 0x1eb2408c427012b 0x12c04647ad8aba 0x3bc03e4813874e 0x25c0da802f0712) (w 0x203c33640ef8126 0x1ac06080d4901f 0xbcc15c8768902b 0x154411f47698b8a)) (q (w 0x1034335423f8b96 0x20662608598902f 0xc7617b856b0639 0xacc3dc82050641) (w 0x15143f547998f32 0x15a427487768fd7 0x206e26185108eef 0x1e6218ec5bf0639))) (q (q (w 0x19406a45bf8b92 0xafc3d9876a8f33 0x193c17983248f67 0x207e02280d4903b) (w 0x16aa387c47d0e1d 0x50c22b48218af6 0x111422b4823898a 0x209e2af86c4904b)) (q (w 0x1d920b9c04d02e5 0xf0c28847658aba 0x110423c844a9053 0x20b608280f29057) (w 0x10ea371c5730dc5 0x9c4374482f8786 0x84c2ad82468dd3 0x18de14e86369063))))) (q (q (q (q (w 0xcb429f84830891 0x2f407c432d8662 0xf1421a483380ee 0x1a1c1ed868a906b) (w 0x20e61ed8686906f 0x15a4279834f08d9 0x15a427485b09077 0x20fe087871a907b)) (q (w 0x13bc420c4250b6d 0x2bc14d822c9087 0x150412c8213108b 0xb0e161859e908f) (w 0xc62424c4290b6d 0x15cc370484b83ce 0x1a3c2a287d4909b 0xeb41f884348d1f))) (q (q (w 0x213e26084568fab 0x84c2a482510459 0x174e2ad85d290a3 0x10da40cc54f1031) (w 0xeec21a48538b96 0x215e26d86e290ab 0x1fd242cc1130635 0x74c28647f58982)) (q (w 0x18a6035862890b7 0x10d242ec1c109a9 0x153c3d3485f884e 0x218616d83148f4f) (w 0xfbe210858307dd 0x218e1ce839f0b6d 0x91a432c29b0ec5 0xa8439b486785da)))) (q (q (q (w 0x21a616d82468e6f 0x1392347c68f0d21 0x7a428244e58362 0x21ae1d9850e8d23) (w 0xe7e288839f0a15 0xd72285c2ed0e15 0xf0c1af470b869e 0x21be2e3823090db)) (q (w 0x10d2438c1e10629 0x4343784873881a 0x8742a9823a8de3 0x4fc05c823a90eb) (w 0x10943f748778aa6 0x99c09f88748fdf 0x21ee14e831690f3 0xd5c40283850689))) (q (q (w 0xd941db8808900b 0x5c2fd48098b82 0x1a7634e8013001a 0x17ea06ec30101b9) (w 0x17ea43ec0b90182 0xf4205ec0b7017a 0x87c11b43d183ae 0x7c4372487f827e)) (q (w 0x22062b6824c8dcb 0xd7c1d1804906a9 0xdc1a2404986ae 0x11b62b4846c868b) (w 0x220e17282eb0ce9 0x4a01cc0390291 0x68a442c3b10776 0x16742cc81bf0502)))))))) (q (q (q (q (q (q (q (w 0x17b43e88134910f 0x22262fe85f9000a 0x77e0ef83a909ed 0x1ecc1d4c5370f2d) (w 0xbdc2e283250ed6 0xcba3d9c56b04da 0x43418b43918722 0x1dd2446c2a31117)) (q (w 0x197a3bac2670182 0x1de232fc66307b6 0xf1c04b416d82da 0x1014269859a8cc7) (w 0x154c157887e8ef3 0xbcc3c1487f84e2 0x1e0e40e864f0e86 0x93240ec4ef10d5))) (q (q (w 0x704269486b8446 0xe7421e44d38716 0x5b62b6816c873b 0x223e26383bf0a21) (w 0x19a448c3c70875 0xcc42214067878a 0x476198811c8887 0x204a198c33106d9)) (q (w 0xe2c42e4107820e 0xd161c1834486db 0x21da1c1c54f0fe9 0x159c31c47f584ea) (w 0xdae1b588089027 0x1ef2075c26501d5 0x127c25f47bd8a4e 0x1e0e2e18782897f)))) (q (q (q (w 0x1f823d0c5cb0f41 0x14c423a47e18a8a 0x98c407447188e2 0x11d611087f484c7) (w 0x1f82344c5430d11 0xdc1be47e186e6 0x5c3fb403786b6 0x134e26980f886fb)) (q (w 0x1c72098c131045d 0x554124471d8b7a 0x1fde1e2843c8feb 0x11a2182c56b0609) (w 0xb1c2cf473f8e7e 0x1c06248098992 0x86c124400f801e 0x1e66060879890bb))) (q (q (w 0x21de2ac855b0cfd 0x362392c7250c75 0xe7421b40d98952 0x12a620485a0873b) (w 0x224e1d884250871 0x19d23b6c2fd0ed9 0x113422583790966 0x103c2d343798cbe)) (q (w 0x174c2d4444d8af2 0x103c20a86748ba7 0x16f418248958cbe 0x1ce32f8072860b) (w 0x176a313c65f0c4d 0x197c2ea45db8cbe 0x1632f80048bab 0x1fa2fec65f0bf9))))) (q (q (q (q (w 0x197c2ff407f8cbe 0x17e632f85f88bff 0x176222fc65f08bd 0x197c33a45d98cbe) (w 0x7be32f81ee8ceb 0x220a0cbc65f032d 0x197c44448838cbe 0x146628c87488cbf)) (q (w 0x1d26353812d0cdd 0x17ba444c14f0319 0x56a2f7c135000a 0x16b20adc5f90be6) (w 0x14842344897882a 0x8ba44cc1550492 0x14dc386489b825a 0x7040df80f88e1b))) (q (q (w 0x17d430f83fc837f 0x8b401285ee913b 0x51422c45ef8456 0x227e1398814828b) (w 0x13842d383930a01 0x150c097822a9143 0x2296133873a9147 0x1d4a1a6c1c90699)) (q (w 0x1ad23a9c3f9015e 0x211235ac0c104d2 0xf6c35648458a9a 0x20c612a8830914f) (w 0x1c9a365c2550d95 0x122c23748a98ab6 0x22b60aa81849157 0x1742457c09f01a9)))) (q (q (q (w 0x12dc33a45d18ae6 0x22b612d88ac9163 0x16ca0b9c1730499 0x124410748b38ad2) (w 0xa343eb48b5892a 0x115c01c84548faf 0x22de1e685248073 0x1c6a45cc17b101d)) (q (w 0xa6445148bb821a 0x228e12c88608533 0x90a45ec52d0499 0x23060aa88bf85b6) (w 0x16322f6c5ed0bf1 0xc52461c57507e6 0x17fc31a48c58546 0x231e26f86748c6b))) (q (q (w 0x19d2464c5730b1d 0xb6c2e848cb8396 0x12cc25886748ba3 0x17462ae85d0919b) (w 0x242316c45f0c59 0x13f437148cf85aa 0x17e40a985d491a3 0x23560f4831491a7)) (q (w 0x235e2ba83e30b19 0xc520d4c1a90ce9 0x17c246cc2a103ca 0xdcc28045d98bb2) (w 0x46a2f8c4b50b1a 0x1e1c273411b8bb2 0x10642d745d989b6 0x172c20482c28b5f)))))) (q (q (q (q (q (w 0x1e1e28d84688587 0x11a246dc4db0eca 0x8aa0e5c1cb039e 0x5e618a872702f2) (w 0x612125c2550495 0x237619780410086 0xe4e1cc83930a09 0x1852182c4290609)) (q (w 0x163a30ac54107e6 0x156422644bb8976 0x12ee15084ba889b 0x144246fc5c70dd5) (w 0xcaa470c4c1092e 0x1f12471c2bd0b96 0x5bc23947c583d2 0x74012818682df))) (q (q (w 0x12942518524803b 0x129613988e28947 0x20822bdc57b0fa5 0x49c08c47d385ca) (w 0x11b208cc12d0426 0x11b624584e9088a 0x17e2221c5f70885 0x16322fbc2d305ba)) (q (w 0x9cc11a48218a3e 0x239e20486ea91cb 0x23a609382a50451 0x22aa475c4e91165) (w 0x22ae2b4844509d2 0x23b62b582f70b69 0xc623d1c26d0f45 0x1c72430c86101d2)))) (q (q (q (w 0x1152477c56909ea 0x1da419248f18916 0x141a3b4c7a504e6 0x111447848f383d2) (w 0xbce3d282f291e3 0x1ada0d1c7a50345 0x1e9416246b78f4a 0x1d0e3d28742858b)) (q (w 0x1cca3b5c7a50ed5 0x1e943c247338f4a 0x1dee3d2877a8f0b 0x3aa36bc7a50dad) (w 0x1e9426b40eb8f4a 0x194e3d2865289af 0x1ee2178c7a505e1 0x1e9439047b98f4a))) (q (q (w 0x1dce3d287728e43 0x323afc7a50ebd 0x1e943da400d8f4a 0x80e3d282028f6b) (w 0x1bd23b0c7a50ec1 0x1e9400946f58f4a 0x5e3d280168027 0x1e0a102c7a50409)) (q (w 0x1e943bb47838f4a 0x16fe3d285be8eef 0x1caa18ec7a50639 0x1e943d0472b8f4a) (w 0x1ece3d287b28f43 0x1b92443c7a5110d 0x1e9444246e58f4a 0xdf63d2837c910b))))) (q (q (q (q (w 0x5ca3d2c1af026d 0x8742b582f70f2e 0x3ae2e680ea82e7 0x186247ac2d70bf9) (w 0x1d142ca46198f46 0x163a3a2c4af0f76 0xfe42ca47bb8a3e 0x1ff43da48f78a82)) (q (w 0xbca3dac2bd0aa2 0xca419588f98572 0x1d0c179832491f7 0x23ee47d81f103fa) (w 0x23f6038849d10d9 0xc9419581fd05e5 0x44090861891ff 0x4600a81230016))) (q (q (w 0x48617986e50651 0x1bd443f85810ef1 0x1ba40f884f90dca 0x18662a882bd11c6) (w 0xcac19282ef0dc9 0x1ee437283208dd3 0x68a159c6e90566 0xa742ca4321860e)) (q (w 0x17bc0d383148dd3 0x1c438f45ef8456 0x48c08f823a8e3f 0x1de624e88288247) (w 0x23fc15882bf0241 0x4418e41218b8a 0x4d62f581348023 0xac62a9813f1149)))) (q (q (q (w 0xd541d083a30b61 0xc7626c82f8857f 0x112a414c2ef0345 0x1862225c125095a) (w 0x1f9433346198b96 0x1b940ca4667823e 0x229609f887f0936 0x1862414c2f51051)) (q (w 0x16a230cc5510ffa 0xd3418a47fd89c6 0x171c219434d8b52 0x1cae2e6872a8867) (w 0x140a471c7dd0629 0x2fc3aa48ff89c6 0x11641b6803a9203 0x6340d986528077))) (q (q (w 0xd62481c56b049a 0x11ba482c3bb0682 0x12ac06e490789da 0x109c21940dd8346) (w 0x242e2e388189213 0xda3cac2c90f29 0x1d3201bc49506a6 0xb1411a47418e82)) (q (w 0x1364237474d817e 0x1f7447f490d8b52 0x87c09c81a291ff 0x243e1628239046a) (w 0xcaa458c4b51161 0x5a488c2f10372 0xde2489c401080e 0xe5428143798a36))))))) (q (q (q (q (q (q (w 0x15a438e49158a0e 0xcfc22c491789e6 0xb7c47149198986 0x246e1d6850691c7) (w 0xd6c1af839b06a9 0x5d60e881748737 0x19d248ec14f0491 0x12f248fc3f707e6)) (q (w 0x1adc47e44bd8c5a 0x10f2316c3c30e3e 0x1dac1954921877e 0x88c06c85a29247) (w 0x7cc0d140d99102 0x94443441f383fe 0x1e5c3dc41ff8426 0x21a616888f484a3))) (q (q (w 0x226a47ac2e10e0d 0x249612982130a9a 0x1bd208cc12b0231 0xe943e046f583a6) (w 0x11c2493c57d0b66 0x13ac287492989d6 0xcac27288289257 0x1ec40b644e5864a)) (q (w 0x139416087b91052 0x13841bc416d888a 0x15ec2d685ab09c6 0xd0c0a3845a86f3) (w 0x1ec6026847289cb 0x81419f839f06f9 0xe7e22b84550afe 0xe7a427c54f109d)))) (q (q (q (w 0x153c3d383830a6a 0x122435c439f8982 0x1d403946718ce2 0x125c1cf407381da) (w 0x3b628d876480eb 0x8121cfc3c311c1 0xd3c49446b98706 0x133619f84cc91c3)) (q (w 0xda1d9c3b31255 0x100c2d0403780c6 0xc0419040638afe 0xc8624588248603) (w 0x100e49384f70e95 0x8aa412c4dd118d 0xfb419b48c7824e 0x87435a40a5814a))) (q (q (w 0xfb624b8918866f 0x1fba35ac49111c1 0x17143b647ef8b7a 0x223e2e3888e8edb) (w 0x1b7242ec56710b9 0x14f437648e18aaa 0x239e2e388e68ddb 0x1f123e3c5670f8d)) (q (w 0x9d448047c58912 0x7fe2b081fe9203 0xe7a272c55309c9 0x152c098439f8b8e) (w 0x22b624088ac8263 0x2723adc5490eb5 0x9c4452409d8436 0x1e4e2a287928437))))) (q (q (q (q (w 0x23ea06ec2c501b9 0x9c430c48a584e2 0x4612080108c33 0x1ba2406c5491019) (w 0x48c48746e98a92 0x23ee08f89108247 0x1d4a159c26b0565 0x17143b447538a92)) (q (w 0x5ce13281728ed3 0x2332458c49f1161 0x157446d48cd893e 0x2096250882491b7) (w 0x174a460c2571181 0x42c03f45d38aaa 0x466129811880ff 0x197a3a2c53f0e89))) (q (q (w 0xb2405d465f8ace 0x97431b40bb8aa2 0x2761e6809c8c6f 0x4230cc2bd0c31) (w 0xaa43a9401184da 0x1d162418744921f 0x221e3e088ef110d 0xd72477c41911e9)) (q (w 0x180c36f48f580c2 0x244623f81808c07 0x16fa1a5c6350695 0xd141ac463584da) (w 0xd0c315491981aa 0x133c2cd853508ba 0xc94177882909ae 0xbbe2a7826d0656)))) (q (q (q (w 0x117629885390f2d 0x2222267c4250129 0x9cc3da44d783c2 0x11f424086728a63) (w 0xffc21184368a73 0x19ce1d8885e8c57 0x111419081b90071 0x48e05f81228373)) (q (w 0x154439087cf0345 0xfe01f815e8f2f 0x1fca3e7c3b90869 0x101434e47f383c6) (w 0x1bd4195485f87fe 0x74c0d146f5864a 0x24a61dd835e9113 0xf9a495c4090c95))) (q (q (w 0x17f21f3c40f0796 0x221a496c293054a 0x15f42b485bd0852 0x24be10a822c910f) (w 0x226a498c3b90d39 0xdbc33a489b8a96 0x14d42b8890c9267 0xed41d5452f8a5e)) (q (w 0x24a486c08b069e 0x1c9a016c033005a 0xc62019c2eb02a2 0x2140494727821a) (w 0x24d62e586f4810b 0x46449bc2e5048d 0x1fc208cc2130fa2 0x2b400247f18bfe)))))) (q (q (q (q (q (w 0xc82496c92d0152 0x84c08143218a9e 0x4c605681309273 0x6e249dc2130fe9) (w 0x66c18541b98916 0x94c407430b8332 0x6640cd8308927b 0x10cc1d2850c8333)) (q (w 0x108441e419b876e 0x10ce213843a8613 0x109448b483d876e 0x1e5e4048796922f) (w 0x68a1d9c4910765 0xfc0c041fb83f6 0x7ac283403f830e 0x24fe0aa88da9013))) (q (q (w 0x2a405681570bb5 0x12fc09388e90302 0x1134282837506c6 0xe2056c4db0e1e) (w 0x7944344039891a 0xbe2093c31b062e 0x14020abc4dd0692 0x39c34441e5875a)) (q (w 0x136c22640e781d2 0xbe61da870a81d3 0x141420a80ed1015 0x2b626d8559015a) (w 0x222a076c88511e9 0x78445143758536 0x12fe1708374876b 0x201a1f3c3e70ce9)))) (q (q (q (w 0x24b408144dd821a 0x1c041bc45db9136 0x99c481823486f3 0x1c0610e8169027a) (w 0x1f3a385c15111a5 0x121428147cf884e 0xabc1024485895e 0xabe327877b05e2)) (q (w 0x1a9a178c3ff086d 0x19e2327c6af1216 0x22f23bdc67707b6 0x1084476480b8a4e) (w 0x22f61ed85fa9117 0x193e24484870c9d 0x1aa4353848d02d9 0x138c27084db119a))) (q (q (w 0xeb42bd85050a0e 0x18ac21e840d0cb6 0x1a2c1ff83e1086e 0x7ac2bf888b0d66) (w 0xacc33785bf0d5e 0x19943d086430b96 0x1acc1ff85550c9e 0xacc337857f1116)) (q (w 0x5b6332826d0b96 0x167c386856d04a1 0x141c28284ad0f52 0x12243be843d075a) (w 0x18d4136869f0f42 0x198435182b30cda 0x222c1ff816d07b6 0xc920b6c5cb0afe))))) (q (q (q (q (w 0x99415e81431052 0x155435942518fca 0x1ee40e1807284cb 0xe3c08580af051a) (w 0x193433c86430cb6 0x1e8417780cd0d5a 0x1e2441b826d02da 0x1aac20483f10b96)) (q (w 0x1ce1ed866507b6 0x2b422e80390d31 0x1df416085970f72 0x1e8417786930d3e) (w 0x1a6c33686770c6a 0x1624351892b0cc2 0x172c41b801104da 0x1cc2a784471172))) (q (q (w 0x4433382508023 0x2462008c5cb0b12 0xe621d83a10f9a 0x190c1d8874903d6) (w 0x19bc35686790d5e 0x1ce3c483db1172 0x1df41d8812d0071 0x1cc34e866d0d2e)) (q (w 0x1dec45c86350f42 0x443da816d0f12 0x463d7826d0b96 0x19b431a84890d3d) (w 0x18d435740398cc2 0xf6c33786650912 0x312008c0110072 0xacc30c88af0016)))) (q (q (q (w 0x102400880710eaa 0x1a72008c26d0b96 0x441ce8039914e 0x460b685cb0f12) (w 0x2082039c2ed0d95 0x144c2ca40ad8a2a 0xa4444a410b8b26 0x144455416d8542)) (q (w 0x9b439541c388da 0xace15388c684a3 0x22c20d6c1ad0301 0xc92160c5770aea) (w 0xf6c34a42ef8ed6 0x117614e83148743 0x1072190c4c10641 0xb6c2e9441d8c26))) (q (q (w 0x12160f4848488db 0x2152289c8bd0c21 0xb940484515880e 0x11a40ae84668123) (w 0xb962b9874e82bb 0x19d2233c47f127d 0xfd414b82ab11fe 0x16f4178429787f6)) (q (w 0xe4c27088e085e3 0x11a6155858e87f7 0x1bb445082970c75 0x1c0214bc4af0ae6) (w 0x33c30880c100d2 0x1d1223fc6650192 0xafa2bbc69307f2 0x1abc361871f0b82))))))))) (q (q (q (q (q (q (q (q (w 0x5843a6864d0aee 0x8ec35889030a52 0x4f40348775046a 0x8741278665000e) (w 0x11fc43c86a70ad6 0x96433f825f0cf2 0x304308447f84c6 0x30423f45778172)) (q (w 0x184223fc25f0cf2 0x4f42c9c0cf0192 0x19fc12f867904c6 0x33c2bb459584b2) (w 0x1dc43584597846a 0x165c14685930eea 0x165434989010c9a 0x19e4131824f0ade))) (q (q (w 0x1acc12c867f04be 0x98c23f859284c7 0x1842131c2590cfe 0x184223fc06500b6) (w 0x7122b7c05f00d2 0x2120e2c4410396 0x1d44081405d80ba 0x79c087831a810b)) (q (w 0x72e0fb876a8207 0x1fd20fbc1e91221 0x7a422e45958ace 0x165e28f863a88bb) (w 0x191a2dfc7b11005 0x12dc08545d3888a 0xa1407c42ab8556 0x5f412440f381e6)))) (q (q (q (w 0xa16151885882fb 0x1dba309c10f1095 0x1d9c2d946358b82 0x193e270891e8c8f) (w 0x199e0bb830d0cd1 0x20aa334c79f0871 0x14fc259870f034e 0x19de431843a834f)) (q (w 0x80a17dc2fb1245 0x206a0e5c7850396 0x1ee435c4203877a 0x130c47841f983f2) (w 0x130e12c846c877b 0x7e233cc2db0ff5 0x78445d41f98b92 0x1ae629e88c88d3b))) (q (q (w 0xb6c26d87870ff5 0x3242fd46cb8aca 0x6cc44445fb819e 0x147c15947018502) (w 0x992386c5490e6e 0x8419e42658ab2 0xb74169845e8043 0x15b41a9816e8e1f)) (q (w 0xf3e1e7858682df 0x161e34082a30c95 0x1acc395c3db0d45 0x1d3e2a988228e8b) (w 0x1aba3a8c3c1012d 0xcdc289476787b6 0x1c623b5c0c9019e 0x72427f839907c6))))) (q (q (q (q (w 0x155418a866b0b52 0x20341bd85890d7a 0x14f414e86cd0ae6 0xaf403a85308393) (w 0x1c4a27fc5c70c5a 0xdec31845318a3e 0x14f43ce858f069a 0x16441f185730aaa)) (q (w 0xa2c1cc853d0ae6 0xf6c373434d8dc6 0xbce2d282f30cca 0xa8418a81ab0b1d) (w 0x18c616d88c48357 0xbc229cc5390ce1 0x153c26642f18842 0x18b62e6862c899b))) (q (q (w 0x1f4a335c5831115 0x125c10146718ac2 0x2462b080908407 0x1d22a3c5471185) (w 0x94c01940758b92 0x1af62b387d08067 0xaca0abc56302ad 0x97438642b38a92)) (q (w 0x1c3625087f08d9b 0xaba0cdc5c70335 0x94c49c42af8b9a 0x17662ae85d88e33) (w 0x722042c5450109 0x120c14b41c984be 0xde63008378852f 0x23208cc5610231)))) (q (q (q (w 0x75604c809303aa 0x1acc33f88a30d05 0x1dd61e186348ee3 0x3ce1b681bf01e5) (w 0xef20dfc5cd105d 0x160c18443bd867e 0xfa437543098b82 0x1e7e2e68785837e)) (q (w 0x21aa3d0c6530f7d 0xd9420547b18ca6 0x1ee608783188f6b 0x194a3d0c56b0f41) (w 0x1c2439947bf8f5e 0x1cce3bb86348e13 0x14d425581d108dd 0xedc1d547778ad2))) (q (q (w 0x3600685128757 0x110e25184430a49 0x128e34c84810cd9 0x16423e6c5c10e09) (w 0x1a5a1f1c57507c6 0x1f4e35387d187b6 0x1f9620482c901f1 0x116a0e3c1c70301)) (q (w 0x91a22dc48d0686 0x10da13ec27d04f6 0x44c42547f18802 0x1aa41ed86989007) (w 0x91c06b822c9037 0xe2404c40d78426 0x1ed63da842c9043 0x21b2365c1550d95)))))) (q (q (q (q (q (w 0x1b940c746b78d6e 0x9c6138813f10fe 0x6cc32383a9041d 0xea617b8329064a) (w 0x1b6a372c49106a9 0x9542a18723125a 0x1dbe2e1876e9047 0x1ffa425c1550485)) (q (w 0xb6430947ff8a52 0xd461a8835c90ab 0x1f8e29f847b0fc5 0xc9427c81d3041d) (w 0x13fc15e85cb094a 0x163242cc2730c32 0x1acc2b986e309fa 0x21ae43986c690c7))) (q (q (w 0x218e35982ed10c5 0x1bac439c4971231 0xfe443186af0b9a 0x19fc1ae88590d62) (w 0x1a940678657009e 0x1a0c13983ad0cca 0x1a4c2a080bf0c9a 0x2e4060861100c2)) (q (w 0xf24441824690b3 0xf0c3e648638a46 0x7041c584a690f3 0xa160f682848383) (w 0x1bb21c5c3531001 0x81c0fd480187e2 0x81e2a284ba83f7 0x1c2225dc5c50cd5)))) (q (q (q (w 0x168218ec347063a 0x72c1d443478a5a 0x1eb2090c5c50242 0xb5c22f41cb8832) (w 0xb6408787468753 0x13f440084348a5b 0xf7c35244fd875a 0xd4c24680ec87bf)) (q (w 0x136c45886a907c2 0x3b634584e109c6 0x11fc41a804b01dd 0x141420683ad10b2) (w 0xa5c35380ed0b4e 0x1844186868b0d56 0x15cc2d280b90182 0x1bb40f0842f0aaa))) (q (q (w 0x2fc326869307f2 0x1b1c20681be8b43 0xabc075865b0cfe 0x1aba2d3c2730cca) (w 0x15042d387db0b42 0x2fc326869307f2 0x3b4146873c8b43 0xa5c35386ed0b22)) (q (w 0x15542a0868b0d56 0x1f6c2b9869307f2 0x30430882730b42 0x1a4c1fc85410172) (w 0x9c2076c0bf0c9a 0x19bc35486a702d6 0x11dc244847d0906 0x30430880ed0cca))))) (q (q (q (q (w 0x11fc04940ed8172 0x1f410783b9010e 0x10141ff81d30d5a 0x1bd430c832509f2) (w 0x154415e85cb094a 0x199427d80ed063e 0x30430880bf04e6 0x68410240ed8172)) (q (w 0x169c18f41a183f2 0x199407686af09fe 0xaf42a881a081db 0x68615e832b0412) (w 0x21da102c3370b25 0x171c38142718ed6 0x71e0a881c6852f 0xe7a195c2730f05))) (q (q (w 0x133c01c447f83f2 0x16863c484cf85e2 0xedc2db87010a19 0x1014356842509de) (w 0x242c26087a707fe 0x1dea277c57d0cca 0xaa4344432b8656 0x1b5230cc0af0b4f)) (q (w 0x1d0c3bd46f58842 0xf0c24887328e03 0x1c260aa86a88e07 0x1cce1ff84050d59) (w 0x1ce215ec2bd0ef5 0x1094356473986ee 0x14c43fd473d8842 0x1d3a3a1c2db02aa)))) (q (q (q (w 0x16d23a7c4450916 0x68a3b5c5690b06 0x1ff43174287850e 0x1b142d483990cea) (w 0x32c06385128c5f 0x20061ed869e8ff7 0x149242cc3f10109 0x2004357486390c6)) (q (w 0x86e038821a90ff 0x75210bc217116d 0x324289488380ee 0x222e1c384a69113) (w 0x1aa2453c2a90d71 0x241245bc5590aae 0x1c035886d0dca 0x1aca1a0c34106ca))) (q (q (w 0x10f2372c6b10dda 0x102a461c43b07d2 0x17343cf843d04a2 0xd04008800b0786) (w 0x102c375400b90fe 0x173400882510f0a 0x19341ed864a84a3 0x21fc3d78250918b)) (q (w 0x33c064836684a3 0x2e00582510f5e 0x122c26081f90a21 0x6bc11441f98b92) (w 0x94600586c2835f 0x5a1b3c3a10d49 0x147c4064017879e 0x1dae210876a879f))))))) (q (q (q (q (q (q (w 0x167a463c3c10879 0xa842ff459f8812 0xf3e1e7822c9193 0x1ac217ac2f50df1) (w 0x144a31bc6830c6e 0x35440f80c900ca 0x233639c833c8df3 0x1c9625785450e49)) (q (w 0x1d0235bc3c30d6d 0xd2a2a2c4af0a8a 0x21023a0c2db05ae 0xf6c32c44f389e6) (w 0x84c12b81789083 0x234e202803882f3 0x152414e856102f1 0x71c35e85da91d3))) (q (q (w 0x176e0968213106e 0x1d7a476c567127a 0x23a23afc76111f2 0x95c407476185b6) (w 0x224183810891d3 0x3c403c80dc8113 0xa8c32640798112 0x6d403e40dd8d06)) (q (w 0x3203ec0970126 0x101c48984010026 0x4e2bf8038801b 0x5a049c4e11161) (w 0xeec01c4017844a 0x42614a859081e3 0x21ea0dac1e10131 0x108401c422585b2)))) (q (q (q (w 0x231c21b839d060f 0x8b41eb810a90f7 0x2092463c5490fd6 0xdce281850706e6) (w 0x165e2578597118d 0xd4601c888506a1 0x4be259812f1055 0xea20fbc15503ed)) (q (w 0x6dc0a243a985a2 0x6de15d877a828b 0x50e0a182b9046d 0x169a01ac0350ef5) (w 0xf8c20f42bb814e 0x107e248877487c7 0x16ca3bac40d0e0d 0x1dea278c4f110b6))) (q (q (w 0x8843bd40bf817e 0x1d42a781b88443 0x128c24387d30da2 0x19b433084fb0b12) (w 0x165434c407587b6 0xedc47687d303f2 0xf741b3885f1256 0x1a6c3bd821300ea)) (q (w 0xf6c336825b0cc2 0x1d413981a080eb 0x1bac1ed86610b92 0x1dea03ac5c906ce) (w 0x16bc32c41a184e6 0x7e61e089308373 0x1ec02e80bd1059 0x38c49587cf0072))))) (q (q (q (q (w 0x24ac41a842303f2 0x4e43bd405d81c6 0x4e611b877a817b 0x1dea11bc23b0ef5) (w 0xae43bd42398472 0x8f611e877a8477 0x1dea11ac2350ef5 0x89c06240c38186)) (q (w 0x2e605c877a818b 0x1dea060c0c10ef5 0x154c3bd42738aa2 0x9d613a877a8573) (w 0x1dea09ec13d0ef5 0x9a43bd426784ce 0x87610e877a84d3 0x1dea166c2270599))) (q (q (w 0x87c3bd42338466 0xad615a877a843f 0x1dea15bc2b70ef5 0x51c3bd413f827e) (w 0x9e61138278828f 0x5320a4c2270291 0xb243bd414d844e 0xb1e163877a8593)) (q (w 0x1dea1e0c73b0ef5 0xa43bd42c5858a 0x128e27c877a8053 0x1dea27cc6fd0ef5) (w 0x1dcc3bd45518e42 0x14ae295877a8aa7 0x1dea0cfc227033d 0x16e43bd45958f7a)))) (q (q (q (w 0x17263f6877a8b73 0x1dea336c6f30ef5 0x1e0c3bd46d1902a 0x1bf643e877a8de7) (w 0x1dea390c8750ef5 0x1e643bd447588ea 0x3e113800e8e77 0x1dea3b9c89f0ef5)) (q (w 0x12943bd4337866e 0x1da63b4877a894b 0x1dea0b9c1730ef5 0x22943bd42b18562) (w 0x8fe11f877a8f07 0x1dea075c0eb0ef5 0x1e543bd474d8e9a 0x2ee05d877a8f2b))) (q (q (w 0x1dea272c4e50ef5 0xabc3bd47978f2e 0x1e66472877a855f 0x1dea079c22701e5) (w 0x1ffc3bd42278fca 0x816102877a8f7b 0x1dea076c0ed0ef5 0x13fc3bd427184e2)) (q (w 0x15de2bb877a89ff 0x1dea091c1230ef5 0x1d3c3bd421b8436 0x1d7e3af877a8e9f) (w 0x1dea03cc0790ef5 0x84c3ac41438286 0x12d4257862e8eb3 0x91c2838219096e)))))) (q (q (q (q (q (w 0x1b8c206841309fa 0x190c24481eb0516 0x1bc45c866f0ae6 0x8fc06a8755063e) (w 0x199435580ed05da 0x19fc43b86570d16 0x3b60d086d10b26 0x14cc17981430d4d)) (q (w 0x16c42db84af0a4e 0x102c26c831f07d6 0x141c282800d0e66 0x10ec1d683b10776) (w 0x1d7c32181eb0daa 0x1e0c0d0866f0912 0x1abc07687450b8a 0x22cc38441438cca))) (q (q (w 0x75c28f85710492 0xc9414687010b22 0xaac03f82cf0652 0x10f41f8800d118a) (w 0xdbc3c483bb063e 0x50c20684250e7a 0x1d7c45c866f0c86 0x3b43a285c50f06)) (q (w 0x164c32b88770cfe 0x199435581a10da2 0x1a4c2a086af0d16 0x1ac235890480ff) (w 0x16cc2c987a309ee 0x67c16684ab0506 0x15ac19483250366 0x10f4006878905ee)))) (q (q (q (w 0x19fa076c5c50776 0x2bc07681438d12 0x10f400688c50552 0x1cf43c483bb063e) (w 0x1fc3498665084a 0x2bc0a140ed8b8a 0xc7c33581438552 0x34399840b118a)) (q (w 0x1b5421d83b10776 0x1fc34985c501da 0xa0e3c6859281db 0x3b410988670e89) (w 0xa0c33f887700fe 0xaae45c878d0cae 0xb3621286c70e89 0x1bac206831f1226))) (q (q (w 0xaac0df88e70b9a 0x19fc30880b70eaa 0xaae3c686570506 0x1734375887306b9) (w 0x1cc3a243eb8786 0x13c05f83eb01da 0x195c155881f008a 0x1e3414188770cfe)) (q (w 0x3e007881e809f 0xaa435885cb01ad 0xc7a06bc2550d12 0x35c33f80110f1e) (w 0x1d1402788c5015e 0x150403f80ed04ca 0x24943e9407f8d26 0x18b4407866508fe))))) (q (q (q (q (w 0x1a4c27d800b0cfe 0x35c30c831e81af 0x19fc02788c5015e 0x1a4c03f84fb0016) (w 0xabc27f87b481db 0x1bac3c280ed0de6 0x13c03f81bf0b9a 0x9b40a1404f8cca)) (q (w 0x1fe349804f0342 0x2bc03f80d70d61 0x1fe349804f0342 0x20442b9850b0cb5) (w 0xc7c39e86ad0e8a 0x1fc46288e7080e 0x17343758785081a 0x13c136867f037e))) (q (q (w 0x196c20682cc80ff 0x35e1d888110876 0xf2429287f50239 0x164414a85f90cea) (w 0x15cc01982e5096a 0x35c2e287450dca 0x1aac1f8800d071e 0x1abc18f82b30d16)) (q (w 0x93c2a0887700fe 0x19bc136867f0426 0x1a4c02781a104ee 0xec4435865a81af) (w 0xcc443140ed8ce6 0x247c35682e506de 0x17fc32d84e10846 0x119c33886c70dba)))) (q (q (q (w 0x15cc34586ab081a 0x22c41e981088287 0x136c25784b50886 0x7ac282850709c2) (w 0xe41d6864307c2 0x50c28a8435106a 0x1a2c2b9803301da 0x150435784890566)) (q (w 0xeec35640ed8426 0x171436488930dea 0xc7c06b80ed0e8a 0x9dc33781a1049e) (w 0x13c136867f10ee 0x202206bc07f0d26 0x10f42568643075a 0x172c20482c30fee))) (q (q (w 0x1fc357848901ae 0x1fe02782770cde 0x4e1ce80130b39 0x1ccc40880730cb5) (w 0x153c26787450026 0xa343a485cb0f12 0x243c3ac822f0d62 0x84c03f88c5015e)) (q (w 0x9b40d088770cfe 0x1504027824f04ee 0x111422d40138d26 0x1b141cc841c809f) (w 0x10da039c5730b52 0x1534349407f8eea 0x19da057c0a7045a 0x35e21282f70b8a)))))))) (q (q (q (q (q (q (q (w 0x6a2076c0cd0cb5 0x140c46b827b0fba 0x1b7437186b91142 0x15cc29e85550be2) (w 0x50e00986a48213 0x6a632c83db0cb5 0x8d2078c3b101e1 0x1f8433a41eb824a)) (q (w 0x121447981cf072a 0xcec2a241cf895e 0x12bc2a3891f0cea 0x87c15a823c845f) (w 0xa0e28b878684f7 0xb12155c2911191 0x1e9203cc0790112 0x22625784b70bda))) (q (q (w 0xad622285690b7d 0xf3a161c2a30bad 0x33433e42c58a92 0x1034340828b05b6) (w 0x1bac21a86a10b9a 0x232a166c3c311be 0x55c3f38707089a 0x152c23c812f11b6)) (q (w 0xc7c2e58681025f 0x10d420686930f5a 0xe4078836f087a 0x1a7c33986870d36) (w 0x55e23082cd0f52 0x190434081ed0db1 0x10d441a8853075a 0xb3634f84610f52)))) (q (q (q (w 0x12c43f183710a01 0x172c3498681025e 0x1ea4343869b1022 0x1eb4350847908c2) (w 0x108c166412f8d3e 0x1a84097885f02ae 0x1eaa097c69f0f5a 0x1a040ff8157819a)) (q (w 0xb3442f88110b96 0xb3634b812f081a 0x10d2172c2e50d3d 0x12bc17283f103ca) (w 0x4bc20682cd0d42 0x1ea434f869708f2 0x18b403a412f88c2 0x41c0774075885e))) (q (q (w 0x1841a888b50876 0x1bf41ff81d3110a 0x8fc49a83250946 0x9cc0d082bd094a) (w 0x3be2e587890cc2 0x196431588110071 0x133c35180ef0cf6 0x172c34c86930f12)) (q (w 0x41e21786c281df 0x8da0f2c6d10ff5 0x1d7a166c5270a66 0x102c1ce42e58342) (w 0x1b0a198c36506d2 0x167c35843518026 0xa3414d829d0c9a 0x4d61d4813486d3))))) (q (q (q (q (w 0x9221b8c8250505 0x19fc2b2815511d2 0xe563378211043a 0xe763de82cd0c8d) (w 0x19fa1ddc3df0d25 0x8e4108821d0c72 0xf3e0a386568793 0x98c13882b90791)) (q (w 0x198c04387328793 0x7a435785c70462 0x215418c864303c2 0xc62043c26305b2) (w 0x84416c824509ae 0xac402f81390cfe 0x98c13882b9027e 0x2fc326810d0aee))) (q (q (w 0x21c1ef42318792 0x98c42a864300b6 0x19fa02dc64d021a 0x8c4337805b0b26) (w 0x3042bb80dd0d62 0xc3434983c9017e 0x88411c405b851a 0x8c605f80d4810f)) (q (w 0x434321864d00de 0x30432b4245821e 0x8d21e9c05b0793 0x16c14683d3079e) (w 0xf2607d83c880b7 0x7841e7c91d0319 0x11d42b7826304e2 0x8dc10887210cfe)))) (q (q (q (w 0xf4e09f82b90792 0x16ea0f9c1f3079d 0x634091842903ae 0xb3c0a7864d0d4a) (w 0x1dc41248113022a 0x98c186831b062a 0x19940f986430cfe 0x15bc02d826304e2)) (q (w 0x19fc16687bd08ea 0x8dc10f82110e42 0xf4c09f82b90792 0x15dc39080d0822b) (w 0x19fc0f087108247 0x48c02680cf031a 0x11d42b781150cb6 0x45602d8263027e))) (q (q (w 0x44435786630d49 0xc5c46a864303c2 0x195c16c8103062a 0x98c003804b008a) (w 0xe5402786a8800f 0x1c2bb82370c22 0x16c08a866f0cfe 0x15dc11b82210572)) (q (w 0x16c15c867f000e 0xc5a003c1150cde 0x195c16c8263048a 0x19fc02d8007028e) (w 0x43432d4007840a 0xd941dc807c8097 0x1f61a8868280b7 0x18419a4007800e)))))) (q (q (q (q (q (w 0x1632088c35f06ae 0x194c2d941158a7a 0x51e24682b48247 0x210a0c6c8b10211) (w 0x10c0ad41f38b82 0x87e1fc82c282b7 0x1de03b80c301f1 0xd8a122c5c70871)) (q (w 0x234a138c4130836 0x101437d42b587fe 0xb361ed80128587 0xcd63a285cb0b41) (w 0xbb42e5807f01dd 0x21fc078862b0352 0xcd42e586eb087a 0x1c1c43f407f859a))) (q (q (w 0x6a420682ed00ea 0x217c1d888110876 0x172c34980ef00fe 0x203a03ac2cd066a) (w 0x4f411a407f84ee 0x7fc35942778cce 0x245c42f86d285db 0x84c2a185ee866b)) (q (w 0x16721abc259106e 0x22521b1c59b0f92 0x1eb42f888cf05be 0x15cc39b84db10ae) (w 0x136c14184e685bf 0xe5614e85968507 0x722158c2b1101d 0xa1432041c985b6)))) (q (q (q (w 0x19041ed86428763 0x1d4008867e8773 0x15f42de85988793 0xf4e131868c879f) (w 0x196c48489210d59 0x15c42bf85ab05c2 0x13bc13286b31032 0xf7e1e486830b8e)) (q (w 0x1ccc32684270095 0xf2434183df0812 0xf4c341404b881a 0x171c27786b30792) (w 0x10cc32d43d3851a 0x171c39983b707a6 0x78438d865a87a7 0x1a0c131819b1212))) (q (q (w 0x13bc35984c10792 0x10341ef43ff8b8e 0xffc35683bf048a 0x171c1e988190afe) (w 0xefc025824487a7 0x43c321404b87a6 0x66c48481fb0cb6 0x15fc2c0804b0d5a)) (q (w 0x1a0c2e386651032 0x12e1e984c10792 0x4340cdc8110cb5 0x12c20487330c9a) (w 0x171c1e4868307a6 0x21bc41e87328097 0x1c6a0fdc04b0b8e 0x43417087df03c2))))) (q (q (q (q (w 0x19341db81fb0cb6 0x1e9c20487330ae2 0x1acc132804b10de 0x98c2e384ef0982) (w 0x1932025c3c90d06 0x78413188bb11ce 0x206a0fdc3c90d06 0x11dc23d850f09d6)) (q (w 0x171c0fd83b2848b 0x239c1d380268767 0x203c3098643105e 0xb841b284c9093a) (w 0x98c2e383b703f6 0x190a013c3c90d06 0x98c2e386131122 0x1de440783c90d06))) (q (q (w 0xb84013850d074a 0x1a0c2e383b703f6 0xcec30540278792 0x16a43f1857902ba) (w 0x143c28884d9095a 0xecc40d8441004e 0x1aac17081fb048a 0xf2434185c70d16)) (q (w 0xedc1c7804b0d4e 0x14241d1871e804f 0x57624e83b70b8e 0x14fc224833911f9) (w 0x12c353815d095a 0x53c389867e82bb 0x13ac23886b30c92 0x110440d8917069e)))) (q (q (q (w 0x12740ae8521087e 0x1a0c131804b0d4e 0x1ccc46f415d8792 0x21540ae880e83f7) (w 0x206c33f864308f6 0x109448b856b1122 0x1f3432d81fb0fde 0x12c35385c704c6)) (q (w 0x9c349415d8786 0x9940fd88110cb6 0x9e2e3815d0d66 0x203a0aec195101d) (w 0x88411b413f827e 0x2e404341958172 0x7ee256838c810f 0x6841a8881f1179))) (q (q (w 0xa406a40c7818e 0x8e2014c1a1018e 0xd42063c5290a6e 0xd44122c3a107ba) (w 0x1e6408f87690677 0x1eac3bf865886cb 0xe361a883db0e8a 0xc8a1d0c0cf1111)) (q (w 0xae4156814b0616 0x16e428982390192 0x68440f80d50056 0xe32156c3650f32) (w 0x47c11f831f06ca 0x9dc1d081a10f32 0xa601486c3055a 0x207c06a802b0a25))))))) (q (q (q (q (q (q (w 0x47e198842c8057 0xaf406880150656 0x17343c281bf036e 0x543d782ae802b) (w 0x17141ce40158342 0x4943bf87450dce 0x122432c877d030e 0x22e440783db0f56)) (q (w 0xaf418f823b06a2 0x21fc06a806f00a6 0x1dcc01480150ff6 0x560d08755103e) (w 0x912029c3db06a1 0x5ca00ac351002a 0x1962068c5c50f06 0xaf418f80cd0396))) (q (q (w 0xd441ed80150052 0x34434c869f0d46 0x198438080eb05ea 0x5410e833b07b6) (w 0x560d083510052 0xd441ed80cf0df9 0xbac0c64029802a 0x3a442b8091082a)) (q (w 0xf6c34d88370eca 0xc7c26d847d0ae6 0xf6c014867d00ea 0x1e1408f409186a2) (w 0x1a7c2e682af037e 0x2fc0d085a50122 0xa433e80750f5e 0x24600a835107b6)))) (q (q (q (w 0x147c04484690bf1 0x90c12482e305d2 0x60402b85d50d9e 0x1df40aa885d115a) (w 0x203c45c85390c82 0xcac3c182e50d3e 0x14f404887450b8a 0xa433e8075063e)) (q (w 0x231437e869b007a 0x2fc060883707b6 0x158c3d78461002a 0x203a014c6c306a2) (w 0x246421e403d80be 0x1bf410d803680bf 0xa400a86990cc2 0x1df4257891a806f))) (q (q (w 0x51c172869700be 0x12243bf86a30b8a 0x32c32c8037101e 0xd4433080ef063e) (w 0x13ec0d080cf0cfa 0x1a6437e835300c2 0x14c3618029002a 0x1a7c31286c2806f)) (q (w 0x14c37e8699006e 0x203a00ac029002a 0xe6438640298322 0x147c28c8679006f) (w 0xfa41c386ac80c3 0x1f04493859b0b3a 0x374358857d04e6 0x43432a4091851a))))) (q (q (q (q (w 0x2e606080b90032 0x195408980650c7d 0x19431e40cb8c8a 0x32c086810f0032) (w 0x6640f80d50192 0x9a400c80cf0171 0x43c0d44019819a 0x3341d080650772)) (q (w 0x2e63ae865880cb 0x19406a40cb87b6 0x661348019017e 0x14f425c87390fc5) (w 0xc4446886ec80cb 0xeb421c866907e2 0x3a60de83c081a3 0x3ae1e18497052d))) (q (q (w 0x180a077c5c70585 0x1274407411f8afa 0x5ce1ed869a828f 0x92a019c5610065) (w 0x97422e418d8ab6 0x686250834a8323 0x48a0dbc25703ed 0x127c25e41238ad6)) (q (w 0x7de12c852c8397 0x24a10dc4a10e81 0xa74162409389c6 0x22624f80888477) (w 0x238a11fc25910a9 0x159c2ed42458ae6 0x13e414380c68493 0x203a063c5370a52)))) (q (q (q (w 0x80440741fd83fa 0x4ee09d880e8403 0x203a05ec0bd101d 0x82440741f183e2) (w 0x92e24c880e8413 0x203a12bc48f101d 0x124c407425d8936 0xa1e24a880e84ef)) (q (w 0x203a135c26b101d 0x624407420b8416 0x7d60fa880e8313 0x203a036c06d101d) (w 0x1a4407407180e2 0x4f609e880e80d3 0x203a137c26f101d 0x584407426784ce))) (q (q (w 0x58e0b1880e82c3 0x203a0b2c165101d 0x5a4407416b82d6 0x5060a0880e82d3) (w 0x203a0c5c18b101d 0x9d4407416782ce 0x63e0c7880e84eb 0x5c20c9c193101d)) (q (w 0x5dc0a5417182ee 0x5260bb81488297 0x83a106c1770419 0x5dc13c420f82ee) (w 0x9e62ae82de82ef 0x64a08cc2530231 0x1c41ad42538412 0x7640b84297828e)))))) (q (q (q (q (q (w 0x8640e6806083b3 0x19e410382470486 0x94a030c57305b6 0x1c40c941cd84d6) (w 0x9bc03880288433 0x220409d882884a7 0x68a09dc26b0052 0x2142156c20103ea)) (q (w 0xd0c01d42af853a 0x51c1ae403b8282 0x158412342bd80e2 0x1ae4359424785b6) (w 0x33c28942c38d62 0x144a16fc8af058b 0x1a0a022c2df008a 0x1d4a172c25f0286))) (q (q (w 0x5ac23842eb8536 0x12bc45342f586a6 0x68c111813a8617 0xa40fe81f1029a) (w 0x4ee14381690326 0x306060813d0469 0x5360ae81750051 0x5d60b482770325)) (q (w 0x17c2111c295125d 0x15ac3d841a18342 0x5a412b85d28647 0xcee0a788a88657) (w 0x17740c1805503dd 0xa4c41180a90e16 0x4b444d81c7054a 0x4c610981310e32)))) (q (q (q (w 0x16642a8837f09e1 0x9cc2be84c7023e 0x51c0b381cc823f 0x13a417a4167807a) (w 0x2f40ae4183828e 0x11e0b180470346 0x58e13b8165120d 0x19f20b2c1550e7d)) (q (w 0x4634080750022 0x92c26282010a21 0x7be397877680eb 0x68a149c4e90c6a) (w 0xc9c2c284f503fa 0xcea152c5b50b6e 0x1fc19442f5859e 0xcee0bd884a864f))) (q (q (w 0xe2023c047031d 0x8243b78381076e 0xd2e274830904ee 0xd461df84cb0a19) (w 0xd6e25d80d70071 0xf41b2c0690a25 0xb1c05e83c086ff 0xd8a163c27304ce)) (q (w 0x9cc2a982c70562 0x99e13387af0afa 0x1b6105806d02b9 0x57208fc11f0071) (w 0x9ec0fa804706ca 0x65412580bf0e9a 0x11e09f82750572 0x1ca416c815906ad))))) (q (q (q (q (w 0x102443d427b8aae 0x9d400342b18b7a 0xd5e013831e858f 0x7cc2da85830071) (w 0xbcc17743658b82 0x171417d81fd03e2 0x72c11d41f180fe 0x1e3416f41cb8446)) (q (w 0x195a0fec07104de 0x2bc055803b04f6 0x2be3d582130d12 0x84416783030805) (w 0x7f4462884506ea 0x196c12f856b04de 0x16f417880f10e0a 0xac41dc422387b6))) (q (q (w 0x1eac42381f7118a 0x3c4382865b0446 0x16f41ed86af05e2 0x7f412e80ae83ef) (w 0xbac1ca88c50d4e 0x1c40fb831f053a 0x97c1ed881b0d5e 0x1c435b82bc815f)) (q (w 0x17040a381f78786 0x17040fb40af815e 0x2bc23b847d0d5e 0x1aec361881b07b6) (w 0x249c42f843c815f 0x7f44628375059e 0x1964040867d0ad6 0x16f417880f10e0a)))) (q (q (q (w 0x6d20fbc25f0d26 0x43416f8633005e 0x190432c83c50df2 0x1c412f8285019a) (w 0x114c253402f84de 0x14440ae81bd070a 0x1964086863303c2 0x51c2e087cd10da)) (q (w 0x2314017869f0786 0x1a84038826f03fa 0x19c325402f83ee 0x7b400286410152) (w 0x1a6c18d812703c2 0x150c39180250d0e 0x15d41b9406784be 0x4d4257863b0dd2))) (q (q (w 0xea093c2d1053a 0x49c14c869704ba 0x6340ac80670626 0x21e434f86cf1062) (w 0x1c8c0538659004a 0xa7410982af0102 0x7dc01786a10cfa 0x1a6c2a186c300e2)) (q (w 0x97c34986990d0e 0xc8a017c0af0d02 0xfb4156818b0312 0x7cc21080390406) (w 0x170403a87bf0f42 0x21e432c40678786 0x1b0c033867d0102 0x11f423d869f0d2e)))))))))) (q (q (q (q (q (q (w 0x1a0434c8693005e 0xdca017c7af015e 0x242033c3f30b16 0xa342ca83630332) (w 0x2314382865b0d82 0xbc433687ab01e2 0x16f42be827304ce 0xb1c13a86bb04c6)) (q (w 0x231406e88f680eb 0x1d418f84af0123 0xf6c16386a709f6 0x1d603882750462) (w 0x9c436831d06b9 0x1abc0a383c30b82 0x1c416386a700ea 0x19b2057c3db0d76))) (q (q (w 0x2bc35441278afa 0xbc1ed86c3116e 0x4d60fa815c815f 0x206c23d82c70d4d) (w 0x2be01780af07b6 0x56603882750461 0x1340a64189805e 0x1c412e813f0052)) (q (w 0xd8a0c5c02f04ea 0x4e42de857d017a 0x84414686a10b92 0xb644098763111a) (w 0x1a0433e82590316 0x19640c4864b0d26 0xbc13a86c303ca 0x4f42fd40bd815e)))) (q (q (q (w 0x62636885fa8273 0x2bc0178275017a 0xa4028814c817b 0x1cb437f869680a3) (w 0xce40288125027e 0x1b0c1e1886d057a 0x2f40a380af0d32 0x146017827500e2)) (q (w 0xf0c2e082bf0579 0x7d437e80c70d86 0x15ac09c815d019e 0xbc038827500a2) (w 0x2f40a380af0cc2 0xe6a028c053005f 0x32406785130686 0x192a057c25d00e2))) (q (q (w 0x1fc0f880d50576 0x4435087af00e2 0x1b0c0178051061a 0x2f4057867c817b) (w 0xcc41aa40af80a2 0x171403880cf00be 0x9ac3d7856b0242 0x2f433e84bb01e2)) (q (w 0xc3405786c30022 0xbc00a802f00a2 0x574199829680bf 0x59c0a380710192) (w 0x19f2057c26b0412 0xfaa028c051017a 0x51c038807f0d6e 0x59c1aa80ae817b))))) (q (q (q (q (w 0x51c104881d00a2 0x54017805f0b86 0x1efc06c402f805e 0x9bc12981930362) (w 0x1460b4828700e2 0x17e17884cd0071 0x28419f83ef0071 0x3cc28984590146)) (q (w 0x29c092800d0076 0x2114157822b118a 0x84c038825f0a82 0xc7c14e80510f56) (w 0x1b0c222883b00be 0x17e3d7802f050e 0x11142b4847306a6 0x17a050c02f050e))) (q (q (w 0x17e01780a102d6 0xad417880f10879 0xc7c050c5bd122e 0x17c3538483072a) (w 0x1b0c1ed802f0d5e 0x5d202fc6bb04be 0x32417f837f055a 0x5a42d1826f1102)) (q (w 0xd42051c4e904ee 0x16c4091873d0402 0x15a40b4846f0a6a 0x2be2e0827709d2) (w 0x190c16787b90cb5 0x78410585b30602 0xf0c20f82930e5e 0x1704274856904be)))) (q (q (q (w 0x17c13b86c307b6 0x14c35d87af005e 0x17e2b487f880a7 0x20ec0d180170a25) (w 0xae41de804f02c6 0x15a4222874f027e 0x1aba00bc18304ee 0x1b0c1ed805300ea)) (q (w 0x17043f7811e809f 0x5e3d7801680eb 0x12b41ed80f70121 0xa042e083bf0a12) (w 0x222c47581c10512 0x1cbc1498509055a 0xdac01c83bf0702 0x170403a831f002e))) (q (q (w 0x13c27482770612 0x14c01785690f5e 0x5e02980150d86 0x1db437781010549) (w 0x17142b4842905fa 0x1ebc028404f80fe 0x7dc0084051805e 0x10d2029c0170d86)) (q (w 0x754006807b060e 0x19041e282f90716 0x894432810f0c96 0x14433e825501f6) (w 0x1c401782870d86 0x1d600b80530d42 0x1ba41d483770c09 0x12bc14c87eb1062)))))) (q (q (q (w 0x1b3c01d86970f22 0xabc39180a7004a 0x95434f85430d36 0x1a8414e80710426) (w 0xa1c028867d00ea 0x9600b8053005e 0x22bc06a80090189 0x1a0403f81f1009e)) (q (w 0x1ebc0288071004a 0x263618017005e 0x1b5c02f82ad0339 0x13a42b484290596) (w 0x962e0830904ee 0x1a4c04080a30cf9 0x19642e0834b0d02 0xbc3618009004a))) (w 0x4c0170f5e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994134176776196),(3,125906430115892),(4,17113194536),(5,123708011634800),(6,123709890871453),(7,101165539844149),(8,139103321096256),(9,15101075542),(10,1581108),(11,17113456680),(12,100609676443681),(14,3837174995301750185989),(16,1459212463857246217),(19,1139543211976081473),(20,8560118003803140194344),(21,101166143930514),(22,936857034120347781),(23,17114644520),(24,8117414159882394960005),(25,571987392802971689),(26,9002857885867223064628),(27,33854018585813373099032620),(28,14631420108),(30,9195020328),(31,5963285945831437142467741565132836),(34,101167351873668),(35,8892362056913650090024),(36,1076487869727113412),(37,1139543212245655638),(40,17114259496),(45,68009715008010672824975492),(46,9335065898634903167060),(48,2576175540341027697636788979302455),(49,9335151509363181977757),(50,563017030543646797),(51,170159960915535336206920132221527258431532),(52,9195003944),(54,8892375579807630630952),(56,1122344),(57,172884213976857684286674505240431135539230),(59,8117414155483543019572),(60,5172564143275981133106339327909940),(62,704576),(63,12953526312),(65,44863027004546143139845368848773611526),(66,37782658519624205864443945),(67,1098981675520647220),(68,309519165997400627436425879556),(72,7084252354573062815829),(73,314474553079813667132507963450),(74,140752589668559),(78,391843405895991315),(80,140204712976609),(82,1728667),(86,68726725247027),(87,631422266339584894192486891560),(92,5829743153170210259009),(93,1139511871331786804),(94,1153054010859069480),(95,10537312308),(96,846777893941313576),(97,86321663090740),(101,711638568502222913),(104,5192853998652575074272923622055969),(107,1148541613930717367),(110,864776898751414333),(115,418865005472260125),(116,73753219599961215282290740),(117,1139543212849668321),(118,12281626654),(119,1139543211977056444),(120,15101280465),(129,2398346976348961234961),(131,97),(132,314474553079809162984198832194),(133,68726725247036),(136,8560226106686737367172),(138,68727664902236),(140,314468808947924322346483359762),(141,262474118076930293647676858374),(142,218259904036963),(145,77380661420844620061180066),(147,9445881522747591598132),(151,594280135930451541150489280565),(152,1315896430828067910614991632715846988947857437),(153,10773132750418941878276),(154,72846340749790158718566440),(155,10773348927599370608644),(157,4685801177438910023809953220173864),(158,90718635196456),(159,125905154768936),(160,125905155432488),(161,12952797270),(162,8560320682279919001733),(163,16175145000),(164,774709854475821097),(165,1026915284114505769),(166,574473698252265853157117050920),(171,1302582),(172,10536517672),(173,262464748901864310168371920935),(174,8560118009300698333224),(175,10847144912193109417990),(176,100617059360808),(178,292187098568775819360322641961),(180,127005875298344),(182,21104029996757999467943174895263260718),(183,1044962122311065735),(184,819750800901324841),(185,876631),(186,72846303856306410151280680),(187,864792845494951977),(188,292188910518474554870438731817),(189,15099961385),(190,35665377961693286171451401),(196,101167351365684),(198,3691421734),(199,8560118009300832780328),(200,4612194960923569856553),(201,8560118009300832550952),(202,1098979475155214388),(203,307041168527758110209454997532),(205,1153045213557211166),(207,1135011021691519029),(208,1405117108963969702188357307325834837925150764),(209,102266259734690),(211,572019281996062765),(212,1294366),(213,37783433390964441904250925),(214,31434322064985321539706918),(215,4021660454836207198228),(219,4169428067157797052452),(220,47757255739631926059139127),(223,132506252460225),(225,1148550411634647175),(226,292185285143143903719154114592),(227,292185283408942786960655982628),(228,38388006918186353922859061),(229,170160459538285599600677474093585978982420),(230,72846340790326953545629736),(231,1393950400152392775371474128913746846206492713),(234,62871743390167550533894278),(236,860287595594170409),(239,131957436235919),(242,12349333556),(245,846777894947946533),(247,42540468501084985392467753092034994338),(250,132503030849576),(252,1013429776952729684),(253,8117504253867792105581),(254,12282208296),(255,69823350890549),(257,1153054011127603376),(258,125906363007028),(259,563017030409134125),(260,132504104607784),(261,132503030603816),(262,7084346957107567919145),(263,8855234388183684874281),(267,36876591452319023966363667),(268,1044936280432230440),(269,274853519207739438184538759212),(270,12282388532),(271,563017029335392285),(272,12013690932),(275,9335065897534787518516),(276,270246767524872212),(279,170159960956102633712153737105174216163372),(281,101716839407668),(282,846777896022474804),(283,9002839868169239298100),(284,9002857885867223187508),(286,9002857882567748780084),(287,292764215100563473),(289,34088619008038),(290,38388006990243397869436975),(291,571992890562502706),(292,2150192940043835355005619037085725),(293,132506789388328),(296,12953510000),(297,1044935730005311528),(299,128108608659496),(302,15638241320),(305,5771894841),(306,2080887),(308,12416639028),(311,12416639016),(312,123315119551120690450546719),(313,16980549684),(314,12415565864),(315,132506789404712),(316,21104030021522241120941442157502808129),(318,531458295094247479),(321,4685981958661636341798),(323,15638257704),(325,69827377741886),(341,15089999660526313381934),(343,562985691240636436),(345,4611938249146934599721),(346,139103322218702),(347,139100906020916),(348,16443547700),(352,37783470270965980770877486),(353,1144052851065667644),(354,12282118276),(355,125899853168680),(356,139100905775156),(358,15101075541),(367,101167351791748),(370,52782329962549),(373,4612068860133600829469),(374,1143961588714627125),(376,140204712927451),(378,860279341807231029),(380,1044962121035686024),(386,1148557008301383839),(389,4686036006804832821277),(399,2064508),(400,1139543212379906212),(403,1153027620231053352),(405,1040457421293019176),(406,62129655554115),(407,1468229558850871302),(410,77078356151939224693080148),(411,125906363392052),(413,1013366545168392233),(414,1459212463857246212),(416,132506252320901),(418,125359158239381),(419,9335178530961013309619),(422,21104030011616605038728964089338888248),(427,1085491213576618049),(429,1148541613729390775),(433,633901773896676373164203671724),(434,77078097884008095141167294),(435,1835104),(436,77379960331896257610489909),(438,138554573168781),(440,20439172605000955516624356598647980070),(444,172883050861813886856789872507386627129375),(446,981897982156251301),(447,9799016488),(449,9445872508951535780027),(453,1044962121102794887),(456,1468229559052197894),(457,508963938873499696),(463,1139543212245655728),(464,1499268),(468,14352044306644888641580),(469,72846562295392469364818062),(472,43525941701098019421093917),(474,797206957395509303),(476,1179664),(477,1835094),(478,1099010815733571789),(480,9002857885867558862900),(484,139103321989206),(487,9408979022453854183644),(488,1144046262788145329),(497,7099155359951196504190871119822878),(499,172881056532977998254357296043803621556250),(502,132506520756388),(509,4686036006805034360880),(513,633902378470275652120437309614),(520,122407650373614628820762655),(527,1148550411634614448),(549,8744499848655498158178),(551,4280113054993441464356),(556,1062977070777794724),(559,1751958533056086060),(566,572017630178115639),(578,4612194985665198825513),(596,76473782561670216627486877),(605,1148541614736023735),(607,4685765759487887794205),(609,69826370871351),(617,72544293960510362747117716),(618,1135039063399170220),(622,2398328961401165701149),(626,1044961022799028276),(633,9445881510652964102334),(649,9798992004),(661,1022420481855488052),(663,75868655510490963856244798),(664,4686026973214279131174),(669,77078097897519443577815218),(675,68726725238869),(680,1139514621251829812),(681,633902378470018916152197267508),(699,81922609561652),(701,572022030170808351),(707,864776898751397949),(713,12282003542),(721,1071984270166614182),(723,562980193548083220),(726,69826371108926),(727,4685864843627693793311),(731,1153061708313116862),(740,134698496589876),(744,4686036006804967137335),(746,1787965337157812228),(748,4685981958661636407358),(752,3318031),(754,3252501),(755,3318043),(761,3252519),(762,14352044320389790793794),(763,14610298723676822274079),(764,1783483730447679532),(765,12282003540),(766,1819512527466643500),(767,1842030525603495980),(768,522476387627212836),(771,3252549),(774,3318087),(778,68725584339004),(779,3318111),(784,936835043887792261),(785,31435797858561011640344617),(786,132506655137927),(787,157908631861047200754963323571792169304070),(788,132506520920197),(789,1153060607929049247),(792,38388006751547669480865821),(793,292763116058705949),(795,76169410694408231476174889),(807,172884213875458018691234231915361341915180),(808,572024228724351007),(809,1148522920622260386),(811,8859074590),(814,77380144857964065217847501),(815,9683563503006389360226722564636575695824484450308),(825,123709823770783),(826,262470492037476332793191841836),(829,572004985123282975),(836,32989040254996),(838,4685765761687112384543),(839,1135032458007085123),(840,4169459613797343305769),(846,6530719394983743578141),(858,132506654990502),(859,9445818460807936663688),(860,69827377856572),(861,1572928),(862,3209985700644520271879),(864,2398346976349900759069),(865,224),(868,1148541614803255489),(869,38387564205356125113475113),(870,4612194960922965811241),(871,8859058206),(877,30240126828564),(879,9445881522748867313852),(880,572024229194113079),(881,69827377872958),(884,563009333223759925),(885,140753663434972),(886,69827377856604),(888,571992890360979485),(891,81919253839900),(894,81922609545268),(897,9408924972110761697442),(898,1153061707440586911),(901,2150098843603716459575852614696964),(903,14352044306644888551455),(905,4685765759488022167590),(906,101165606961285),(907,4280018456858795089940),(909,4685765759487552258079),(910,9408979023553500029150),(914,4612194982366663901220),(915,2398355983548685738013),(917,17046683735),(919,9445818464106941382829),(920,391847256200241205),(921,1139534415615606870),(922,3210026233591257939999),(924,563017031415865413),(925,101164801630260),(926,1148541615004549206),(929,38387453520367191903887401),(930,2080894),(931,4169256928722756567057),(933,9445881522749001547966),(935,1085494519158644788),(936,8301958167859664371848),(939,936828446616682629),(941,563017031214342189),(942,572025877991792671),(944,4686035980413466746921),(947,16107044949),(949,9445881510652964200638),(952,9371810780634237337648),(958,1080943081043664937),(959,572025877991710751),(960,531476438915268659),(964,140754468741325),(965,1153045213625295005),(966,12349317253),(969,4612194982366663966756),(970,1139511871801630772),(971,77380587593326032367927348),(973,1085494518890414216),(974,69827377725500),(975,132506252435649),(980,1080990362929848404),(981,1490998),(983,163),(985,9408852893623184015517),(987,140752589652063),(989,563013732343971891),(992,9445881522749001416894),(993,4169256927623245013024),(994,62129588150313),(995,391847256200241171),(997,1076422440328495152),(1000,15301640279),(1001,1867876),(1002,123709957054545),(1003,851250156950921317),(1004,8412287323491292315708),(1005,563013731270221853),(1006,572024230804594735),(1008,563007134804615245),(1012,4686035980413735206944),(1016,1153045214564933789),(1017,4685765759487485222944),(1021,1302660),(1022,4686022498755535159343),(1024,16107044951),(1025,2398355983548215959569),(1026,1067480670338154694),(1027,2398328961401165709343),(1029,1103486374659940518),(1030,563017030878896181),(1032,140752589545631),(1033,3210026233591258038303),(1035,122604070322238),(1037,1884262),(1040,8154397742013869072520),(1041,262463237633904823839481896966),(1042,279808000370424893023302664236),(1043,572025878461734974),(1047,140753663434974),(1049,990895282651799685),(1050,123709958094993),(1051,67),(1052,712771),(1053,1148545463832297679),(1055,4685765759487552249873),(1056,10603913246),(1060,9445881514501254660255),(1062,572025878461554743),(1063,9335137996365948010660),(1068,66797763674623240762204201),(1070,391843957598109715),(1071,1139534415615606868),(1072,314464879902148613501845110813),(1076,14905446628856175190060),(1078,1085495068646211720),(1080,797172872333721656),(1083,1491063),(1084,140203907621023),(1087,1966192),(1088,8523251547150365376678),(1089,515045321852306619917969440901),(1091,631425893596686128687860695199),(1094,4611978786491785797661),(1095,9335137996365679403184),(1096,1153054010859307153),(1098,2576128491667288936085707345477676),(1099,572017631654699070),(1100,35667370430758766609096745),(1102,2150173130585465956269840052797468),(1104,38387896309805347112812623),(1105,571992890830938160),(1107,572025879400980509),(1109,1148550411634647206),(1110,463901001410486280),(1112,309519165997544756919495245870),(1115,1884279),(1117,4685765759487552249885),(1119,571992890562502694),(1120,572013781887410217),(1121,140752589643984),(1122,1277980),(1126,97927603624306322390425604),(1127,572022031244599355),(1130,4169256928723025199145),(1132,4612194960923569881133),(1134,807168341448865030436876058665),(1136,69827377872990),(1139,139104395993245),(1141,9445881521099398504638),(1143,4685981958110806810655),(1145,4169450606598088564777),(1147,563009332753956893),(1149,9445602261634255200415),(1151,38387896309805347112812591),(1158,8781690632659352674449),(1159,562996686424023069),(1162,508966138500735024),(1163,1148557008704381135),(1172,1044958822367002760),(1173,1139534415614607388),(1177,507587455961990950708201242668),(1179,4686004451917607395378),(1181,4353895502947090341929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743904,get4 s2743904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x231414686c10cb1 0xad40938335110e 0x1ebc2de8273122e 0x9643618009005e) (w 0x9600b80510cfa 0xb64012888d0d41 0x5640f288c50cb2 0x19f4004825904ea)) (q (w 0x1a02012c01700a2 0x2400b8025002a 0x5e08686328013 0x140c46a84ad06d1) (w 0x1c743e084d9059e 0xee2012c5bd03d2 0x202c08180d30ea2 0x140c25683cf06d2))) (q (q (w 0x7740eb84d903be 0x16f40f484030e96 0xad439e83050352 0x12042b58025084a) (w 0x1abc00482611036 0x13441b4403b8d06 0xec167865311aa 0x1ebc2de80250e7a)) (q (w 0x120434186af04c2 0x962b580091036 0x34374838f1161 0x40c1dc883507e2) (w 0xa7413082dd05a6 0xee35780ed0322 0xee4281807b03f5 0xcfc1698103104a)))) (q (q (q (w 0x3432d80f106de 0x109421484210e7a 0x1a9c46286150076 0x243c14e86cd0322) (w 0x1eac012831f0c6e 0xb3434181e9106e 0x206c24083db0d5e 0x24ec00482610d86)) (q (w 0x2413088b71036 0x1cf403d81d4804b 0xee41e2883500de 0xc6c462810f001a) (w 0x123441d816f05d6 0xa740f4826101f6 0x1a9c2228683063e 0x1b0c16680a10c6e))) (q (q (w 0x3b4012800907b6 0x1c2c0c6403b87b6 0x2c4366817905a2 0x1eac43b86890156) (w 0x28418f829d0076 0x1aac34580250a82 0xf6c36182cd0d06 0x8f2012c7670012)) (q (w 0x49a018c0c30062 0x7ac0c0403b8b7a 0x934067814f0aee 0xe82027c21d04d2) (w 0xd8a028c2690f1a 0x9cc2a986df01d2 0x23da029c5bd0afa 0x14c18f80dd095e))))) (q (q (q (q (w 0x1c35380510c9a 0x943d7867f04d2 0x1461ed86c3059a 0x111424684e50cad) (w 0x73c094872480bf 0xb4416c805f0d4e 0x1aac34588d50c2a 0xb34341817b0912)) (q (w 0xec18f800907b6 0xcfc29d837c80eb 0x29422b84550466 0x3407c80f506da) (w 0x1c222848d1076 0x15a405f803b0572 0x61404783ae800f 0x10ea01dc1510c36))) (q (q (w 0xbc43c480f10e7a 0x224056407b8b7a 0x22b4033801f02fa 0x12242ad81e9036e) (w 0x73a033c2910542 0x17c35384af0a8e 0xb5c16c80670d52 0xc6c18c82a10522)) (q (w 0x1ec18f86ab0d16 0x1a0c0f4817b0912 0x20600483db059a 0x7c0be80890f75) (w 0xb5c40d81b7115a 0xc7c46a807505a2 0x5ec2a0855b00f6 0xf6c166868303d2)))) (q (q (q (w 0x137c03340758012 0x19e244855b02ca 0x1f842fa803b045d 0x12bc2a388f3122a) (w 0x19c35480070d4e 0xa3418882a10522 0x10bc355868b00ea 0x5ec244807b063e)) (q (w 0x204166868303d2 0x1b0c028800907b6 0x5541b84007804a 0xec02f86a88077) (w 0x12bc25b87db0d4e 0x87c0868615096a 0x193406e809107f2 0x1ec18f8081000e))) (q (q (w 0xb34341868b004a 0x1b0c244805107b6 0x1a42003c5410012 0x1c3b34025872e) (w 0x84c0e38822800f 0x1e201dc55b04b6 0x10f2028c42b01be 0x114c088405f9256)) (q (w 0xf0401a859b08a2 0x9a402980c90aa6 0x3c42be85bd043a 0x201c33e405385e2) (w 0x5c08685c900a6 0x3c4382865900be 0x16f400881e905e2 0x1c34f87af0d42)))))) (q (q (q (q (q (w 0x14e00486c302f6 0x4dc00dc01b0d9d 0x121448a821a80bf 0x7a40aa805f095e) (w 0x1a6c1d485eb05a2 0x1c2a02fc0150d02 0x32033c0b5013a 0x1b3c31080770116)) (q (w 0x1443e181f9051a 0x1ebc32586f7022e 0x1a040bd842f0d3e 0x1463208659002a) (w 0x140a03ac39307c5 0xd2423282170582 0xf340af83d908c6 0x10c3c040778006))) (q (q (w 0x10e05985d5045a 0x76000801d0c4d 0x10e2f980770085 0x104059871707b1) (w 0x10c0c280590006 0x1f0c08180ff003a 0x14f4244829d002e 0x177c2fb82dd0ab2)) (q (w 0x622001c70f0bc6 0x1a1c34d800304d2 0x752001c67d02f6 0x1b24035820f0712) (w 0x3c428981b3033e 0x9b41948325019e 0x3243d9835b01ae 0x1a042e280150976)))) (q (q (q (w 0x243d780fb0006 0x14c2c486c30d3e 0xb3c003867d0d26 0xa8400c87c28007) (w 0x15c43ad40178d9a 0x1a042e280150246 0x12dc28184d9002e 0x1060bd87af034a)) (q (w 0xc021c0cd0cb1 0x1b0c029867d0082 0x24003869f0912 0x64400c83188007) (w 0x1d5c066808c8083 0x6cc0cf8389041e 0x3c19483250d92 0x35c13680f1008a))) (q (q (w 0xbdc06487b306b6 0x1a042e280150976 0x102007c5890f5e 0x19f400781e90006) (w 0x1a7c361817b00a6 0x1b3a001c0070012 0x5dc05380d500d6 0x3e1868241055e)) (q (w 0xd841f288dd07b1 0x19c38580db0136 0x14402f818700ae 0x5ec34f86870546) (w 0x17a42f182d905a2 0x21a430685e70752 0xcba020c1550d36 0xff2012c391004a))))) (q (q (q (q (w 0xfc425a88350762 0x14741e585910b1e 0x10403a802507b2 0x1a7c2d2815502a6) (w 0x1964214817b085e 0x18341d4861f05b2 0x10634d88690c2e 0x245428387e1075d)) (q (w 0x14044813700aa 0x21740c08185003e 0x21a42f5861b0082 0x1a7c343869b0752) (w 0xb5c168817b085e 0x141c3ea810a800b 0x3c00284b70542 0x122416c86590852))) (q (q (w 0x156436180530a7a 0x1c34980090d3e 0x2a432f40058006 0x169c124803b003a) (w 0x1b24006864b0552 0x1a643b584f301e2 0x1a6c17482e31276 0xb3c29e84890d0e)) (q (w 0x84c15986bd0b8a 0x1a7c34985590006 0x2402986c302f6 0x1c0028681002a) (w 0x21241d687ca801b 0x171400686590e0a 0x122416780050d02 0x1c004869f0d86)))) (q (q (q (w 0x105c0d08410800b 0x17f4307802507b2 0x5440aa81530556 0x204c39a851f0a46) (w 0x6c385400d8522 0x90c14886870d36 0x1a6c46c8315001a 0x1f1c29e84890d0e)) (q (w 0x52006c69f0ab2 0x1400686810e62 0x1b0c0bd80530b4a 0xc00386930012) (w 0xe9c1c480388007 0x264364843b1186 0x1bc1e285c5012e 0x7840f4877d0d02))) (q (q (w 0x1c34f86c30006 0xf6c1ab80038012 0x13a402440058d86 0x17041b285b7067e) (w 0x1e00184970786 0x80c006c1b10291 0x814003873d07da 0xb3c00486a70c52)) (q (w 0xc36185c107b6 0x216437540078ad6 0x3e0bd831b0032 0x23ac20f849103dd) (w 0x761e185c109d2 0x3c146829d009d 0x1433f856b000e 0x5ec00185c1059e))))))) (q (q (q (q (q (q (w 0x1f436183db0012 0x226440d400587b6 0x196c42484d909d2 0xc2e082cf05b2) (w 0x1f4004817b0ab6 0x1636183db000a 0x1ebc240801d1035 0x1b0c00280030012)) (q (w 0x70c0ec4005859e 0x84c15940079156 0x7e0138002801f 0x20bc37584070e79) (w 0xc5400f831f01ba 0x17041ed8005061a 0x24361817b0006 0x8a2002c3db00fa))) (q (q (w 0x4b4042862307ae 0x208439e401f853a 0x78403786eb1122 0xee41e385c107b6) (w 0x1b0c002800903ce 0x161ed807d0006 0x17ea012c2d90675 0x109421080390682)) (q (w 0xc36185c1105e 0x9432c4041800a 0xc361800910f2 0x9600280410cfa) (w 0x2014106806f0d6d 0x74c284872f000e 0xf0c20f8491003a 0x104012869909d2)))) (q (q (q (w 0x243d786c30b82 0x1e18680050006 0x5200ec2610029 0x242ab801d1276) (w 0x2600280070d02 0x1a64004800b0cf9 0x1c340800309f6 0x1b0c38186c3000a)) (q (w 0xc00280070d02 0x5040ae40038f5e 0xd1a002c06904ba 0x138c32740078a6e) (w 0x11640a284d48013 0x68a002c25d000a 0x1ebc2a8401d8f5e 0x1063d78796804b))) (q (q (w 0x4ea022c7af008d 0x1ebc05740478f5e 0x13e467815a8093 0x11140b4825708dd) (w 0x14e064837e80a3 0xd0c0a089290009 0x173405e400584ba 0x1462b6805080ab)) (q (w 0x192c32c805d0c81 0x1661e4868280af 0x15ec17380fd04fd 0x15cc2aa8295042a) (w 0x19e00886a080bf 0x8b202cc0590d61 0x91a035c5430f76 0x6bc03540758426))))) (q (q (q (q (w 0x84c49b406b854e 0x136432e407784aa 0x16602c86a480f3 0x19f203dc0670d29) (w 0x1d12040c6970656 0xf6c03340858006 0x1a8a044c36700b2 0x4c341408d8006)) (q (w 0x150c03581ca8027 0x984243801e80d7 0x1abc3148592803f 0xc1e88192811f) (w 0x14419583a300e2 0x162048c26f02d2 0x9e36186b1004e 0x3d204bc8370391))) (q (q (w 0x1d1204cc0b701c2 0x19fc001801303fe 0x12fc32d409b8d86 0x124066864d0d66) (w 0x12602a868303fa 0x72404ec0030d65 0x15434180490cfe 0x9c35786a9106e)) (q (w 0x1b0c024c2e50d5e 0x223c14683b48143 0x203400940a381de 0x3b2052c573095e) (w 0x1a438a40a7897e 0x29c326826f0b26 0x1a9c0528059014f 0x19fa055c6c305ca)))) (q (q (q (w 0x29402c80ab03fe 0x28404e86a70d86 0x24612b809080b3 0x24433f82e500e9) (w 0x16402484fb0d52 0x1263618013013a 0x784105883f0771 0x334034865902ea)) (q (w 0x1a7c3d5826f0bf6 0x16602483db04be 0x9dc0b480530399 0x16434f87ab0d76) (w 0x1e6a029c04907b6 0xc7c2e380710d6e 0x16613b86c3012e 0x23ec19382f5031d))) (q (q (w 0x1fc10485cd0cb2 0x16403d86bb0efe 0x14c12a869f04ee 0x14e02486c307b6) (w 0x64c32c869d1189 0x9bc0b480cd03fa 0x166143807104be 0xf6c02c81ff0f55)) (q (w 0x1c402340598092 0x1c543fd404780fe 0x1964462807f00e2 0x11c3d5877f0616) (w 0x1a5c02c807b0d76 0x23402483db00a6 0x17ea023c04907b6 0xf4410c40538c52)))))) (q (q (q (q (q (w 0x5a402883a300a6 0x111c3d5808104de 0x1a8a028c00304ae 0x11c028800303fe) (w 0x16602486c307b6 0x1c402a80050ff5 0x1dfc32c807580fe 0x164008807b0d76)) (q (w 0x11c00186a300a2 0x206c02486c307b6 0x11e23081070023 0x105420780e71139) (w 0xa2c18b849f06f6 0xa7441b86b90f3a 0xbc395404985b6 0x7fc35d4051808e))) (q (q (w 0x4ba02cc0510f56 0x1543bf865900ea 0x4436187ab07b6 0x164028858907ba) (w 0xf6c1ee807a8023 0x164186801100eb 0x16606680b88023 0x33446284bf0351)) (q (w 0x4435d825f03fa 0x143ec407f80a2 0x15446282df0552 0xf6c0fe800b00e2) (w 0x4413785890d86 0xc3403a807f00a2 0xbc176400580fe 0x17fa005c005008e)))) (q (q (q (w 0x1a34138805f0356 0x15cc41b854305c2 0x1eaa008c29d04be 0x1acc12f800b014e) (w 0x1f40028047005e 0x441454005800a 0xa742c8837b05c2 0x2e2b9880d0a86)) (q (w 0x4632588e70d3d 0x2a408c402f8d2a 0x1af441b85a70076 0xee002821304c2) (w 0x42013c0270d5d 0x5e414d802707b6 0x21dc18f808905b6 0x10bc3d580050a86))) (q (q (w 0x4600186c30e8a 0x103401c807911c1 0x1e7c0df8811092e 0x11e2e680030e8a) (w 0x19ec32c869f0d2e 0x26c1ed80490d76 0x1d1400282610f56 0x1b0c21780110006)) (q (w 0x20443c5803880a3 0x23142e6879f0786 0x196435d80510262 0x19ec024869b0d3e) (w 0x1d14008809b07b6 0x21dc41b86c3085e 0x1eac001800504c2 0x10bc0ff807a8023))))) (q (q (q (q (w 0x472024c0030e8a 0x197c028c2171276 0x98441b85430256 0x1562fc8213000a) (w 0x26c33d83db0035 0x6e00187450f56 0x1b6c00d80510165 0x17e42f2857300aa)) (q (w 0x1a6c024800f00ee 0x1d14019809b07b6 0x21dc3d580030d86 0x14600282610a86) (w 0x4b43c9801b1199 0x1dc2fc860700a2 0x15cc007869b0066 0x1eac00883db0092))) (q (q (w 0x14130854310ee 0x26c00186c30e8a 0xc01d8744801f 0x26c1ed80490d36) (w 0x3e00787ab0d86 0xee414688330b25 0x3c170883f11aa 0x4c0f48261010a)) (q (w 0x10242178027000a 0x4635883bb118a 0x6a400dc0cd001d 0x6a2008c0110067) (w 0x4401dc6f1019a 0x3c04283bb0026 0x7c1ea806a8023 0xa743ce83f7048a)))) (q (q (q (w 0x1413082650d26 0x10bc0a186830022 0x7e00186c30e8a 0x7c0f483fb1161) (w 0x914005807305aa 0xb0c3ce83f307ee 0xc349874504ca 0x10bc0a18683053a)) (q (w 0x1413088370d86 0x2e00885890d56 0x1a8c007803b005d 0x10bc00583db0006) (w 0x2c1ed86a10d86 0x6c41f86588023 0xf6c00186a304c2 0x1400881e90016))) (q (q (w 0x123417c88828037 0x23bc40d80cf0bf6 0x15c1e2806f00ba 0x3c462801b0772) (w 0x1a8400880030d46 0xec361800b07b6 0xf6c00186a3001e 0xb841bc401b8016)) (q (w 0x150c2ac88370832 0x4b400880030d46 0x2c1ed801b0d2e 0x3c02c8033000a) (w 0x2c1ed80030d46 0x4403386c28023 0x1aea00dc00b07b6 0x7e007801104a2)))))))) (q (q (q (q (q (q (q (w 0xbe136878d0bf5 0x10642bd809311c1 0xfd4453801f106e 0x1a8c2b982a90b22) (w 0x2c2ac83db0006 0x2314021801b0a86 0x4400786bb005e 0xe7a005c00b07b6)) (q (w 0x20043148321001a 0x206c08386c3004e 0x2c2408489063e 0x11c32c400d800a) (w 0x21fc35d83db0efe 0x1eac3a287610026 0x2c244800d0d86 0x121c3e98003000a))) (q (q (w 0x23a006c0050016 0x14361800d0912 0x14c34f400f8016 0x1224361800f07b6) (w 0x1f4c00680050016 0x16002800b090e 0xe0a005c4db08d9 0xb1a006c005056e)) (q (w 0x22c4479400f800a 0x6e00282748023 0x7e28980690299 0x92014c04d0051) (w 0x7c295803d026a 0x6541258321109e 0xbe002813f0572 0x143ca80bf0055)))) (q (q (q (w 0x23446080448057 0xce00280150d02 0xf42c3887102b9 0xbc0ca801f063e) (w 0xae409f824b04ea 0x23416d825908c2 0x1401980150d02 0x54340808d1182)) (q (w 0x1b43204033800a 0x192c2c383170226 0x9d40178045063e 0x1400a8681027e) (w 0x7427680ea805f 0x1d3c18f85c7001a 0xa3404c400d800a 0x5fc35a88a30072))) (q (q (w 0x205c21a401d829e 0x5434082db0786 0x1434a808d0ae6 0x143a01dc1070d3e) (w 0x76c0e883ab0862 0x18941a786b502e2 0x100401c84eb076e 0x41c34a803b080e)) (q (w 0xee34f86990916 0x3401d85870699 0xb6c34c848b005e 0x1a0404682590066) (w 0x1a6c34f8695002a 0x360028107106e 0x8e2017c005046d 0x1411e4033800a))))) (q (q (q (q (w 0x10e00282348077 0x4ca022c0050441 0x141394047800a 0x13600282b88093) (w 0xb22028c0050439 0x1437b4053800a 0x15e00283c080ab 0x1722012c0050049)) (q (w 0x140cb4059800a 0xd6002803480bb 0x5202fc005066d 0x1405d4015800a) (w 0x1ae00284e480d3 0x89a020c0050081 0x142bb406d800a 0x1d600286fc80e7))) (q (q (w 0x2fa03bc00504d1 0x1439d4079800a 0x1fe002813e80f7 0x4f2040c005010d) (w 0x1400c4087800a 0x23e00281948033 0x562048c0050181 0x140f24093800a)) (q (w 0x160028030812f 0xc612c82db10c1 0x23c00f803d0051 0x7e03f801b009a) (w 0x7a014c3db001d 0x1aea00fc24b08c2 0x5540018745117e 0x7c361801502f6)))) (q (q (q (w 0xf6014800c803f 0x1a1400188c10d7d 0x7e00f803d002a 0xf618f83db0095) (w 0x1b8c14882a1006d 0xea01bc34d0516 0x5441468181024a 0xb6c01b834d03c6)) (q (w 0x2314200801c8097 0x5fc35a86310072 0x1aec0018745029e 0x1894289817b002a) (w 0x1d140bd88be803b 0x7400a86bb0006 0x1cc28980450096 0x13431283bd0c52))) (q (q (w 0xc3a2803d106e 0x5ec35580150d76 0x341ed86a9001e 0x343b3801f0d86) (w 0x158413e40038f56 0x1a643d48742801b 0x54429887fc803b 0x1a0200fc2db0ac2)) (q (w 0x784393403d802a 0x231404b815d0cb2 0x6c049807105b6 0xa412e807f007a) (w 0x1ac2d786ce8053 0x19c00e8445091a 0xa400186c309f6 0x1fc401c401d8d26)))))) (q (q (q (q (q (w 0x161c206809506de 0x235442685cf02da 0xf400f830d05b6 0x1a6c349801d0b12) (w 0x169400184fb106e 0xea00ec0290d86 0x12a42d1835f08a6 0x13641e2806f00f2)) (q (w 0x22ec23683b9118a 0x1234297804d047e 0x6b2022c56105b6 0x34022805d029e) (w 0x4c35586571176 0x123418f806b051a 0xb6c46a801f088a 0x122436586a903d2))) (q (q (w 0xf6c00180130052 0xdf2006c6c3003a 0x9c41f0833f0336 0x12d4458845508ae) (w 0x173c0048115095a 0xfec46c82910556 0x16242b986e30516 0x1aa4222848d001a)) (q (w 0x7a4365801f11aa 0xb34355801305b6 0x134244801d07b6 0x169400184fb106e) (w 0x2432001c0290d86 0xf6c01e400d884e 0x5ec00782590027 0xe04286c30006)))) (q (q (q (w 0x136c2ec804f0505 0xe00187aa801f 0x76001805f0bf5 0xe001805f0b25) (w 0xe00183db0039 0x17ea00ec087005d 0x51c10c4029810e 0xc3e9402f8036)) (q (w 0x9e2178026807b 0x1b0a022c0a30071 0x24c4624027804e 0x196a025c2db111a) (w 0x6c025804d812e 0xdc03286748097 0xa2c3ee83990826 0x1fa4170871b0dc6))) (q (q (w 0xf42b98555040e 0x1aac00d8037809a 0x20dc02587ab0032 0x2304030404b804e) (w 0xf40258027009f 0x1dc01b404b8aaa 0x1aac02587ab0032 0x9e03e8027106e)) (q (w 0x9e013826300f9 0x9c01bc3db0371 0x166c22580568097 0x15c428d828d0b8e) (w 0x1944346831f00b2 0x1eac00c86590eba 0x14fc36183db0096 0x25c025c027007a))))) (q (q (q (q (w 0x5435d40578036 0x94a02bc05700bb 0x206c3d581690052 0x25c23b83db006e) (w 0x15c23d80150d76 0x56013803d0036 0x112014c42f0111 0x196424888110c56)) (q (w 0xf6c46085af1036 0xde361831f0b8e 0x1eac03b80cd0095 0x9c01e8487006e) (w 0x9c2af804e806f 0xf6c32c8157007a 0x9c00a80370eba 0xde01486c2802b))) (q (q (w 0x52a00ac01500b9 0x9643d540458376 0xba027c0150097 0xca017c1f502c2) (w 0x171c0208025068a 0xc1ed8059063e 0x3340658026804b 0x21b40178025009e)) (q (w 0x93c013814700e2 0x13c02886c302f6 0x9a00ac05d002a 0xea00ac0151002) (w 0x134c0038005008a 0x13ec00d807900da 0x10240298049002a 0x96001831f0d86)))) (q (q (q (w 0xc7c01280690055 0x137433f40258c9a 0x5400d802783d2 0x2c00a402b804a) (w 0x2041c585128017 0x190c146807b078a 0x1aa43a3868d050e 0xbe36182e1002a)) (q (w 0x434017800b0cfd 0x54012802b004e 0x2e32d831f0092 0x134c00380050ff5) (w 0x1934029840900f2 0x12400a84fb0d86 0x16005831f0006 0xe42bc84e11265))) (q (q (w 0x103421186e10b5a 0x5436184350ce6 0xb402d400785b6 0x1ccc1a7808b06b2) (w 0x190c03783c5000e 0x1dc4401829f051e 0x230435586a9003e 0x169404b801b03d2)) (q (w 0xc7c41b8015061a 0xb6c00280e30016 0x1eda002c67f0d86 0x12bc376828b07e2) (w 0x16242e782db0d4e 0xc3400a84fb000a 0x19fc00186c30b4a 0x69c0e2800e800b))))))) (q (q (q (q (q (w 0x33432d82e1005e 0x1dc12086ab0032 0x542aa8483000a 0x132005c0030d4e) (w 0x5400581e90e36 0x1403b80490032 0xa441508008800b 0x1a4c16186ed0212)) (q (w 0x169435384af0906 0xc7c3558837002a 0x161318003000a 0x2622f85eb008d) (w 0x130a002c00500f9 0x1b0c014801509b6 0x33447788408017 0x1400587ab002a))) (q (q (w 0x3d2005c6c30052 0x102403c8435020a 0x3442f400f8d86 0xa7c14783b9000e) (w 0x136400788c51006 0x20e44798503075a 0x7a4005881b02e6 0x6c46a828d003e)) (q (w 0xc7c42083db012e 0x5424186c30b5e 0xb6c12c8005007a 0x3c03180f0800f) (w 0x138444b400d8d86 0x25a007c005002a 0x16bc00288410036 0xf9a00dc00504b2)))) (q (q (q (w 0x2314018828f01ca 0x12b425984b1001a 0xc7c003828d1082 0x7a400f88d50632) (w 0xb6c2d7800f0036 0x1640b9883904b2 0x54002803d07b6 0x1e361842f0112)) (q (w 0xcc01a809f0589 0x641678317051a 0x9bc0b480291102 0x14436183db00b2) (w 0x2c40d80070f56 0x334420400b800a 0x1eac00c81e90e36 0x2c0028015000e))) (q (q (w 0x1d400e85128017 0x93c0bd80cf0192 0x1eac02880370016 0x1b0c1ed8059000e) (w 0x1f440024007800a 0x46c389400b8006 0x112400485210002 0x138c44a8739089e)) (q (w 0xa2c14882a10942 0x120c37686b90dc6 0x14f42b98005095e 0xb6c00380150ba2) (w 0x34400840098016 0x103c46a83190522 0xa2c1fd84e3081a 0x2424481e90dc6))))) (q (q (q (q (w 0x173c00286c305b6 0x162400a84fb061a 0x20dc3d585a5000e 0x3602a80428013) (w 0x8400080230105 0xc3c28383af067a 0x182430e85e1104e 0x113c15585fd02da)) (q (w 0xf6c21787930c02 0xa84148853d0d86 0x12bc2b988ff0eba 0x120c002855f000e) (w 0x4940064001802a 0x228414682a30002 0x120c376832d0d72 0x54137800b095e))) (q (q (w 0x15cc00283db0abe 0x60048019000e 0xfc09280770019 0x1f1413c85f90be6) (w 0xa8c14887f30d1e 0x7a400b831b051a 0x90400c80010912 0x141ed80150012)) (q (w 0xc003853d0b12 0x400980048003 0x242001c04b0003 0xc00585fb0fae) (w 0x1c00283db002a 0x1b0c000817b049e 0xe046800180ba 0xc00083db0139)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h60 h64 h75 h76 h80 h100 h106 h107 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743904 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1221,Z2359,Z3545⟩,⟨Z309,(R u85 Z1475 85),(R u60 Z2656 60),(R Z4068 u106 106)⟩,⟨(R (R Z747 u11 11) u143 143),Z1595,(R (R Z2880 u64 64) u184 184),(R (R Z747 u11 11) u143 143)⟩,⟨(R Z1011 u148 148),(R u101 Z1934 101),(R u121 Z3138 121),(R Z1011 u148 148)⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2411,Z3752⟩,⟨(R u75 (R u65 Z443 65) 75),Z1515,(R u37 (R u21 Z2716 21) 37),(R Z4122 u106 106)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1647,(R u57 Z2927 57),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1069 85),(R u101 Z1995 101),Z3209,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1341,(R u57 Z2490 57),(R Z3907 u106 106)⟩,⟨(R u76 Z499 76),Z1541,Z2790,(R u76 Z499 76)⟩,⟨Z925,(R u100 Z1751 100),(R u60 (R u57 Z2949 57) 60),Z925⟩,⟨(R u85 Z1112 85),Z2052,Z3298,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u60 Z1409 60),Z2594,(R Z3996 u106 106)⟩,⟨Z651,Z1563,Z2814,Z651⟩,⟨Z967,(R u37 Z1879 37),(R u57 Z3012 57),Z967⟩,⟨Z1182,Z2276,Z3388,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1226,Z2371,Z3641⟩,⟨Z334,(R u85 Z1487 85),(R u60 Z2665 60),(R Z4082 u106 106)⟩,⟨(R Z774 u80 80),Z1600,Z2906,(R Z774 u80 80)⟩,⟨Z1016,(R u101 Z1940 101),Z3158,Z1016⟩⟩,⟨⟨(R u65 Z63 65),(R Z1309 u154 154),Z2418,Z3773⟩,⟨Z465,Z1519,(R u101 (R u85 Z2742 85) 101),(R Z4126 u107 107)⟩,⟨Z896,(R Z1657 u80 80),(R u121 Z2931 121),Z896⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),(R (R Z3233 u64 64) u191 191),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1365 u11 11) u155 155),(R Z2562 u178 178),Z3948⟩,⟨(R u76 (R u75 Z541 75) 76),Z1545,Z2794,(R u76 (R u75 Z541 75) 76)⟩,⟨Z930,Z1782,(R u57 Z2953 57),Z930⟩,⟨(R u21 Z1133 21),(R u57 Z2070 57),Z3305,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u76 Z1423 76),(R Z2616 u179 179),Z4017⟩,⟨Z687,Z1570,Z2837,Z687⟩,⟨Z971,(R u101 Z1895 101),(R u121 Z3036 121),Z971⟩,⟨Z1200,(R u101 Z2304 101),Z3469,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1235,Z2395,Z3661⟩,⟨(R Z374 u136 136),Z1504,(R u100 Z2679 100),Z4099⟩,⟨Z787,Z1609,Z2911,Z787⟩,⟨Z1039,(R u37 Z1959 37),(R (R Z3181 u64 64) u190 190),Z1039⟩⟩,⟨⟨(R u65 Z67 65),(R Z1314 u154 154),Z2464,Z3820⟩,⟨Z479,Z1529,Z2765,(R Z4131 u107 107)⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),(R u121 Z2936 121),Z903⟩,⟨(R u85 Z1103 85),(R u100 Z2042 100),Z3258,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1395,Z2580,Z3954⟩,⟨(R (R u75 Z564 75) u107 107),Z1554,Z2799,(R (R u75 Z564 75) u107 107)⟩,⟨Z941,(R u100 Z1798 100),(R u121 Z2979 121),Z941⟩,⟨(R u85 Z1156 85),(R (R Z2112 u106 106) u107 107),Z3317,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1431,Z2643,Z4027⟩,⟨(R Z718 u80 80),Z1582,Z2841,(R Z718 u80 80)⟩,⟨Z983,(R u37 Z1906 37),Z3105,Z983⟩,⟨Z1213,Z2329,Z3500,Z1213⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1248 57),Z2401,Z3670⟩,⟨(R Z405 u80 80),Z1511,Z2686,(R Z4117 u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1631 u64 64) u160 160),(R u57 Z2922 57),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),Z3205,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1337,(R Z2485 u80 80),Z3866⟩,⟨(R u76 Z488 76),Z1537,Z2770,Z4150⟩,⟨Z920,Z1712,(R u121 Z2943 121),Z920⟩,⟨(R u85 Z1107 85),Z2046,Z3262,(R u85 Z1107 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u60 Z1401 60),Z2590,(R Z3970 u106 106)⟩,⟨Z622,Z1559,Z2806,Z622⟩,⟨Z956,(R (R u100 Z1866 100) u108 108),(R u60 (R u57 Z3002 57) 60),Z956⟩,⟨(R u85 Z1166 85),(R (R Z2196 u11 11) u171 171),Z3325,(R u85 Z1166 85)⟩⟩,⟨⟨Z287,(R Z1442 u124 124),Z2648,(R Z4040 u107 107)⟩,⟨(R Z723 u80 80),Z1587,Z2856,(R Z723 u80 80)⟩,⟨Z990,(R u37 Z1911 37),(R u57 Z3117 57),Z990⟩,⟨Z1217,Z2348,Z3521,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1222,Z2365,Z3602⟩,⟨(R Z326 u5 5),(R u85 Z1478 85),(R u60 Z2658 60),(R Z4069 u107 107)⟩,⟨(R (R Z749 u11 11) u143 143),Z1597,(R (R Z2881 u64 64) u184 184),(R (R Z749 u11 11) u143 143)⟩,⟨(R Z1013 u148 148),(R u101 Z1936 101),(R u121 Z3143 121),(R Z1013 u148 148)⟩⟩,⟨⟨(R u1 Z42 1),(R u121 Z1274 121),Z2412,Z3755⟩,⟨(R u75 (R u65 Z447 65) 75),Z1516,(R u37 (R u21 Z2719 21) 37),(R Z4123 u106 106)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1653 u80 80),(R u57 Z2928 57),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),Z3210,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1362 u11 11) u155 155),Z2511,(R Z3908 u107 107)⟩,⟨Z502,Z1542,Z2791,Z502⟩,⟨Z927,(R u100 Z1754 100),(R u60 (R u57 Z2950 57) 60),Z927⟩,⟨Z1129,(R u100 Z2054 100),Z3299,Z1129⟩⟩,⟨⟨(R u100 Z177 100),(R u60 Z1412 60),Z2610,(R Z3997 u107 107)⟩,⟨Z671,Z1565,Z2815,Z671⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),(R u57 Z3013 57),Z968⟩,⟨Z1187,(R u37 Z2278 37),Z3412,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1227,(R Z2380 u106 106),Z3645⟩,⟨Z335,Z1496,Z2674,(R Z4083 u107 107)⟩,⟨Z779,Z1605,Z2907,Z779⟩,⟨Z1026,(R u101 Z1941 101),Z3178,Z1026⟩⟩,⟨⟨(R u65 Z64 65),(R Z1310 u154 154),Z2424,Z3774⟩,⟨Z469,Z1520,(R u101 (R u85 Z2746 85) 101),(R Z4127 u107 107)⟩,⟨Z897,(R Z1658 u80 80),(R u121 Z2932 121),Z897⟩,⟨(R u21 Z1080 21),Z2009,(R (R Z3234 u64 64) u191 191),(R u21 Z1080 21)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z1366 u11 11) u155 155),(R Z2563 u178 178),(R Z3950 u106 106)⟩,⟨(R u76 (R u75 Z543 75) 76),Z1548,Z2795,(R u76 (R u75 Z543 75) 76)⟩,⟨Z932,(R Z1787 u36 36),(R u57 Z2955 57),Z932⟩,⟨(R u21 Z1140 21),(R u57 Z2076 57),Z3306,(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1425,Z2639,Z4019⟩,⟨(R Z694 u142 142),Z1571,Z2838,(R Z694 u142 142)⟩,⟨Z972,(R u101 Z1896 101),(R u121 Z3038 121),Z972⟩,⟨Z1201,(R u101 Z2310 101),Z3488,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1239 57),Z2398,Z3663⟩,⟨(R Z401 u80 80),Z1506,Z2680,(R (R Z4114 u106 106) u107 107)⟩,⟨Z791,Z1614,(R u57 Z2915 57),Z791⟩,⟨Z1040,(R u37 Z1960 37),(R (R Z3182 u64 64) u190 190),Z1040⟩⟩,⟨⟨(R u65 Z68 65),Z1316,(R Z2482 u108 108),Z3823⟩,⟨(R Z481 u12 12),Z1530,Z2766,(R Z4132 u107 107)⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121),Z904⟩,⟨(R u85 Z1104 85),(R u100 Z2043 100),Z3259,(R u85 Z1104 85)⟩⟩,⟨⟨Z141,Z1396,Z2586,Z3957⟩,⟨(R u76 (R u75 Z599 75) 76),Z1556,Z2802,(R u76 (R u75 Z599 75) 76)⟩,⟨Z944,(R u100 Z1801 100),(R u121 Z2981 121),Z944⟩,⟨(R u85 Z1157 85),(R u44 Z2118 44),Z3318,(R u85 Z1157 85)⟩⟩,⟨⟨Z261,(R u76 Z1432 76),Z2644,Z4030⟩,⟨(R Z719 u80 80),Z1583,Z2849,(R Z719 u80 80)⟩,⟨Z985,(R u37 Z1907 37),(R u57 Z3106 57),Z985⟩,⟨Z1214,Z2335,Z3501,Z1214⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1251 57),Z2402,Z3689⟩,⟨(R u1 Z424 1),Z1512,(R u100 Z2689 100),(R Z4118 u106 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1632 u64 64) u160 160),(R u57 Z2923 57),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),Z3206,(R u85 Z1062 85)⟩⟩,⟨⟨Z87,Z1338,(R (R Z2486 u80 80) u108 108),Z3868⟩,⟨Z491,Z1538,Z2771,Z4152⟩,⟨Z921,Z1729,(R u121 Z2945 121),Z921⟩,⟨(R u85 Z1108 85),(R u100 Z2048 100),Z3263,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z172 76),(R u60 Z1403 60),Z2591,(R Z3971 u107 107)⟩,⟨(R Z642 u5 5),Z1560,Z2811,(R Z642 u5 5)⟩,⟨Z957,(R (R u100 Z1868 100) u108 108),(R u60 (R u57 Z3003 57) 60),Z957⟩,⟨(R u85 Z1167 85),(R u60 (R u44 Z2226 44) 60),Z3327,(R u85 Z1167 85)⟩⟩,⟨⟨Z288,(R u21 Z1449 21),(R u60 Z2649 60),Z4052⟩,⟨Z724,Z1588,Z2859,Z724⟩,⟨Z991,(R u37 Z1913 37),(R u57 Z3118 57),Z991⟩,⟨Z1218,Z2349,Z3522,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1223,Z2369,Z3632⟩,⟨Z331,(R u85 Z1481 85),Z2660,Z4075⟩,⟨(R u75 Z763 75),Z1598,(R (R Z2884 u64 64) u184 184),(R u75 Z763 75)⟩,⟨(R Z1014 u148 148),(R u101 Z1937 101),(R u121 Z3144 121),(R Z1014 u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1280 121),Z2416,Z3756⟩,⟨(R u65 Z450 65),Z1517,(R u37 (R u21 Z2720 21) 37),(R Z4124 u107 107)⟩,⟨Z883,(R Z1655 u80 80),(R (R u57 Z2929 57) u185 185),Z883⟩,⟨Z1076,(R u101 Z1998 101),Z3211,Z1076⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R Z1363 u155 155),(R u121 Z2516 121),Z3940⟩,⟨(R Z510 u106 106),Z1543,Z2792,(R Z510 u106 106)⟩,⟨Z928,(R Z1763 u106 106),(R u57 Z2951 57),Z928⟩,⟨(R u21 Z1130 21),(R u100 Z2055 100),Z3300,(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1421,Z2613,(R Z3998 u107 107)⟩,⟨Z674,Z1566,Z2829,Z674⟩,⟨Z969,(R u101 Z1889 101),(R u57 Z3014 57),Z969⟩,⟨Z1197,(R u37 Z2291 37),Z3415,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1229,Z2382,Z3649⟩,⟨(R Z352 u69 69),Z1500,(R u100 Z2676 100),(R Z4084 u107 107)⟩,⟨Z780,Z1606,Z2909,Z780⟩,⟨Z1036,Z1957,(R (R Z3179 u64 64) u190 190),Z1036⟩⟩,⟨⟨(R u65 Z65 65),(R Z1311 u154 154),(R Z2434 u107 107),Z3810⟩,⟨Z476,Z1525,Z2753,(R Z4128 u107 107)⟩,⟨Z898,(R u37 (R u1 Z1666 1) 37),(R u121 Z2934 121),Z898⟩,⟨(R u21 Z1081 21),Z2011,(R (R Z3235 u64 64) u191 191),(R u21 Z1081 21)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1389,(R Z2565 u178 178),(R Z3951 u107 107)⟩,⟨(R u76 (R u75 Z544 75) 76),Z1551,Z2796,(R u76 (R u75 Z544 75) 76)⟩,⟨Z934,(R Z1788 u36 36),(R u57 Z2956 57),Z934⟩,⟨(R u21 Z1142 21),(R u57 Z2080 57),Z3310,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z184 76),(R u76 Z1426 76),Z2641,(R Z4023 u106 106)⟩,⟨(R Z697 u142 142),Z1572,Z2839,(R Z697 u142 142)⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),(R u121 Z3040 121),Z980⟩,⟨Z1202,(R u101 Z2320 101),Z3491,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),Z2399,Z3665⟩,⟨(R Z403 u80 80),Z1507,(R u100 Z2683 100),(R Z4115 u106 106)⟩,⟨Z797,(R (R Z1628 u64 64) u160 160),(R u57 Z2918 57),Z797⟩,⟨Z1041,(R u37 Z1961 37),(R (R Z3184 u64 64) u190 190),Z1041⟩⟩,⟨⟨(R u65 Z69 65),Z1335,(R (R Z2483 u80 80) u108 108),Z3825⟩,⟨(R Z485 u12 12),Z1532,Z2767,Z4144⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),Z906⟩,⟨(R u85 Z1105 85),(R u100 Z2044 100),Z3260,(R u85 Z1105 85)⟩⟩,⟨⟨Z147,(R u60 Z1398 60),Z2588,Z3962⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1557,Z2803,(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z945,(R Z1817 u107 107),(R u60 (R u57 Z3000 57) 60),Z945⟩,⟨(R u85 Z1158 85),(R u44 Z2130 44),Z3321,(R u85 Z1158 85)⟩⟩,⟨⟨Z262,(R u76 Z1434 76),Z2645,Z4035⟩,⟨(R Z720 u80 80),Z1584,Z2850,(R Z720 u80 80)⟩,⟨Z988,(R u37 Z1908 37),(R u57 Z3111 57),Z988⟩,⟨Z1215,Z2339,Z3517,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1265 121),Z2404,Z3696⟩,⟨(R (R Z429 u11 11) u137 137),Z1513,(R u100 Z2692 100),(R Z4119 u106 106)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1634,(R u57 Z2924 57),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),Z3207,(R u85 Z1064 85)⟩⟩,⟨⟨Z88,Z1339,(R (R Z2487 u80 80) u108 108),Z3896⟩,⟨(R u76 Z496 76),Z1539,Z2776,Z4158⟩,⟨Z923,(R Z1734 u36 36),(R u60 (R u57 Z2947 57) 60),Z923⟩,⟨(R u85 Z1109 85),(R u100 Z2049 100),Z3293,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1405,Z2592,Z3986⟩,⟨Z647,Z1561,Z2812,Z647⟩,⟨Z959,(R (R u100 Z1869 100) u108 108),(R u57 Z3010 57),Z959⟩,⟨(R u85 Z1168 85),(R u60 (R u44 Z2229 44) 60),Z3328,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1452 21),(R u60 Z2652 60),(R Z4054 u106 106)⟩,⟨Z728,Z1589,Z2862,Z728⟩,⟨Z992,(R u101 Z1932 101),(R u121 Z3132 121),Z992⟩,⟨Z1219,Z2351,Z3524,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1224,Z2370,Z3635⟩,⟨Z333,(R u85 Z1482 85),(R u60 Z2662 60),(R Z4081 u106 106)⟩,⟨(R u75 Z768 75),Z1599,(R (R Z2885 u64 64) u184 184),(R u75 Z768 75)⟩,⟨(R Z1015 u148 148),(R u101 Z1939 101),(R u121 Z3150 121),(R Z1015 u148 148)⟩⟩,⟨⟨(R u65 Z62 65),Z1288,Z2417,Z3769⟩,⟨Z459,Z1518,(R u101 (R u85 Z2736 85) 101),(R Z4125 u107 107)⟩,⟨Z894,(R Z1656 u80 80),(R u121 Z2930 121),Z894⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),(R (R Z3232 u64 64) u191 191),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1364 u11 11) u155 155),Z2541,Z3942⟩,⟨(R u76 (R u75 Z539 75) 76),Z1544,Z2793,(R u76 (R u75 Z539 75) 76)⟩,⟨Z929,Z1765,(R u57 Z2952 57),Z929⟩,⟨(R u21 Z1131 21),Z2057,Z3304,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1422,(R Z2615 u179 179),Z4014⟩,⟨Z684,Z1569,Z2832,Z684⟩,⟨Z970,(R u101 Z1890 101),(R u57 Z3015 57),Z970⟩,⟨Z1199,(R Z2299 u173 173),Z3447,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1231,Z2394,Z3651⟩,⟨Z371,Z1503,Z2677,Z4087⟩,⟨Z785,Z1608,Z2910,Z785⟩,⟨Z1037,Z1958,(R (R Z3180 u64 64) u190 190),Z1037⟩⟩,⟨⟨(R u65 Z66 65),(R Z1312 u154 154),Z2435,Z3816⟩,⟨Z478,Z1527,Z2764,(R Z4129 u107 107)⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),(R u121 Z2935 121),Z901⟩,⟨(R u21 Z1083 21),(R Z2033 u36 36),(R (R Z3236 u64 64) u191 191),(R u21 Z1083 21)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1394,(R Z2567 u178 178),Z3953⟩,⟨(R u76 (R u75 Z546 75) 76),Z1553,Z2797,(R u76 (R u75 Z546 75) 76)⟩,⟨Z936,(R u100 Z1797 100),(R u121 Z2977 121),Z936⟩,⟨(R u21 Z1144 21),(R u121 Z2109 121),(R Z3312 u124 124),(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u76 Z1428 76),Z2642,(R Z4024 u107 107)⟩,⟨Z715,Z1580,Z2840,Z715⟩,⟨Z982,Z1905,(R u60 (R u44 Z3068 44) 60),Z982⟩,⟨Z1206,Z2325,Z3495,Z1206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),Z2400,Z3668⟩,⟨(R Z404 u80 80),Z1510,(R u100 Z2685 100),(R Z4116 u106 106)⟩,⟨(R Z799 u12 12),(R (R Z1629 u64 64) u160 160),(R u57 Z2919 57),(R Z799 u12 12)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z3204,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1336,(R (R Z2484 u80 80) u108 108),Z3854⟩,⟨(R u76 Z486 76),Z1533,Z2768,Z4146⟩,⟨Z908,(R u101 (R u65 Z1703 65) 101),(R u121 Z2941 121),Z908⟩,⟨(R u85 Z1106 85),Z2045,Z3261,(R u85 Z1106 85)⟩⟩,⟨⟨Z153,Z1399,Z2589,Z3968⟩,⟨Z621,Z1558,Z2804,Z621⟩,⟨Z946,(R (R u100 Z1865 100) u108 108),(R u60 (R u57 Z3001 57) 60),Z946⟩,⟨(R u85 Z1159 85),Z2135,Z3322,(R u85 Z1159 85)⟩⟩,⟨⟨Z284,(R u76 Z1437 76),Z2647,(R Z4039 u106 106)⟩,⟨(R Z721 u80 80),Z1586,Z2855,(R Z721 u80 80)⟩,⟨Z989,(R u37 Z1910 37),(R u57 Z3112 57),Z989⟩,⟨Z1216,Z2346,Z3519,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),Z2406,Z3742⟩,⟨(R u75 (R u65 Z434 65) 75),Z1514,(R u37 (R u21 Z2710 21) 37),(R Z4120 u106 106)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1636,(R u57 Z2925 57),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),Z3208,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1340,Z2488,Z3897⟩,⟨(R u76 Z497 76),Z1540,Z2778,Z4164⟩,⟨Z924,(R u100 Z1750 100),(R u60 (R u57 Z2948 57) 60),Z924⟩,⟨(R u85 Z1111 85),Z2051,Z3294,(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u60 Z1407 60),Z2593,(R Z3995 u106 106)⟩,⟨Z648,Z1562,Z2813,Z648⟩,⟨Z962,(R (R u100 Z1870 100) u108 108),(R u57 Z3011 57),Z962⟩,⟨(R u85 Z1171 85),(R u60 (R u44 Z2235 44) 60),Z3351,(R u85 Z1171 85)⟩⟩,⟨⟨Z308,(R Z1470 u157 157),Z2654,(R Z4055 u107 107)⟩,⟨Z734,Z1592,Z2863,Z734⟩,⟨Z996,(R u101 Z1933 101),(R u121 Z3137 121),Z996⟩,⟨Z1220,Z2358,Z3525,Z1220⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
