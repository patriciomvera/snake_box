import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 140200551866551) (lf 2056427)) (node (node (lf 92919001325703) (lf 16912728094) (lf 92919001325703) (lf 92919001325703)) (lf 385069) (lf 44535120437257) (lf 2056403)) (node (node (lf 1946329093) (lf 139653278580836) (lf 1946329093) (lf 1946329093)) (lf 8855301943827497320592) (lf 62127843385361) (lf 3260675)) (node (lf 10404369013426501156891) (lf 101717107974297) (lf 1876069) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 11806208975238779502624) (lf 9298226494919463764140)) (node (node (lf 95118293082253) (lf 16912810024) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 8560262142083443753096) (lf 2089207)) (node (lf 47830433718291) (lf 93089501971846011145191444) (lf 5839052823) (lf 3211535)) (node (lf 8117288054694580748428) (lf 4094124083) (lf 108203214782563847118798918) (lf 3375433))) (node (node (node (lf 1543577607) (lf 125353990062096) (lf 1543577607) (lf 1543577607)) (lf 100617059377319) (lf 5167980613) (lf 9372026984762366017710)) (node (node (lf 97316510998665) (lf 12885606464) (lf 97316510998665) (lf 97316510998665)) (lf 11879702695) (lf 7315628109) (lf 16980598971)) (node (lf 100615985504407) (lf 34638307581975) (lf 1794139) (lf 3293467)) (node (lf 855771350710796430) (lf 35738221977629) (lf 57731273498665) (lf 3539285))) (node (node (node (lf 22541129293831) (lf 98966515908636) (lf 22541129293831) (lf 22541129293831)) (lf 89462576903014139050622984) (lf 47834058006599) (lf 8892402629997261095088)) (node (node (lf 10403111059) (lf 125357748158536) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 909391) (lf 17114783983)) (node (lf 101715094462613) (lf 9076626847213796245654) (lf 712783) (lf 3162411)) (node (lf 88521357631633) (lf 1564735) (lf 128108608430249) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 140200551833759) (lf 62129722466349)) (node (node (lf 92918464454789) (lf 704547) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 99135754527527676485877768) (lf 1728691)) (node (node (lf 86321931657363) (lf 139653412798566) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 132505178546321) (lf 3350935)) (node (lf 120407194837147) (lf 101717107875993) (lf 59930162274341) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 8412526040113556504708) (lf 12953575601) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 16912908340) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 1794253) (lf 17114783927)) (node (lf 30238247673863) (lf 93091568025198314593222676) (lf 729175) (lf 3522835)) (node (lf 8117414157133615890572) (lf 12819341499) (lf 128108608413863) (lf 3490121))) (node (node (node (lf 4764917767) (lf 85772107743256) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 4899512325) (lf 62129856946257)) (node (node (lf 7674638247921714299016) (lf 15772155968) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226791) (lf 15906513101) (lf 16980599021)) (node (lf 711652314142883974) (lf 93696104703966975552176150) (lf 1126020867820241050) (lf 3227941)) (node (lf 2214846481) (lf 103916399665309) (lf 62129454227529) (lf 3490135))) (node (node (node (lf 22541129293829) (lf 10469687324) (lf 22541129293829) (lf 22541129293829)) (lf 89464347826477860678565896) (lf 56630687883271) (lf 958515)) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 16040714439) (lf 2089213)) (node (lf 119307280507017) (lf 35737953558581) (lf 1040415) (lf 3309867)) (node (lf 88521223381137) (lf 35738356211759) (lf 128108474212521) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (lf 88255274414894044026257412) (lf 9371810785588751483038) (lf 132507057823949)) (node (node (lf 92919001391241) (lf 2064419) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 119311039013063) (lf 958517)) (node (node (lf 99516339658901) (lf 17046683755) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 119860928987282) (lf 3514795)) (node (lf 981886983818403986) (lf 101716973658265) (lf 107598678076773038304034852) (lf 3506497))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (lf 30239321546759) (lf 565315) (lf 110621361574202983892762670)) (node (node (lf 113810124972175) (lf 12214517814) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 1794243) (lf 135255501242552)) (node (lf 47832447049751) (lf 103915996881045) (lf 5973401625) (lf 3277079)) (node (lf 105014166282391) (lf 16845889723) (lf 9076870068535266394278) (lf 3244363))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 97926681079912863791333380) (lf 13577312605488510992464)) (node (node (lf 1204243) (lf 704579) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 15906611405) (lf 16980484285)) (node (lf 18143619751945) (lf 105015777091735) (lf 761933) (lf 3227943)) (node (lf 2214830105) (lf 106115557138589) (lf 13282128667113555558440) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 16912711708) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 127007486189767) (lf 1007667)) (node (node (lf 1677893651) (lf 1925206) (lf 1677893651) (lf 1677893651)) (lf 106114751783081) (lf 1712209) (lf 2072769)) (node (lf 119307280490633) (lf 35737953558553) (lf 729121) (lf 3473717)) (node (lf 303139) (lf 69823350956079) (lf 8855486620552901755048) (lf 3506535)))) (node (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 35738356260897) (lf 130307497500845)) (node (node (lf 7379382255801213173892) (lf 100066832859176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009381) (lf 8560262142083443769540) (lf 8523800631)) (node (node (lf 810733704834072708) (lf 17047715966) (lf 810733704834072708) (lf 810733704834072708)) (lf 6863008549520194945170) (lf 1531287651155116052) (lf 3227913)) (node (lf 88521223397525) (lf 12953526425) (lf 1062977070777794724) (lf 3227973))) (node (node (node (lf 13221666949) (lf 85771570872336) (lf 13221666949) (lf 13221666949)) (lf 56628540137479) (lf 1630403) (lf 140203773452495)) (node (node (lf 927837191354310790) (lf 16912924726) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243495) (lf 6241787981) (lf 8255135803)) (node (lf 84023517546408279781031942) (lf 846776247694688404) (lf 5973286937) (lf 3424537)) (node (lf 720663361889681550) (lf 1548349) (lf 9076870067985174806694) (lf 3375445))) (node (node (node (lf 13355901063) (lf 139648178307096) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 1026932878649893058) (lf 13577312604388730732592)) (node (node (lf 10134659219) (lf 2064579) (lf 10134659219) (lf 10134659219)) (lf 26941189333009) (lf 663631) (lf 8523735103)) (node (lf 84628054252196339615170568) (lf 105015642742935) (lf 139103053766813) (lf 3424553)) (node (lf 2214797329) (lf 139100905971869) (lf 128108608659625) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 100066161770526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560081976655523119240) (lf 1035941177349128326) (lf 2023651)) (node (node (lf 1946361877) (lf 126459138850916) (lf 1946361877) (lf 1946361877)) (lf 97318390276241) (lf 62127843418185) (lf 3187075)) (node (lf 7969822190145161576596) (lf 31339638497305) (lf 6913040483) (lf 3408183)) (node (lf 1368227) (lf 96114251527134608856825886) (lf 1007723) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 140200551866527) (lf 1941613)) (node (node (lf 110511187370119) (lf 139648580960286) (lf 110511187370119) (lf 110511187370119)) (lf 10994736881380318609442) (lf 57729796874249) (lf 2056371)) (node (node (lf 3557007381) (lf 15435915366) (lf 3557007381) (lf 3557007381)) (lf 1466419) (lf 7583965201) (lf 3293443)) (node (lf 10404369013426501148690) (lf 12416639157) (lf 59930162520133) (lf 3277117))) (node (node (node (lf 2483200005) (lf 3277179) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 11806208975238511067168) (lf 1957999)) (node (node (lf 112710479126669) (lf 139649252048936) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 12175328519692063703106) (lf 2023655)) (node (lf 17044108140551) (lf 93091568025198314593337380) (lf 7986667543) (lf 3457297)) (node (lf 8117414157133615939732) (lf 8254890043) (lf 108203214782563847118798886) (lf 3408201))) (node (node (node (lf 2617319431) (lf 131951059927056) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 55530505183301) (lf 8855513644349823500462)) (node (node (lf 97317584773257) (lf 125357211287616) (lf 97317584773257) (lf 97317584773257)) (lf 12819243183) (lf 7315496973) (lf 17114816731)) (node (lf 100615582834823) (lf 93694038668630720082395158) (lf 761947) (lf 3326235)) (node (lf 1318945) (lf 35738221912093) (lf 62129454243913) (lf 3359063))) (node (node (node (lf 22541666164743) (lf 100066027552796) (lf 22541666164743) (lf 22541666164743)) (lf 89464347826477860678582308) (lf 56630687899719) (lf 974965)) (node (node (lf 12013723795) (lf 13422649416) (lf 12013723795) (lf 12013723795)) (lf 26941055115281) (lf 14027448519) (lf 17114718399)) (node (lf 119307280507029) (lf 9076653869361651826838) (lf 1040471) (lf 3195179)) (node (lf 106113677910173) (lf 35738356244535) (lf 132506789388457) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 140200551768223) (lf 13429734148749316948012)) (node (node (lf 92919001325701) (lf 1335382) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 99135754527527676485861384) (lf 1126035161941164210)) (node (node (lf 99516071190675) (lf 16107044971) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 1080978823360118984) (lf 3416479)) (node (lf 102814874558611) (lf 12416639145) (lf 107598678076773038304280644) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 12953575585) (lf 69826572574799)) (node (node (lf 9961593105864873598982) (lf 139650057355316) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12684992653) (lf 1695939) (lf 16577781943)) (node (lf 47830433718279) (lf 103915996995733) (lf 5973401673) (lf 3178773)) (node (lf 1302559) (lf 12685107355) (lf 127008828350631) (lf 3539273))) (node (node (node (lf 4765048839) (lf 86871619387416) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 6778626117) (lf 62129856946225)) (node (node (lf 7674638256168252850316) (lf 131954281152576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 14832738501) (lf 16980599005)) (node (lf 819738705199775878) (lf 93696104730989123407757334) (lf 1810525) (lf 3309861)) (node (lf 4362346527) (lf 139100906021045) (lf 62129454227497) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 97318121824421) (lf 98530627489893313900199942) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 15301640278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 13893165199) (lf 2089201)) (node (lf 119309428007063) (lf 31339772813353) (lf 8523538463) (lf 3326251)) (node (lf 106113677893785) (lf 35738356211743) (lf 16175145129) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 9371810785588483047582) (lf 132507057823917)) (node (node (lf 110511187435657) (lf 2064547) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 119310502125705) (lf 2023543)) (node (node (lf 99516071190661) (lf 17047576702) (lf 99516071190661) (lf 99516071190661)) (lf 12148170899) (lf 6241689621) (lf 3547567)) (node (lf 981886983952621714) (lf 12416622761) (lf 1062977070778040516) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 581699) (lf 140203907735783)) (node (node (lf 96217938911367) (lf 125356540198966) (lf 96217938911367) (lf 96217938911367)) (lf 3288719399) (lf 1053962173398220994) (lf 2056315)) (node (lf 47832446984199) (lf 846777897163571364) (lf 48934106505241) (lf 3293463)) (node (lf 87421577519247) (lf 12550824091) (lf 8781695141208057757862) (lf 3260747))) (node (node (node (lf 11208351879) (lf 109961363914776) (lf 11208351879) (lf 11208351879)) (lf 6715398561535624495238) (lf 125907840344261) (lf 13577312605488510992432)) (node (node (lf 1543675923) (lf 1597526) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 15906480269) (lf 16980353213)) (node (lf 84626873552489231146975240) (lf 101717107859607) (lf 761885) (lf 3309863)) (node (lf 2214830097) (lf 139101174472885) (lf 132506789404901) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 139648446742556) (lf 40134926016521) (lf 40134926016521)) (lf 101716168319113) (lf 127007083520135) (lf 811059)) (node (node (lf 1946329107) (lf 16107044950) (lf 1946329107) (lf 1946329107)) (lf 97318524493969) (lf 5436465225) (lf 1974465)) (node (lf 119307817394313) (lf 31339772715033) (lf 663585) (lf 3506485)) (node (lf 319523) (lf 69823350956063) (lf 893035) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 35738221944865) (lf 139104127393965)) (node (node (lf 9887797121271134789636) (lf 105564391079976) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234853) (lf 8560226109437932765320) (lf 7986798679)) (node (lf 1237015) (lf 1482805) (lf 1531287650886516756) (lf 3293449)) (node (lf 86322065875085) (lf 12416524441) (lf 1892455) (lf 3211591))) (node (node (node (lf 13221798021) (lf 86871082516496) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 1728707) (lf 140203773452463)) (node (node (lf 82209907429036952849072140) (lf 139650191573046) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7449468967) (lf 5436448781) (lf 13946306040904549089338)) (node (lf 87421443301523) (lf 846777897163456660) (lf 5973286937) (lf 3473689)) (node (lf 855771900802187414) (lf 35738222026805) (lf 1908841) (lf 3391829))) (node (node (node (lf 13356032135) (lf 86871887822876) (lf 13356032135) (lf 13356032135)) (lf 22542605918217) (lf 918844288368394372) (lf 16175194349)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 7449747535) (lf 14093884496544902529086)) (node (lf 84628054252200188107210760) (lf 7010591510958326464662) (lf 139103053652125) (lf 3457321)) (node (lf 4362346521) (lf 139100905906333) (lf 132506789404873) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 105563719991326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118005452542083208) (lf 1646665) (lf 2023635)) (node (node (lf 29138736029701) (lf 15301697636) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833321) (lf 7583965261) (lf 3195139)) (node (lf 7969822186296669536392) (lf 35737953443865) (lf 106993846205060452603936802) (lf 3473719)) (node (lf 1466531) (lf 106115691405495) (lf 1941739) (lf 3342701))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902597) (lf 105015642808479) (lf 62129722662989)) (node (node (lf 110512261111943) (lf 12080930868) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 99135754527527676485877828) (lf 1859795)) (node (node (lf 3556941829) (lf 131956831289446) (lf 3556941829) (lf 3556941829)) (lf 3691421747) (lf 114912858284177) (lf 3318163)) (node (lf 87421711769747) (lf 106115288719529) (lf 55531981545509) (lf 3211583))) (node (node (node (lf 4630683653) (lf 3309947) (lf 4630683653) (lf 4630683653)) (lf 6641602578041397330052) (lf 11806208974138999439392) (lf 69826572574823)) (node (node (lf 95118293049477) (lf 105565196386356) (lf 95118293049477) (lf 95118293049477)) (lf 12684992677) (lf 1695949) (lf 2023607)) (node (lf 30238650343447) (lf 93091568025198314593337364) (lf 12618104419557713690646) (lf 3490065)) (node (lf 8117414157133615939724) (lf 8254906427) (lf 108203214755541699262988326) (lf 3424585))) (node (node (node (lf 4764803079) (lf 16912613392) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 42336097181701) (lf 9372026984762365821102)) (node (node (lf 6493974569610265067656) (lf 126456722931776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702671) (lf 14027432133) (lf 17114816699)) (node (lf 100615985488019) (lf 93696104730989123407855654) (lf 8255152219) (lf 3391773)) (node (lf 35736342749213) (lf 11658617006051033448476) (lf 62129454243881) (lf 3408215))) (node (node (node (lf 40133852209159) (lf 105563585773596) (lf 40133852209159) (lf 40133852209159)) (lf 89464347826474012186542088) (lf 47833655336967) (lf 1007733)) (node (node (lf 14161207443) (lf 131954818023496) (lf 14161207443) (lf 14161207443)) (lf 62125695672361) (lf 16040730831) (lf 140204578824383)) (node (lf 119307817394327) (lf 9076653868811560468630) (lf 712735) (lf 3244331)) (node (lf 88521357598865) (lf 35738356244511) (lf 15638241481) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (lf 55528894275589) (lf 9371810785588751548590) (lf 13429720636300764741676)) (node (node (lf 110511187370117) (lf 15302156388) (lf 110511187370117) (lf 110511187370117)) (lf 1532067) (lf 114912455614661) (lf 958565)) (node (node (lf 99516339626131) (lf 2064491) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 1080978823360118928) (lf 3449251)) (node (lf 120407060603027) (lf 12416639129) (lf 107598678076773038304280612) (lf 3440961))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 12953526449) (lf 69826572574767)) (node (node (lf 87420906365063) (lf 105565330604086) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 1794255) (lf 1908953)) (node (lf 47832447000599) (lf 103916265447589) (lf 5973401625) (lf 3211543)) (node (lf 4228112407) (lf 16845873339) (lf 131407143297191) (lf 3162443))) (node (node (node (lf 10134560903) (lf 98966247473176) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 5167947781) (lf 62129856913489)) (node (node (lf 7674638256168252850312) (lf 16913006656) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 15906480325) (lf 16980598973)) (node (lf 1253401) (lf 93696104730988573316399126) (lf 761947) (lf 3326245)) (node (lf 18143888220177) (lf 139100906021021) (lf 57731139051561) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 126454307012636) (lf 40133852209157) (lf 40133852209157)) (lf 101716168335525) (lf 98531217785703672605851654) (lf 974899)) (node (node (lf 1220629) (lf 15435874390) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 16040714383) (lf 2089153)) (node (lf 101715631349909) (lf 31339772813337) (lf 761937) (lf 3375413)) (node (lf 864779649745649816) (lf 69823350956087) (lf 132506789159081) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 1581121) (lf 139104127590605)) (node (node (lf 110512261177481) (lf 17046683683) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 119311039013061) (lf 8523800679)) (node (node (lf 99516339626117) (lf 16913399920) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 1531287651155116100) (lf 3383707)) (node (lf 1286173) (lf 12416622745) (lf 1062977070778040484) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (lf 56627600613383) (lf 811075) (lf 132507192058063)) (node (node (lf 113811198828687) (lf 126456051843126) (lf 113811198828687) (lf 113811198828687)) (lf 4228259887) (lf 1679437) (lf 8523833435)) (node (lf 84022336846697872777953286) (lf 846777897163571348) (lf 729161) (lf 3375385)) (node (lf 105014032031895) (lf 16845856923) (lf 9076843046387410583718) (lf 3293515))) (node (node (node (lf 13355835527) (lf 10201251864) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 125907571875973) (lf 13577312605488510795824)) (node (node (lf 1812127763) (lf 15302418532) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 8707854109071898083468) (lf 1139548160517701820)) (node (lf 84628054144109948558278664) (lf 105015642841255) (lf 6241755165) (lf 3375401)) (node (lf 4362346525) (lf 103915996946589) (lf 15638257893) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 92369580261406) (lf 40134926082057) (lf 40134926082057)) (lf 6789194545579406164104) (lf 127007486173319) (lf 13651140118578578866226)) (node (node (lf 3556941843) (lf 2064470) (lf 3556941843) (lf 3556941843)) (lf 132503030849705) (lf 7583965263) (lf 139654890127552)) (node (lf 6789122479188201341064) (lf 35737953542185) (lf 1585317652275527712) (lf 3522869)) (node (lf 811043) (lf 69823216705591) (lf 909419) (lf 3228009)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 11806208975238779568176) (lf 8855504637150434525356)) (node (node (lf 86321394720901) (lf 11274993704) (lf 86321394720901) (lf 86321394720901)) (lf 7315365933) (lf 8560262138234951729288) (lf 7986798647)) (node (lf 17044108140563) (lf 33538930286613) (lf 12544308438262711091220) (lf 3326217)) (node (lf 103914386186381) (lf 7084382990303170461848) (lf 57731273252903) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 105562780467216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 1859779) (lf 131407143362735)) (node (node (lf 82209907429036952849072136) (lf 13087801408) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243471) (lf 6241755205) (lf 17114833147)) (node (lf 100615582834835) (lf 1499191) (lf 14564270233) (lf 3490073)) (node (lf 855771900802187406) (lf 35738222026781) (lf 62129454243941) (lf 3473749))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786663433) (lf 1026932878448541828) (lf 16175194321)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 647239) (lf 17114816751)) (node (lf 84628054252200188107194376) (lf 9076653869361651925158) (lf 745559) (lf 3506473)) (node (lf 4362346513) (lf 9298023808194401697964) (lf 15638257865) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 10603905054) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 57729259987013) (lf 2023603)) (node (node (lf 1677893637) (lf 131956697071716) (lf 1677893637) (lf 1677893637)) (lf 106114751733905) (lf 7583965257) (lf 3227907)) (node (lf 7969822190145161576584) (lf 106115288719541) (lf 15504023779) (lf 3506487)) (node (lf 1859747) (lf 106115691372719) (lf 1958123) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 140200551833775) (lf 62129722662957)) (node (node (lf 84122371432581) (lf 12886237248) (lf 84122371432581) (lf 84122371432581)) (lf 1417379) (lf 99135754527523827993837576) (lf 1859763)) (node (node (lf 83417800140907063963435012) (lf 16913317990) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959857203) (lf 114912724066449) (lf 3326211)) (node (lf 102815008792731) (lf 12953526455) (lf 57731139018789) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3342715) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 12953575613) (lf 62129856897103)) (node (node (lf 918828891648401540) (lf 12080300084) (lf 918828891648401540) (lf 918828891648401540)) (lf 11611185293) (lf 1679555) (lf 17114783975)) (node (lf 47830836387863) (lf 93091568007182266614972436) (lf 1777753) (lf 3358995)) (node (lf 8117414155484147122316) (lf 94905178124558541550665754) (lf 131407277777063) (lf 3457353))) (node (node (node (lf 2617434119) (lf 139647641436176) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 6778593349) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 12885778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040468655) (lf 14832771277) (lf 16846119099)) (node (lf 100615985488007) (lf 93696104730989123407855638) (lf 14698569883) (lf 3195173)) (node (lf 35736342749209) (lf 106115557187765) (lf 57731273269289) (lf 3473751))) (node (node (node (lf 40134925950983) (lf 109961632350236) (lf 40134925950983) (lf 40134925950983)) (lf 89464347826477860678582280) (lf 56630687948871) (lf 958563)) (node (node (lf 12013756563) (lf 16913072200) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 14027448463) (lf 1148555360443678910)) (node (lf 101715094462601) (lf 1515577) (lf 1040463) (lf 3260715)) (node (lf 106113677910169) (lf 69823350956091) (lf 15638241449) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 88255274378863047984037892) (lf 9371810785588751548574) (lf 139104396091621)) (node (node (lf 110512261111941) (lf 15436374118) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064430754) (lf 119310502125765) (lf 7852564533)) (node (node (lf 86321931657349) (lf 2064619) (lf 86321931657349) (lf 86321931657349)) (lf 12282405043) (lf 14698569875) (lf 3482023)) (node (lf 102815008776339) (lf 12953526453) (lf 107598678058756990325784612) (lf 3473729))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 7121298999747529801888) (lf 110621361578709332567638062)) (node (node (lf 96217938927759) (lf 109963377180726) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 1925327) (lf 1777849)) (node (lf 47832446984211) (lf 101716973625493) (lf 5973401673) (lf 3227927)) (node (lf 88521357615255) (lf 12819325083) (lf 9076870068535266394310) (lf 3195211))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 6778560517) (lf 62129856716849)) (node (node (lf 7674638256168252833928) (lf 139650862661696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 13758931085) (lf 16980484317)) (node (lf 18143619768329) (lf 105015777091751) (lf 6241869853) (lf 3211559)) (node (lf 35736342732825) (lf 106115557138605) (lf 62129453998121) (lf 3375457))) (node (node (node (lf 40134925950981) (lf 131951865233436) (lf 40134925950981) (lf 40134925950981)) (lf 101716705222823) (lf 98531217821735768159698950) (lf 1007715)) (node (node (lf 29138736029715) (lf 876630) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446929) (lf 1071971074416623758) (lf 2072817)) (node (lf 119307817394325) (lf 35737953558569) (lf 761889) (lf 3391797)) (node (lf 864779649611399312) (lf 35738356146207) (lf 15638012073) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 35738356260913) (lf 139104127590573)) (node (node (lf 110512261243017) (lf 17046986878) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 119310502109321) (lf 8523800663)) (node (node (lf 702645114753925252) (lf 139654083887216) (lf 702645114753925252) (lf 702645114753925252)) (lf 12282388627) (lf 1531274456746983444) (lf 3178761)) (node (lf 85837127537679366701088780) (lf 12953526441) (lf 1044961022799544484) (lf 3178821))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 1614019) (lf 132507192058031)) (node (node (lf 927837190414786694) (lf 131953610063926) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449485359) (lf 5436448837) (lf 8523833403)) (node (lf 84023517438318590189256710) (lf 828761849185206420) (lf 729113) (lf 3408153)) (node (lf 7010483411371519295630) (lf 9224227824150620029082) (lf 9076870068535266164902) (lf 3342667))) (node (node (node (lf 11208417415) (lf 16912678936) (lf 11208417415) (lf 11208417415)) (lf 8486322024707295297670) (lf 125907840311429) (lf 13577312605488242360368)) (node (node (lf 10109040946669330530323) (lf 2064451) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 35737416622121) (lf 1695823) (lf 2089087)) (node (lf 84628054252200188107210772) (lf 100617327796375) (lf 6241755165) (lf 3408169)) (node (lf 35736342700049) (lf 139100905971885) (lf 128108608659657) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 98966650126366) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123428) (lf 927851487757353094) (lf 2056439)) (node (node (lf 29139004497941) (lf 17046683734) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 5436448841) (lf 3162371)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 1859683) (lf 3359031)) (node (lf 1351843) (lf 69823216672799) (lf 876643) (lf 3178861)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 11806208975238779568160) (lf 9298240007368015970476)) (node (node (lf 95117487743109) (lf 125355600674856) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 8560262142083443769480) (lf 7986667575)) (node (lf 30238247673875) (lf 33538661720085) (lf 7986667591) (lf 3178765)) (node (lf 6936696433977169445004) (lf 4228358203) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 1105927) (lf 9664380944) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 1613893) (lf 140203773255855)) (node (node (lf 82209907429036952849055752) (lf 109964048269376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 7315497029) (lf 16980599003)) (node (lf 87421443301511) (lf 34638307680295) (lf 14564262040) (lf 3522841)) (node (lf 855771900802154638) (lf 35738221977645) (lf 57731273498697) (lf 3490133))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 1630279) (lf 16175177905)) (node (node (lf 14161191059) (lf 13422477384) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 7449731143) (lf 17114816703)) (node (lf 84122774184073) (lf 9076653869361651925142) (lf 1040475) (lf 3522857)) (node (lf 88521357631641) (lf 9298023808194401632412) (lf 15638257833) (lf 3375461))) (node (node (node (lf 92918464454791) (lf 125354929586206) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034107016) (lf 40136939708425) (lf 2056419)) (node (node (lf 3556974613) (lf 16913301604) (lf 3556974613) (lf 3556974613)) (lf 8855301943827497320616) (lf 5436416017) (lf 3252619)) (node (lf 7969822190145161560200) (lf 101717107974313) (lf 8634112179769926238370) (lf 3522871)) (node (lf 1351717) (lf 105015911309471) (lf 1925347) (lf 3244399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a2fcc5f90d75 0xd8a0e2c1c507d6 0x1f4a1adc35b0cfa 0x1aee39c8363903a) (w 0xcea48dc30f06bd 0x126a48ec1150432 0x23400c491f8bc2 0x20a43f049218106)) (q (w 0xc92491c8090fc3 0x2496182869101fe 0x1e84493c82d0f85 0x24ae41687769253) (w 0x55c1a3892d8e6a 0x12497c0ff060a 0x2da498c06300d6 0x1a1c2d8493385a6))) (q (q (w 0x14b40ab49358cfa 0x189436d4937825a 0x6a41d581929273 0x249c39a493b8342) (w 0x24fe3388346927b 0x624a0c52b0a31 0x20aa4a1c10b0226 0x9cc19a4945905a)) (q (w 0x4fc00c42738672 0x252604e89478276 0x1a7c29581310a49 0x253637488aa9297) (w 0x20a43a2494f9152 0x1f0c41687b88e8b 0x254e414878a92a3 0x255637686e91199)))) (q (q (q (w 0x255448c86f1119d 0x255e41687ce92ab 0x205638a88150ce9 0x25663f7880f0f8d) (w 0xd7a4adc40906b5 0x1eea4aec6a90812 0x25863e8895f9052 0x1f5a4abc9570f85)) (q (w 0x25963c889638fb2 0x1724b3c9530edd 0x20b43c449698496 0x4d6396813492d7) (w 0xd144b6c92b0f11 0x84c147496f8846 0x25ce33e833492e3 0xa3a433c53d10cd))) (q (q (w 0x77c0dc42f785ee 0x25de26986d492eb 0x1b524bcc7770689 0xc824bdc54b0c06) (w 0x23da190c3290cd2 0x20b440343298d42 0x1a94358497d8fd2 0x1c14399497f8bde)) (q (w 0x1cce4b684228e0b 0x128c3b487cd0f69 0x91c1b049818506 0x261618983349307) (w 0x1daa4c3c5ef0d61 0xd7a3b5c2830e12 0x91c1ad49898d52 0x2636339858e9317))))) (q (q (q (q (w 0x263e3c683e10845 0x127a397c81b0e5d 0xa3a4c8c49d098a 0x20a43b74993853e) (w 0x1efc3ec8772932b 0x146c4ccc327132f 0x1a4418283691337 0x267e29e88de933b)) (q (w 0x26863f1880f0f79 0x15d24d1c58f0a36 0x1aac2db49a592c2 0xf6419a49a78492) (w 0x26ae120835a9353 0x20aa4d6c401051d 0x259c212496b92d6 0x26c64d2851c935f))) (q (q (w 0x266a4d9c7d90f7d 0x7e413d49b58d22 0x20b43f449b783ee 0x19ec34483609373) (w 0x26f635f85489377 0xa0a4dfc5590965 0x92c13e47698ed2 0x15224e1c5e11383)) (q (w 0x9fa2a4c50f031a 0x251c43e49c585f6 0x26a24a3c88b11a6 0x4f400c49a9861e) (w 0x237445d89c78286 0x272e23888de9393 0xc824e6c96d083d 0x26be10382eb135e)))) (q (q (q (w 0x23dc4e7c6e911e9 0x1c2c3c5841f07da 0x230418283250ede 0xd9c12483971162) (w 0x1bbc47a49d18d1e 0x275637888f493a7 0x23cc4d789d79182 0xd9c4e8889d13a6)) (q (w 0x275e1e089d693a3 0x23ac0ea83c113a1 0xdc087859710d2 0x229c1cc88c10072) (w 0xc924e8c0ed072a 0x21f41e081c512ce 0x36c08481b710d2 0x5840b689d10032))) (q (q (w 0xe64460836701da 0xe5445388b1060a 0xe3412982c90596 0x5da0b6c1f90736) (w 0x20fc4a381c58126 0x27460e181dd0396 0xfb434c82eb12dd 0x1ba437788f711e6)) (q (w 0x27444ecc8f512df 0x22741b3822b0012 0x5b445883051182 0xe641cd838d0d22) (w 0x1a8c3588395114e 0x16ac29b88550a4e 0x276e21c805b0b52 0x3124ecc30513b1)))))) (q (q (q (q (q (w 0x20fc43489dd813a 0x27640e181dd03aa 0xb044ed89210032 0x94c46088a70596) (w 0xe641ca889d1162 0x1ac41b3839b071a 0x8ac0fc86a30872 0x215429385a900b6)) (q (w 0x17c0bf49db8a6e 0x278629a88de93bf 0x239a4f1c1e5037d 0x188433049e58a6a) (w 0x198629a88528c43 0x10ba429c3ed0689 0x62217c2c90582 0xd124f3c10f0212))) (q (q (w 0x273634c83ed139a 0x1d5a4edc9db13c1 0x27a63b789e19052 0xbac2e5832304c6) (w 0x43c0bf49eb840e 0x1d6440e878c93db 0x27c6131842513df 0x276a4f9c4cd0c3d)) (q (w 0x72c42549db8a52 0x27d60ff82629097 0x108a4fbc3c10849 0x1e924fcc1cb07e6) (w 0x27f63e989fb903a 0x206c37e49ff8912 0x187a500c0050eca 0x280e2c985970552)))) (q (q (q (w 0x187c15182a904fd 0x281e1eb828e940b 0x202c504c81d0eb1 0x180c0ff865904c6) (w 0x281a505c5930b2e 0x283619a8a078796 0xc5c34586df06bd 0x25c64b88336941f)) (q (w 0x1ec2508c3050645 0xc3c19b4a139036 0x1eec41487a2942b 0x216250cc485142f) (w 0x28763748a1b8ac6 0x258428a4a1f90ae 0x22413f4a218aea 0x289630a85929447))) (q (q (w 0xd12513c6150b29 0x28ae1b48a29860a 0xf6c1474a2d8d32 0x156c4df4a2f879a) (w 0x186c01c84d4937f 0x36c259828f0032 0x6a40d28189030e 0x152226ac9bf145e)) (q (w 0x27425980190d7e 0x7844df84d50146 0x6e41d7840c8a93 0x1c2438343af837e) (w 0x1c2618980ea8e0f 0x165c151865f13e5 0xe4c10d859504fe 0x1c2c3dd85148cbf))))) (q (q (q (q (w 0xffc152828e937f 0xc3c48d8337066a 0x28c6086801893e7 0x2152519c3150d15) (w 0x1f643e44a1f943e 0x261251bc77d146b 0x247400c8985821a 0x28ee08689a89473)) (q (w 0x172c51ec20704c5 0x290618a828e947f 0x28b2521c1151351 0x40c28c4a2d87da) (w 0x107a522c6910aa6 0x29261928a4792ce 0x108a525c4fd0ae9 0x9bc1294a4d85d6))) (q (q (w 0x1b14147426f8582 0x294651b8348949f 0x1d74529c7d90f51 0x13f4133848914ab) (w 0x1cfa52bc2eb0b9e 0x111c28a473f8e26 0x218607c886094b3 0x1bfc52dc6fd0009)) (q (w 0x25e638a897894bb 0x14624f0c9e10f75 0x61c0dd4a5f8f76 0xfb4526889c94c3) (w 0x22ba526c1db0ac6 0xd7a531c8b3088e 0x29960fc824d1482 0x1d62533c30f0665)))) (q (q (q (w 0x1a2a1b1c57506c6 0x299418a8a698762 0x29ae12681f9051e 0x1dfa3afc7130ebd) (w 0xc4c00c477f8e26 0x29be122828e94db 0x1222538c37110a5 0x1d4539c4fd0b9e)) (q (w 0xdb4182832694eb 0x1c4c3ba4a7781fe 0x280650082828eeb 0x116a53cc21f14cd) (w 0x16542cb802f099a 0x285253dc21b0cbe 0x27f42ba4a7d8706 0x2a0607f8a5e94ff))) (q (q (w 0x1472541c37b14ad 0x172427e84471432 0x147647489171202 0xd12542c7650505) (w 0x92445d4a878ce6 0x2a261bd83711146 0x128a545c5cd11f9 0xf4451c4a8d8f62)) (q (w 0xf1e1e3828e951f 0xf261ea83c9051d 0xcec19a821914d9 0x23241e4886494db) (w 0x1a0c1d689709523 0x203c40649718c02 0x1964549c7d5101b 0x27f42424a958aea))))))) (q (q (q (q (q (q (w 0x13f422385c90aea 0x111c2e4848493fb 0x23fc3748900952f 0x2a6e37589149533) (w 0x1bbc48b4a9d8dd2 0x2a5a54fca9d1232 0x1d45414aa189fa 0x2a8e2a989b09507)) (q (w 0x2a963b788290e6d 0x28fa553c7e10f45 0x1eec28d4aa985d6 0x1c4c4094aab8d22) (w 0x2ab628187930cb2 0xcd2557c0370669 0x3fc1934ab1854a 0x1a645384ab38d22))) (q (q (w 0x4941fb892e956b 0x154c4fe4ab78d32 0xfb43998a709573 0x203c3d347338d32) (w 0x218255dc73b0f4f 0x39c18c486181fe 0x2af655d815c81cf 0x6a255fca170a35)) (q (w 0xe0c5334ac1813a 0x1d455e8a729587 0x2b1e1c1891a958b 0x2a02564c6170b29) (w 0x10fc28d4a819052 0x4941a54acb8b2e 0x24b40ae4acd8d32 0x2192496c0ff1456)))) (q (q (q (w 0x1cda567c1db03a2 0x154428a4ad192be 0x1be437b800495a7 0x2b5e0c481c095ab) (w 0x297a51cc3931471 0x1cdc3468ad98e16 0x7442cb815d11fe 0x14fc438848f0aa6)) (q (w 0x2b0c35880ed0792 0x1a8c126838314fa 0x276c2d585a903f2 0x233256dc90f143e) (w 0xc0c19b8add871e 0x56c1a480ed03b6 0x1c4439a877d02b2 0x14943e187c90e2a))) (q (q (w 0x2b6c45c869f025a 0x287c4ed822b08be 0x10944664adb91ea 0x146c3588151071e) (w 0x23fc2cb843f091e 0x1d9414182990406 0xc3449886fd0dfe 0x1df41a486690616)) (q (w 0x1c5438887890f72 0xac429287c30f92 0x22e4129869f025a 0x16c11581f908be) (w 0x7fc46b8891121a 0x228403a88e704be 0x2b7e3c5842482a3 0x158c3dd89550e16))))) (q (q (q (q (w 0x74447f868d0a32 0x123c43885970aa6 0x1ac407683b90792 0x9341c18a7d1586) (w 0x1d412f88e702a2 0x16a40fc86a31142 0x7fc48789db0b56 0x2b862a9851882a3)) (q (w 0x2b960768ae390e2 0xc0c19983370792 0x1c443dc877d0692 0x14943e187c90e2a) (w 0x23fc34f812d0d1a 0x9141c9865f1172 0x2b6c02f81510492 0x8ac0fc845f03fe))) (q (q (w 0x287c4ed85ab0b52 0x94a0a8c8f5121e 0x21c41e88a8f085e 0x70c0ed81d1119a) (w 0xbac54f442f83f2 0x9141f684251142 0xee41e883c9119a 0x3b407c833510e2)) (q (w 0x243c0fc842f02ae 0x172c47f4a8f9172 0x141c13189151406 0x3341708509091a) (w 0x21c43b281e10506 0x211437e80f90dfe 0xb040ab888111ce 0x1d403889310596)))) (q (q (q (w 0x94c0ed83e907d6 0xe3c1c988cd1142 0xc0c185830d151e 0x1e243be834b0692) (w 0x1c5438887350eaa 0x4b429287c30f92 0x117c21c88b90d3e 0x16a402d822b03f2)) (q (w 0x243c48689db0b56 0x123602f88d71122 0x3e419a83c910e1 0x28c2547c90f01da) (w 0xf245618335006e 0x2462518c30f0706 0x3645078adb8ac6 0xcd401b801901be))) (q (q (w 0xe0c18785ab1586 0x10e40fc805b0d46 0x172c3ab8262941f 0x255454f870b05d6) (w 0x1a3428c85630f76 0x2ba6072868a95cf 0xa3c1d483ad158e 0x165c111821f0032)) (q (w 0x154c5078ae711fe 0x123c5478a3110e2 0xc3c45086b10a7e 0x10e4124824d0706) (w 0x16c11581f90d46 0x287c4ed85ab0b52 0x283e0a8890f11ea 0x56c0ed8add085d)))))) (q (q (q (q (q (w 0x14943e187150e6a 0x22e4246869f025a 0x117c21c8151141e 0x23d450f89db00b6) (w 0x1494493876c82a3 0x1a4434f812d14ee 0x1236407875a885f 0x5741308a0f8e76)) (q (w 0x1ec437f86fd1262 0x12cc25a8a8f8946 0x2a0c17588e708e2 0x246437386c3153e) (w 0x158c09085610aba 0x1a8c22f84390a4a 0x24344ed85ad0456 0x76c46b8891121e))) (q (q (w 0x11445548a9c95bb 0x1437b86f90f2e 0x18c03581210aa2 0x55c28c851b00ea) (w 0x1cdc3ab87bf02ba 0x1dbc3b9870b0e22 0x19b434b8ab31232 0x3fc34888d71122)) (q (w 0x1abc2504aeb83b6 0x114455489150a12 0x211437b86f90f2e 0x1c4090800511ce) (w 0x8402f807500c6 0x5740ab8551087e 0x1cd43aa8a5f1556 0x1f0c3e287150e16)))) (q (q (q (w 0x23340ed8aeb15ba 0x9241c3834f1142 0x8ac22f842f1172 0x235c44889db0b52) (w 0x1492217c0ff0d22 0x1a7c0968937127a 0x6340f081ba8a13 0xf04259801910e2)) (q (w 0x2114212847108aa 0x1d4038825f11ce 0x1e2c2b2815d1102 0x146c3dd870b0e6e) (w 0x165c2ca843f099a 0xd3c450820711fe 0x142445c824906a6 0x7e422f843903b6))) (q (q (w 0x276c2d585a900b6 0x7fc07f8691121e 0x23d40a888a9085e 0x2a043e2418d943e) (w 0x4b428485250ade 0x23341c388b90d3e 0x23d44ed845f031a 0x54445480ff0d22)) (q (w 0x158c4aa418d943e 0x1ec42b084a2885f 0x48400286fd0dfe 0x5740ab806300d6) (w 0x76c07f87350def 0x23fa49ec54d0aa2 0x2a060ff82070b2e 0x24642048aeb15b9))))) (q (q (q (q (w 0x8ac2b288810ac6 0x142445c82491142 0x117c4ed80ff03b6 0x1c2c49e8a5e9557) (w 0x2aac3e187c50e2a 0x22e412488a11502 0x123c21781db0a12 0x3fc0c686b10a7e)) (q (w 0x117c0a888a90d22 0x276c2d585a90d46 0x224448688f5143e 0xdc4217415191ae) (w 0x10ba0c6c2491172 0x5440c688a106f6 0x14920a8c8f5143e 0x1dd4559418d94a2))) (q (q (w 0x46c1f08ac6927b 0x18063008a4e94a3 0x293e28c8ad102ad 0x293a540cad10a31) (w 0x9345184aab81f2 0x4a40ad4a3183f2 0x22b41bd889895bb 0xdc41b9889a9133)) (q (w 0x2a244aa48999132 0x23041bd889c9137 0x22c2544c2490ac6 0x2bb61b88aeb8ac6) (w 0x2bb4577c5631181 0x1bc4374889b1512 0x2a2621788c09137 0x2bc60a88aed8de2)))) (q (q (q (w 0x297e07f869114bd 0x21f441f854910d1 0x6b403889d709e2 0x57421284230aea) (w 0x1cdc3c587d102ae 0x2a0c4e58a5f0e16 0x924126889d05d6 0x8ac0fc845f0872)) (q (w 0x76c44d89db00b6 0x1bbc47988f101fe 0x29c456c8778835b 0x6b44588699060a) (w 0x1a444ed822b0ac6 0x152443941ad81fe 0xf042788471108e 0x10942ba88e900e2))) (q (q (w 0x1f441758a8302ba 0x1c2c45187370f16 0x220c3dd8249049a 0x14242b285191176) (w 0x6b447b8a9f1226 0x8ac0fc845f0872 0x1ba444d89db00b6 0x6b607f869103b6)) (q (w 0x24440ed87370ded 0x2a622a4c8db112a 0x1bde0ff82070b2e 0x2acc1848561151d) (w 0x1eec28d843f0dee 0xbac2a4870b0ede 0x236c45d82491146 0x8ac54f8911112a)))))))) (q (q (q (q (q (q (q (w 0x1a4437485ab0b52 0x14240d6854d0aa2 0x276c07f889b03b6 0x296a2a4c56308be) (w 0x1d9453b86ff003e 0xb7c38a82830eda 0x47c09483bb077e 0x24bc4e687330eee)) (q (w 0xfb41828a71125a 0x12ca37bc6910d32 0x13540d285070312 0x1ce226aca2f03c2) (w 0x1dbe3c68765903a 0x297e211892d82ae 0x135443e83f3023a 0x23c40688019013a))) (q (q (w 0x1ec42b384a289ab 0x135449886fd0dfe 0x3fc21c8071107e 0x76c468888911de) (w 0x117c54188df05d6 0x62418a83b689ab 0x2b2436484b3051e 0x23ac43e8595144e)) (q (w 0x2aa41f083f303fe 0x1e343ad842304c2 0x1ce439d870d0e1e 0xbac4e584d502ba) (w 0x93444e8a2f1506 0x21a437b88b10492 0x23bc47888f711e6 0x15342a488d11112)))) (q (q (q (w 0x6b42a585530aa2 0x7e422f843901fe 0x16ac2d4805b0456 0x1bbc374889b13b6) (w 0x158c45541ad83b6 0x622a4c8a709ab 0x21ca37bca3b1486 0xe0c37b86fd8ac6)) (q (w 0x1bde02d81f90872 0x6f40df81850295 0x56c038884703c2 0x14943e187150e6a) (w 0x220c451869f025a 0x76c22f85631176 0x94c16582c90aca 0x1bdc37e83d91472))) (q (q (w 0x152402d81f90872 0x226c3748af1035a 0x1bde4ed8a1f02a2 0x1e240ab8a510845) (w 0x1c4c3e046ff8e6a 0x198c540470f8a32 0x2402389c52502ae 0x2b0c0ff821f15ce)) (q (w 0x2b1c1ff828f07ae 0x1c543e187130236 0x93445182eb0dfe 0x244c45d88830492) (w 0x15942848563153e 0x117c37b855301f2 0x15240ed822b03f2 0x226c3748af1035a))))) (q (q (q (q (w 0x1a8c4ed8a1f02a2 0x19344fa85968def 0x199434686db11d6 0x1f5c28c85750cc6) (w 0x1c3438887bb0eb2 0x1e2c3c687910e16 0xbac29f848f0846 0x2b1c44e86b107c2)) (q (w 0x16a411582490706 0x6b42a481db0b56 0x1a8c4ed889b15e2 0x1bdc47986e911ee) (w 0x3e42a981510dde 0x193c2ba464d943e 0x1c2c3c587d10846 0x19c428c86db0f76))) (q (q (w 0x1a641f688530cd2 0x276c115864d1162 0x23dc57881db1136 0x1bbc37b88f30dd2) (w 0x287c07c855302a2 0x982326c82b0eee 0x51400c426183fe 0x23ac45885970446)) (q (w 0x198c334868d0692 0x10fc2b4887d0a32 0x1cdc38587bb0a2e 0x1ddc326811b02ae) (w 0x16c11581f90872 0x15240ed85ab0b52 0x276c44d8af1035a 0x54437b86e911ee)))) (q (q (q (w 0x193650f80f90aa6 0x114437fc68d0a31 0x128c3d686f90f2e 0x12042b3855f09f6) (w 0x57428b85750042 0x1c5439a87b90f9e 0x76c2a980f90c9a 0x276c50f889b15e2)) (q (w 0x1ba447b88ef11a2 0x54437786f711e6 0xce403882608903 0x7040f08199107e) (w 0x2b3408d887d037e 0x1c343bb87590696 0x1e243c683030e2a 0xbac4b782cb0592))) (q (q (w 0xfb444e8253149a 0xf644588a390d32 0x23cc24088691462 0x152437b88f111ee) (w 0x1bbc57881db035a 0x8ac0fc84390dd2 0x287c0a8889b00b6 0x6b6387879282a3)) (q (w 0x1eea130c1f904dd 0x2914137c42512a6 0x19b41a144818782 0x291443943438696) (w 0x23041c388b08697 0x1bde09388788c9b 0x1be614786c91465 0x29b2385c4fd11e5)))))) (q (q (q (q (q (w 0x7e41228393140e 0x94c1878a0c8e1b 0x88c310470f83f2 0xc4c37380190dea) (w 0x188619a833b0d06 0x1c46212876f02b5 0x7e412283c91471 0x1c5620486e68e27)) (q (w 0x6fa39cc0fb02b9 0xd141a483e10236 0x1c2e38589ca8eb3 0x22743b7c5631145) (w 0x20ae0c280ea8faf 0x15d243cc4030dcd 0x1ba42a4489b92ca 0x24c61ca85499152))) (q (q (w 0x1594441495382a2 0x211c06681e51397 0x283652b805f00e6 0x158c54f88e91146) (w 0x25bc18183369463 0x70c0f480a90066 0x1cc41f80cd0192 0x23cc4588a5700be)) (q (w 0x14f4518899f113a 0x93454486e90dde 0x1c3438782850582 0x276c22f822b0de2) (w 0x13ac27184a5095e 0x1a8c358853d08ee 0x16c0fc89430b52 0x3324b7c43902a2)))) (q (q (q (w 0x1cc1ef884503d2 0xb2452b862100be 0x2284142828b0582 0x7e44a1822b04a6) (w 0x75455c4621882a 0x1c4c53d887111fe 0x117c351842f0c42 0x16ac2d4805b0872)) (q (w 0x239c0a889db0b5a 0x28c62b18a9e8c43 0x4f428846218c42 0xea41d6891b0d16) (w 0x29f419a82a5051e 0x188451cc30f049a 0x15244a1896f11ea 0x129425684e309d6))) (q (q (w 0x1ac429e8477095e 0x10e435181f912a6 0x5442d585a900b6 0x22ec1b788a28c43) (w 0x254e374842f0ac6 0x2274460836f1161 0x1c34387824d12a6 0x14f423b84af0de2)) (q (w 0x1a8c31083670d62 0x7e42a489430b52 0x1c3621c815100b6 0x154c0ea89fd1461) (w 0x1c4c53d887111fe 0x16ac22f836f1142 0x10e423b84af13b6 0x14f4473854900b6))))) (q (q (q (q (w 0xd9c358870d11ea 0x5442d486a30c42 0x1c3447a88b9085e 0x12b42a489431472) (w 0x1ac429e8477095e 0x1a8c0fc862106ce 0x16ac2d4805b0872 0x2b6c47a462182a2)) (q (w 0x1f5a386c6c10d8a 0x1bc43748a8906ea 0x22841ba842e8e1f 0x2302387c70f11ea) (w 0x2a7a389c89d06ea 0x12144a1c56309fa 0x2aa454f49538f46 0x1f643ae856312aa))) (q (q (w 0x111c2e684850f52 0x206c0338a5a92df 0x255454f87b114ae 0x3d408285630946) (w 0x145428d854d0aa2 0x1a444a988290f76 0x1ec42e78a308f63 0x1ec648688d71122)) (q (w 0x24288870d0d15 0x184c1478225062a 0x10fc50185930b2e 0x8ac4b788ff0f62) (w 0x16ac21c845f03f2 0x934310831b13b6 0x228447a85a90d46 0x21c06347b18492)))) (q (q (q (w 0x239c4a187b092a7 0x135c25684a511ea 0x1c3c02d843908ee 0x1be23d8c6210492) (w 0x242ca8ac90a22 0x116622c845b0076 0x2437cc5110d15 0x185c1478225062a)) (q (w 0x250e2c985970d92 0x28e654c856311d5 0x219c43784fd12dd 0x158c28e485f90be) (w 0x1a4442f81030aa6 0x217e0398a568a3b 0x267c47988c1107e 0x2a7c4fe88e890cf))) (q (q (w 0x64c0d3854b0ac6 0x5bc0e1851d03be 0x23f442f884090df 0x219c43788e11186) (w 0xf4152829f0192 0xa240b781730012 0x28e428e886682df 0x29ac0b780a5013e)) (q (w 0x13ac27181650fae 0x1ba437886ef0d62 0x1ec425284591286 0x934115845f071a) (w 0x2428881f90636 0x9243878477095a 0x16ac4ed81510c42 0x16c21c86a30b52))))))) (q (q (q (q (q (q (w 0x2106433889c82df 0x29404f8a390a3a 0xd5c345870d051e 0x8ac014803102ea) (w 0x64a018c38d03f2 0xc541aa8357037e 0x67c0d486cb0d16 0x10e40fc8a2f13ce)) (q (w 0x147451c409f80b6 0x254c420809f014b 0x24288816f0062 0x1bbc35884eb09c6) (w 0x11644a186e90de2 0x117c1c687b1094a 0x16c23b84ad0456 0x9344ed81510e1e))) (q (q (w 0x16ac310831b0492 0x7e435184390b52 0x6140c584108063 0x23a44fe8a98813f) (w 0x152c0e18563153e 0x279c04f81a7033e 0x7e411580a5145e 0x1bbc02d843908be)) (q (w 0x2aa20b7c6e90de2 0x23044758a9714aa 0x267c44e88f30e16 0x72c43a418b88be) (w 0x23a20c9ca5713fa 0x295c44f43558ac6 0x2bb41aa8a310326 0x7a42a5817500be)))) (q (q (q (w 0xa2430e80a70daa 0x25d407584110d02 0x5bc51789e7013e 0xc5c1af818b014a) (w 0x250c01889c70032 0x1bbc37886e908b2 0x93418d81f90f62 0x1ac427584ad094a)) (q (w 0x1c3c02d843908ee 0x276c31082490b56 0x16a4351822b08be 0x1ac2018c151071a) (w 0x5441c680a58a7a 0x11da075c6a30b52 0x10e40758031095e 0x2a84457403180b6))) (q (q (w 0x1f643bd87a9145a 0x2aa43ad875d101e 0x5be416875481d7 0x158c44e418b8eee) (w 0xd5e2b188f28327 0xebc0488949018d 0x77443e8869107e 0x116620a81cb03aa)) (q (w 0xbbc41f80910199 0x116622c842305aa 0xbbc43481e9107d 0x70c4e684230782) (w 0x1ddc416878908b2 0x22c418283ed145a 0x13ac27181f90ac6 0x1b5c02d843908ee))))) (q (q (q (q (w 0x2baa22cc22b06ae 0x914377845906d2 0x1166018862102a2 0x324505803508b5) (w 0x1cc075883f11d6 0x1c2c52b85cf00be 0xd5c175856311be 0x138c252843908be)) (q (w 0xb04377837509d6 0x8ac22c82530326 0x276c2d585a903f2 0x10e423b80310c42) (w 0x1bc457740eb80b6 0xfac44140eb81d6 0xda41828a2b0eb2 0x220a22cc8f70d3e))) (q (q (w 0x14944a5811b075e 0x11643be87d90f92 0x23dc45d869f08be 0x1bf40ef8882895f) (w 0x1efc3e48a451296 0xbbc4fb451d9176 0x7940ef88470dfa 0x1df451583eb1106)) (q (w 0x70c28e87d90f22 0x117c1158245095e 0x18841b4815113b6 0x23dc01888bb0d3e) (w 0x228c1608a0c895f 0x23a41b484af04a6 0x255454f88f71176 0x7e411586f10dd2)))) (q (q (q (w 0x18840a889db08be 0x11dc27584e30062 0x3ae075805b0872 0x159408d81bf1105) (w 0x1df43ec87c90a4a 0x23dc34f845f08b2 0x1bf40ef89ca88b3 0xbac22c81c30902)) (q (w 0x2a7c45188f71176 0x2764458445992aa 0x2772257c1c30ac6 0x2744434883f011a) (w 0x27640b681d503ba 0x10e411588b10d22 0xb2c1b386210b56 0xc41cd825304c2))) (q (q (w 0x16a4358805b03f2 0x158c35181510a7a 0xb2422c8193095e 0x16c0fc82530596) (w 0x1ac41b3839b0dd2 0x3ac2d486a30a7a 0x276c0a886210062 0xb2422c8aef0456)) (q (w 0xe6437482530596 0x14f435883670736 0x1a8c0fc822b01d6 0x5444ed85a900b6) (w 0x23d2075c0310c42 0x1a7c47a416d8ac6 0x1e2441687771456 0x220417783eb0846)))))) (q (q (q (q (q (w 0xda40f481df108a 0x63634f818c8327 0x22044908185036d 0x63408d813102ee) (w 0x16c4f3845f0456 0x21120dbc1f90872 0x217c271805f019a 0x6dc473847714ae)) (q (w 0x94c45082cb0592 0x8ac358839b04c2 0x16c21c845f03f2 0x25541b48a9f060a) (w 0x16a44ed815102da 0x188401888b90d46 0x1be20dbc0eb11ea 0x61c07381850dbe))) (q (q (w 0x4c44408975037e 0x12b4275818d0236 0x8ac0db853d08ee 0x16c21c845f03f2) (w 0xda448c83050636 0x276c0a8816d12aa 0xc445c86a30b56 0x6de07588f50c42)) (q (w 0x8ac0db81c30325 0x5b454f89551172 0x544310803101d6 0x154c4d28a448327) (w 0x239c130c4fd036f 0xbac240445990e2 0x14f4358839b1142 0x22e41b48a9f08b2)))) (q (q (q (w 0x25540c9887103aa 0x188401880eb02da 0x1a8c2d489db02a2 0x3ae07685188063) (w 0x1a2a0a8ca470645 0x6320c9c3b50766 0x2744a943b58236 0xeae1d583dc88b3)) (q (w 0x5fa1eec6c510f1 0x120629e839b012e 0x1492257c2e90849 0xd3634f834d146e) (w 0xf1a28ec3950d61 0xa941ef43c7879e 0x108c4b68342879f 0x16ae3af82628b53))) (q (q (w 0x1f7a310c92d0849 0x77c24046cb905a 0x5140c781c08df3 0x5041af418f87fe) (w 0x19cc2c646fd871a 0x283c0ae470b864e 0x1c3603a85cf04ce 0x1422387c4710a7d)) (q (w 0x1d413345098a5a 0x440a447598b9e 0x20744184011802a 0xa1414484108eb7) (w 0x17542be85b48eef 0x1c0a447a98d46 0x285c24547b18012 0xc3c5578ac28f7f))))) (q (q (q (q (w 0x1a34223851a9083 0xf4c48783c690bf 0x219e5408154878f 0x2332437c5e50d61) (w 0x25642924875940e 0xc44113833290f3 0x2aec0aa489f8512 0x20a43f541558912)) (q (w 0x16402d83609243 0x250e2748644925b 0x16c2494c929090d 0x207440549498afa) (w 0x25be3f6865312db 0x26ec1af82c904a9 0x25bc2d146898d12 0x25044a8852492df))) (q (q (w 0x26ee34d84630a56 0x16924e3c9230ca5 0x1f2433987d90fe2 0x272e33785a08f93) (w 0x1a6c29287c90699 0x1f264d0858a869b 0x1fba3adc75b0fd9 0x24843dd47ef901e)) (q (w 0x5bc3f447bb8b4a 0x1fa604689ec82df 0x8ac311845f0b71 0x24642b588809243) (w 0x203c3f149a191ea 0x1a8c2ea86b08fc7 0xcd41d483ce93a3 0x44419d43cf866e)))) (q (q (q (w 0x19644b687a493b3 0x1e9603985010916 0xeda4b6c24d06b9 0xb419d49db830e) (w 0x1b2c3e149e78056 0x118c22385250b1e 0xb0c4c946cb8af2 0x264e02885b48f87)) (q (w 0x122a4fbc6870665 0x1a1c19b49fd8a02 0x1c1e38380049417 0x1042506c25106c1) (w 0x101c4d64a178752 0x28ae1118336935b 0xd82518c2cd06b9 0x291e187891b0592))) (q (q (w 0x246a526c5790b45 0x291c50b4a518d56 0x2ac419b4a179236 0x29ae55f848694b7) (w 0x210a536c6230dcd 0x1a2a421c2eb05d2 0x1e543c94a71875a 0xd6c16581be8f27)) (q (w 0x26b448d4a7b880a 0x2a0e01981a89503 0x2a3e23185790b49 0xcd452389f3142d) (w 0x1aa45404aa1861e 0x2a3e34d8a8e9503 0x2452277c0b109dd 0x1a2a557c84505da))))))))) (q (q (q (q (q (q (q (q (w 0x232443a4ab181be 0x3c003811690eb 0x2ae602b835c9193 0x164a3f6c81d0fd9) (w 0x165240ec61108a6 0x284c3cc4abb8546 0x2572509c4510946 0x22e255fc30f0282)) (q (w 0x23fa566c8810262 0x89a573c8e7088e 0x24ca575c033054e 0x7dc575493389da) (w 0xc660fd831895d7 0x190a23cc43908f1 0x17f432046438bfa 0x15fe21e857e8c83))) (q (q (w 0x144223bc43908ed 0x10dc22e45118876 0x116e21b845a88bb 0x95a129c1f904a5) (w 0x7e412a425783f2 0x19162fe864484ab 0x187a30ec5fb0c39 0x7dc113461f8bf6)) (q (w 0x8960fb8224844f 0x2b1a114c1f70451 0xecc0734ac78d4a 0xece1c08abe81cf) (w 0x250a3e1c1f70f85 0x17cc30645fd8bfa 0x182e2f9860a8c1b 0x8fa11dc1f30475)))) (q (q (q (w 0x7cc11e423f83e6 0x8f6218845083e7 0x11ba228c43308d5 0x10cc236446b8866) (w 0x11be2fa862e88db 0x15ea317c5f50c61 0x7c4107457b8bee 0x7c60f88210841f)) (q (w 0x270a108c36d1249 0x225c4e44631810a 0x250e3488a76924b 0x21024e1c8871521) (w 0x1a9437e48418706 0x11660f484588dfb 0x24e24e4c5bf151d 0xe2c4bf49398d2a))) (q (q (w 0x214e34c885292ff 0x29d253bc3751551 0xdb455b4a758a76 0x29963558a64951f) (w 0x227a2fdc5fb1409 0x14a40db489f851a 0x19ee33d8688836f 0x1cca344c36d125d)) (q (w 0xdd44d7473386e2 0x26be1ba89ea925f 0x27ca3d2c2ed0f49 0x1a6c36549eb948e) (w 0x1c0e38180048d97 0x1237dc6fb0009 0x1c9c06b40058e02 0x35e39480d68e03))))) (q (q (q (q (w 0xa0a393c7610505 0x1d9c14147298ec6 0xe9e3c083a68507 0x128a3b0c7ad0945) (w 0x1ecc25147638f5e 0x1e063da84a28ecf 0x15ea251c7b70945 0x205c33a457b8fba)) (q (w 0x19d640c86748f5b 0x17e23d7c8230bf1 0x20942fc47b3904e 0x1c0641687008bf3) (w 0x1eb21d3c829074d 0x203c39147ad9052 0x1c963ec87248e47 0x35a39ec7d90e79))) (q (q (w 0x207c39340d78f2a 0x1d8640f87608e4f 0x1bea3a3c8210e8d 0x208439446fb9042) (w 0x1d8e41087628e53 0x1d2238cc81b0e31 0x206c3a847499036 0x1e5640d87988ea3)) (q (w 0x1fd23ccc81b0f39 0x2004002479d9036 0xa0e4008282800b 0x1c6a3b3c8010ecd) (w 0x1f343a0471b8f9a 0x1c0e3e687028e83 0x1d323c0c7cd0f01 0x1e1c3a1474d8f0e)))) (q (q (q (w 0x1c763c3871c8e87 0x62255c4ab0031 0x10dc00c443b8876 0x10e621c8018886f) (w 0x6221ec43d0031 0x12c400c44a7894e 0x1e1e46a80188963 0x623dac8bd0031)) (q (w 0x237400c47b791b2 0x6646980188f9b 0x12ca00bc0170965 0x4c259400d801a) (w 0x12ce0fe857e8027 0x10f2073c1fb01cd 0x7d42bd41fd83fa 0x10f6446878683eb))) (q (q (w 0x1eda2bdc8870f69 0x225c3e6457f9126 0x6644580188f0f 0x26ba3daca6506b5) (w 0x173c3d247b78d1e 0x197e2f3865e8f4b 0x1c2a365c5bf0d95 0x4f42bd470b840e)) (q (w 0x263419147cd8286 0xf0443847d9840e 0x296c01682268fbb 0x1f843ec47f5866e) (w 0xd1a3ecc68f132a 0x16d2400c3eb0262 0x205e124880f8d56 0xc0240cc3cf06b9)))))) (q (q (q (q (q (w 0xa7c114481b8586 0x296c1ef8334903f 0xcda362c6830d8a 0x2622410c21b0626) (w 0x111c4744823935a 0x86419b48259202 0x14ec5254827861e 0xdc199482983b6)) (q (w 0x227e44f8311105b 0x22f619d8aeb0351 0x26c2469c4fd0915 0x145a46ac55301f2) (w 0x23760ae88d995a2 0x2a524c6ca7f0915 0x27ce30289af89f6 0x28164af868d0a29))) (q (q (w 0x154c07c81ad0849 0x2304567886905d6 0x1a341dc83d307b2 0x257c28d4a4b91ea) (w 0x8bc11a8a0094cb 0xc4444f833494ff 0x2a4608f8a5c913f 0x2aa627a84fb0945)) (q (w 0x194255bc6050945 0x8cc5264abf8c0a 0x15d44bd865895df 0x2bc618889da92f7) (w 0x109236cc6d90cad 0x17d43294af385d6 0x1cfc4094af58be6 0x1b6640986d895ef)))) (q (q (q (w 0x2be609c80050e61 0x1fe63c087f90c19 0x1c1a57dc56f0a31 0x128a57ec06b00c6) (w 0x196432b86050c56 0xc2c08f83468c57 0x8c4116876b0e0e 0x9a413382090406)) (q (w 0x2c06186834695ff 0x2bf457f4b03823e 0x160c3d64afd9606 0x3c408e81568b07) (w 0x2c16311865695ff 0x2c1e07681ff0671 0xa0e1e282830f05 0x9a21e2c55113e5))) (q (q (w 0x28243b2815d160e 0x157c554862a8f07 0x8cc2d2462b95fa 0x2bf604e80ce93e7) (w 0x122a583c6710689 0xd22584c075088e 0x4c3c34b0b8462 0x1682586c913001a)) (q (w 0x312587c5790c4a 0x15d2588c0ad0142 0x48c0ad4b1389f6 0x4a45484b1580c6) (w 0x2c5e03a815a9523 0x2c6615a82b70db5 0x17cc3b087f70c15 0xacc5838b189637))))) (q (q (q (q (w 0xfd41a24b19856a 0x182e14b860a963b 0xcd258ec30b1639 0x163258fc30f06fa) (w 0x19cc2d24b218bee 0xad415983429647 0x12602485a4964b 0xade15b82b31499)) (q (w 0x2c9e03580fd02b9 0x138626e84e10b41 0x2ca61e983d110e1 0x12258fc3d3163d) (w 0xf4c5334049808e 0x3c452e437d86fa 0x13042c54b2b951a 0x2cbe2048880965b))) (q (q (w 0x10da590c5f31641 0x18c56e4b318076 0x2cce078851895bb 0x2cd6104806b04d1) (w 0x2cde0ae8a0f04d1 0x26fa598c1f71661 0x17dc2c544b7896e 0x1adc36d4b398be6)) (q (w 0x18dc12685b09677 0x3400980188c6f 0x99a59ec8f1002e 0x1b9a59fc42313de) (w 0x27fc2ba4b418cfe 0x1d943c6841e93ff 0x65e25d81969687 0x56a25dc6c10da9)))) (q (q (q (w 0x1a745774b458e7e 0x1cec3d3848a968f 0x2bbc26f85a48917 0x8cc34e85790b82) (w 0x299c420822689bf 0x2c9c52e42278706 0x121a577cb1515fe 0x1ddc1134aff887e)) (q (w 0x16c250bcac7142e 0x1dfc3f94b158cfe 0x159c2af87809693 0x159c2af8a8c9697) (w 0x25e64bc8754969b 0x2c3648980171619 0x2a2a5a7c6990db5 0x283c0ad4a8b8b9e))) (q (q (w 0x46c5a8c267141f 0xc3c1ae891b0456 0x7ec0fb833296a7 0x217642e83d116ab) (w 0xd1a4f9c69d13e5 0x12725abc7891256 0x94a5acc99108ba 0x2d6e2da85af059a)) (q (w 0x2d7624f89910a19 0x2cfa259c5ff0965 0x28244fa45ff8466 0x20b6416833493eb) (w 0x624b6c40512d9 0x1ddc06c835d00ae 0xe0c18786a5142e 0x6405680c4942f))))))) (q (q (q (q (q (q (w 0x2d3251dca3b03c2 0x28ec08b80d114ba 0xf1414f8aeb142e 0x89c4208ac3066a) (w 0x23cc52585cb05d6 0x53437486ef11ee 0x23bc468888904b2 0xc3c46081db11d6)) (q (w 0x17c47a88b10706 0x1c441f806300d6 0x1e0c4c78b52878b 0x23cc52585cb05d6) (w 0x23ac47a83c50dde 0xc3c35288c103b6 0xf1629b88b10706 0x24ac504880d0c55))) (q (q (w 0x108c3c4878d0f1e 0x273c47b869907da 0x274c47985cb05d6 0x23ac47788d11112) (w 0xf161e288c103b6 0xf12315c12510f9 0x139432243c593aa 0x263e0a6853e8f07)) (q (w 0xd124e7c04b08a1 0x285e34e83e9046e 0x1c0c54882390691 0x9f251dc769150a) (w 0xd72525c22b05aa 0x1a7451d4b538482 0x2d7e31185a29477 0xc62d780310b61)))) (q (q (q (w 0xa40544b618d42 0xcd25b1c0cb019a 0xb3c05b4b658222 0x104a05bc1bb0372) (w 0x5fa0dcc40f0516 0x2832207c08d0226 0x203432b44138d56 0x264e0278992941b)) (q (w 0x16c16685ad04a9 0x2d9e043817e8b5b 0x2a525b4c5030cb1 0x5f25b5c2ef0a06) (w 0x2db603e81e5027e 0x15d25b7c6e91141 0x5fa5b8c6571526 0x165a5b9c179009a))) (q (q (w 0x1e5c11e4b759416 0x111c4df479795aa 0x7540db4b778d1a 0x29663468a5896f3) (w 0x5d25bdc6e91145 0x164a5bec10f010e 0x3125bfc5d50afa 0x2e0612980af0582)) (q (w 0x1ea2518c2d11461 0x2ae45634b8384a2 0x272255cc30f0d4a 0x15c12a4b859372) (w 0x17542be8030970f 0xa6c58d4b898d46 0x2e364ac85a49717 0x16fc5c7c4471345))))) (q (q (q (q (w 0x1f5a2dfc68d0af2 0x1d6c36d4b6f96de 0x2e463e4851a8eb7 0x195a53cc3d514f1) (w 0x111c28b4b9385de 0x16f42c64b958a6a 0x150c28c4b978af2 0x2e6e09685249733)) (q (w 0x55a5cec57d0d15 0x154c29b88d991b2 0x27b25cfc0f903a2 0x1cfc0ab49ed8116) (w 0xdc40ed81569743 0x236c37488d69747 0x2e9e4cb8324974b 0xcea5d4c4710b5d))) (q (q (w 0xc925d5c3910436 0xaa41124bad8206 0x261e1cd89868553 0x7122d5c5ab0fcd) (w 0xe5419a41c583ca 0x2ec61c78334975f 0xc14092836d068d 0x7940488174824b)) (q (w 0x5ec0d7817e9767 0x2d5e5ab841e835f 0x7ae1cc81eb02f1 0x4925dac2e90845) (w 0x116c2cb412587ee 0x248c32843f7944e 0x14f44c34bb78b16 0x2ee60e7841e930f)))) (q (q (q (w 0x187a0e3c1c7083d 0x15f42cb4bbb855e 0x2e9e5d3851a977b 0x1ac25dfc3ed068d) (w 0xbac32b4bc18bbe 0x2f1640686549787 0x2e925e3c3e10375 0x26e42d24ba58ac6)) (q (w 0x2e965d288d09793 0x9ea3fac0970fe9 0x7545244bcb8496 0x2f3e1c686b0979b) (w 0x9ea5e8c22b04cd 0x20c0be4bd38492 0x1e4c2124bd58286 0x2f66124836097af))) (q (q (w 0x2f3a5edc3030649 0x2f7629e86a50bca 0x2f7e10d810b066d 0x5ea5f0c09702f9) (w 0x1d4411f47f58fea 0x2f96153822497c7 0xcd238ac6a90e29 0x86c50a4be786fe)) (q (w 0x23c13d4a1586fe 0x3fc49b4be98bc2 0x100e2018af097d7 0x19124b4c0ad12d1) (w 0xc441994af1858e 0xbc417b4bed8436 0xbde355835c85e3 0x16ca052c6a30149)))))) (q (q (q (q (q (w 0x150c2514bef88ee 0x1aac51945438982 0xee01d82249467 0x2fc62ca8593054a) (w 0x16842d282bb0475 0x2fd62be881697e7 0x20ea277c50509dd 0x212a5fbc1dd0396)) (q (w 0x28bc25d484b83b6 0x41438344bb851e 0xea41474bf981ea 0xdc015827497f7) (w 0x2fd62ec8bf497fb 0x1d240998b0b041d 0x2ffe3b48a850e06 0x300616984ed0c85))) (q (q (w 0x2222601c7810bf1 0xec455848898ac6 0x1ba444488949563 0x22565a181569113) (w 0x16925a1c2a117f9 0xff45a9487990f2 0x301e1f086fc980b 0x163a444c8891121)) (q (w 0xac13d4891888e 0x9344a44c098432 0x302e038815c9293 0x116a606c21f1591) (w 0xe445d94c0f899a 0x304e27f85749823 0x16542cb84cd0bf5 0x16cc2718bee982b)))) (q (q (q (w 0x16c4274847697df 0xd7260cc817182f 0xe2c3584c1b862a 0x15445894c1d8d4a) (w 0x2f3e3528bce9627 0x252260fc9630fe1 0xc544ed49498d56 0x308621f8b7e93b7)) (q (w 0x28ca611c45f0939 0x10d40fa4c258d82 0x10d62698bba83eb 0x209a55cc3831571) (w 0x1a8c018482786fe 0x25b6355896c8063 0x2925cec6a31739 0x17cc2a140a58bba))) (q (q (w 0x2eee1c88bde8a87 0x2002587c5bd161d 0x1af436248018d3e 0x2b761b98adc8d8b) (w 0x2faa5cdc69f1735 0x14ac3654bdf86da 0x2fae3488a648d97 0x1fe2584c5cd1611)) (q (w 0x1a3425b47f98be6 0x2c6634c8b18896f 0x2352385c68f0e15 0x19e42db48d583a2) (w 0xc4c5dd45b38b66 0x2d1e2e08b468b6f 0x1b2a587c695161d 0x14e458446cb8d1a))))) (q (q (q (q (w 0x12de25c84b69613 0x2d6225cc53711a9 0x128a46ac49d0072 0x28025ddc54d0aa2) (w 0xad41cf80d30092 0xd2413183270646 0x1dfc3af87751452 0x2224119869d060a)) (q (w 0x98c14a8322856b 0xc143af8775056a 0x25e413142b58466 0x1a742e082b7057e) (w 0x1c0a15bcb470466 0xd24012804901a6 0x1f8449583270b1e 0x1a3c3ab8755132a))) (q (q (w 0x1a742bc8ba5060a 0x222411985c1040e 0xad400e8326804b 0xad65d283050eea) (w 0x163425f864b0c15 0x98c15a87e70b1e 0x1c9c3fb802504ca 0x8cc2e0868f0ed2)) (q (w 0x81c18282b70af2 0x964448b470bea 0x19d215bc4bf1635 0xa5c01282b70d72) (w 0x1f9c2c7858d0c96 0x137c5d2868f056a 0x9941318b470bea 0x15e434e82330b82)))) (q (q (q (w 0x2a14303846e856b 0xade44487ff0bea 0x1452305c20d064d 0x14ac223864b8f7e) (w 0x1c9e44487968d73 0x296428d8bf91775 0x1f323cbc8890d22 0x179c13b47bf8226)) (q (w 0x1ffe54385a28fef 0x25e62bc84630b41 0x1a2a500c12d02b1 0x2202543c6bd0d52) (w 0x215c45c89190766 0xe445b243b39152 0x204123827a9637 0x1a6c231852496cb))) (q (q (w 0x7040ef8190984f 0xc341a44191837e 0xaec3174c29825e 0x2b5439581069857) (w 0xa4c0f841079112 0x2d9e0898b668e57 0x30b62b4856511ed 0x30b443e85631105)) (q (w 0x30be31d85b2985b 0x1b8637086dd0d15 0x41a618c63b0dcd 0x30ce096812f0266) (w 0x30d615982bb0cad 0x1fe261bc7e10e15 0xa5e3288657052e 0x2fea5f3c30f17cd)))))))) (q (q (q (q (q (q (q (w 0x6840d182cf0556 0x4da155c1bb12ea 0x4de1a38345008e 0x163425f86071301) (w 0x11b2167c8890b1e 0x222453f4bfb8f3e 0x2b564448ad494ff 0x1bea002c8890009)) (q (w 0x222438346fb9112 0x29764448a5c8e0f 0x1da2381c8890e05 0x22243b547699112) (w 0x2a164448a848ed7 0x2be2394c8890e51 0x22244c04af99112 0xa0e44482829303))) (q (q (w 0x2caa577c88915dd 0x22245484b2b9112 0x28ee4448a3a9523 0x2ffa5fcc88917f1) (w 0xfcc0e348899112 0x2ffe2f38c1c838f 0x23d461cc6ef11e5 0x204123827c9877)) (q (w 0x177c2f388f8987b 0x1c0c3a981f2987f 0x310e1ba8b6e9883 0x12438187530475) (w 0x24d41b04c4581a6 0xddc07f8a48988f 0x31261c680a49493 0x15f412485d90b61)))) (q (q (q (w 0x23ac103889c9897 0x17bc04b827e989b 0x31463528986989f 0xd82629cbf90945) (w 0x12ec33b86830482 0x90414744bb8daa 0x19dc34186c106c2 0x315e56a871698ab)) (q (w 0x182c1038c5980f6 0x1c0c3a54c5b864e 0x97c00f8c5d841e 0x3fc3488ab318b6) (w 0x7a4048817c84bf 0x2a143a8823a98b7 0x317e27e86568477 0x1eb428c85451805))) (q (q (w 0x15e45c74c0392be 0x1a843518908971f 0x318e38384a298c3 0x13ce27984610909) (w 0x9da632c207064d 0x16c2633c27d005a 0x31a6343867d0bc2 0xabe15782ad0351)) (q (w 0x3172537c1f914dd 0x317619183250046 0x299a09ac6fb0269 0x34c0834c6b86fe) (w 0x15842ae8a8c98db 0x29061208a4098df 0xe2c352835b06be 0xd6c520882298e3))))) (q (q (q (q (w 0x44c1c08a2a9483 0x31d64d686e698e7 0x2eb634883c11759 0x2f6263bc44118c5) (w 0xdcc1e24bd98d56 0x31ee3558c4a98f3 0x9a2028c05108ed 0x1e642364c7d840e)) (q (w 0x19f44164c7f951a 0x5f406c817e9903 0x32161198a289907 0x562643c0ff02b1) (w 0xa740124c898e7e 0xc14642832307ea 0x26e449589950d2a 0x1d5c3f0858d0eaa))) (q (q (w 0x962e08579040e 0x2e1e1ae8b8706bd 0x98a2d5c5ab0b19 0x118c2424c8b804a) (w 0x2fee3838bfa991b 0xee2ca803b0b25 0x642647c10f02e9 0x3246007805900aa)) (q (w 0x3c02b80530321 0x43c08484389927 0x155c5464c9582ee 0x41e52e81070a9e) (w 0x153e1c4814106b5 0x26022abc05908f1 0xc3c1ae4c9787d2 0x326e18983329933)))) (q (q (q (w 0x32761dd83bf0ed5 0x322a4b3c9670839 0x170411982070d1e 0xc1c1848a7e9917) (w 0x1144383879e993f 0xf8408d836488a3 0x315e62b80788f3f 0x328623481330a49)) (q (w 0x2eca651c1db0845 0x25d2652c1090276 0x4fc06381750336 0x2c8c1a2419b815a) (w 0xcca591c77f1372 0x1d41344ca78cfa 0x29fe53f82629953 0x1662655c05b08f1))) (q (q (w 0x2602135c27104d6 0xc7c21242718c52 0x28f40b78a4c995b 0x244c2b188f0995f) (w 0x181454a48f18dd2 0x32c64938c269227 0x243a3a9c7030ea5 0x3fc5f548f191e2)) (q (w 0x2a9c242490f8a72 0x260265ac58b1967 0xc8a65bc6070c0a 0x17fa65cc2070d1e) (w 0x2a4c62f45ff87da 0x824227858e9527 0x32f654881569977 0x196265fc3e71675)))))) (q (q (q (q (q (w 0x1c1a25bc605096e 0x2972660c1210256 0x1c645424cc380d6 0x7cc394874e8e33) (w 0xfc41f38768998b 0x272e4e58938998f 0x323a664c66f0b45 0x4cc52e4c8f8116)) (q (w 0x106458989809997 0xafc2d1441987d2 0x143984ccd8572 0x8c43814005826e) (w 0x333e18b882a8e63 0x29125dac1dd1769 0x80c3b44cd192be 0x114025826699a7))) (q (q (w 0x11a4292446d88da 0x145266accc10e0e 0x1ea596c44b165a 0x112c28a4cd783ae) (w 0x318a66ccbbb0946 0x8cc5a38c290bea 0x3376025826499b7 0x99a66fc6511215)) (q (w 0x17e440a4ce185d6 0x994395826699c7 0x8423f8a128e57 0x2e64292815909ba) (w 0x11fe28c851b097a 0xc825ccc44b15a5 0x335a672c3bf0416 0x20c2bf4cd7808a)))) (q (q (q (w 0x4441c089a899cf 0x11242308c6299d3 0x2f8e5f18a8499d7 0x33b64398ce91175) (w 0xa3a677c2510b69 0xd841fd83fd03f2 0x9a2678c8f106be 0x2162679c01d0046)) (q (w 0xb645424ced99da 0x8041df832085b3 0x176056805c99eb 0x2b64268b1f109d) (w 0x1184231878103e9 0x7d43c08ce283eb 0xb6c54241f588c2 0xb8c16c42db85ca))) (q (q (w 0xefc1dd8a7e85b3 0xf941f78a8485c7 0x146c25e872685cb 0xe8c3d943e58a32) (w 0xe9440a43a38a8a 0xd0420e43a5868a 0x11042328cea87df 0x15160228cdc88c3)) (q (w 0x1494023804104c9 0x12fc32c45458a8a 0x213e0198be48f67 0x1ece55487b30945) (w 0x29fe0fd81f906b9 0x121a5f2c12f0a49 0x15fa66ec46500ce 0x174c2c94ce38286))))) (q (q (q (q (w 0x2c060978b008ba7 0x8c429280450e55 0x1cae3a386fb0266 0x174a3a3c6170449) (w 0x23c414745d38afa 0x1ed647887b4851f 0x197a4f5c8f113d5 0x23c4517465f91e2)) (q (w 0xf2647883c8945f 0x1f0a501c8f11405 0x23c44d647c391e2 0x281e4788a06935b) (w 0x2a02550c8f11541 0x23c44114a8191e2 0x36478800c9047 0x5a009c8f10025))) (q (q (w 0x23c4178401791e2 0xaae47882aa85e3 0x12ea638c8f118e1 0x23c463a44bb91e2) (w 0x29be4788a6e98eb 0x3152520c8f11481 0x2c7416c48f191e2 0x2e9452e8c5704ba)) (q (w 0xe9618583a485b3 0x22ec616814102e9 0xa6c0f84b1d90b2 0x2e94069813483e3) (w 0x7c60f88262826b 0xd6a14dc13b0afd 0xbac32c4c55828e 0x2f8e15c8be299d7)))) (q (q (q (w 0x31d267bc3e90ed1 0x8c41334cf99462 0xe040a087f499f7 0x33f645d8883061e) (w 0x334a67fc0170afd 0x13642424cd38e06 0x254461344d989ba 0x340612083c692a3)) (q (w 0x178c10b86130b31 0x5042048a408bc7 0x16362bc858c9a07 0xf25f9c04917e5) (w 0x17a45ba4d05813a 0x17645de4b758436 0x340098cfe9a0f 0x3174149841c99ff))) (q (q (w 0xefc3b44c5d8646 0x2472685c3bb1a13 0x514120857f0792 0x257453f835d028e) (w 0x343618786a90812 0x284a687c4650a49 0x7dc19b41f583ea 0x15e42c74d1183f6)) (q (w 0x1af43548cf89a27 0x2124081884c99f3 0x28c30e484990c2 0x21860d486d50142) (w 0x46c0b58c230a49 0x1414238891e82d7 0x1a9c2058c309a2b 0x343e0998d0e9863))))))) (q (q (q (q (q (q (w 0x345e0ef81e51071 0x345c42d81e91075 0x216e1df89809077 0x16cc27882d51609) (w 0x9242f0891f18ce 0x345e16a827e960b 0x34364408d0d10e1 0x344452d8cf9140d)) (q (w 0x341a67cc30f17ce 0x26b45a94d198436 0x1aa418783d51386 0xbcc06243d5910e) (w 0x6840d481b3145e 0x50c4c549c3813a 0xbd417d828e9317 0xc941dd8c0285eb))) (q (q (w 0x113c2bc8a5d0612 0xa3a601c95f0a36 0x6a40d180a1030e 0x12b40c84d1b945e) (w 0x86c63541918c86 0x10141ff828e9a3b 0x347e5fa890887ff 0x218250cca190a35)) (q (w 0xcd419d86830436 0x41409a486187b2 0x29064d68a40826b 0x1c1c2c283a31029) (w 0x146c19383250c16 0x16161098c6a8747 0x126a155c1850555 0x113c52e48158992)))) (q (q (q (w 0x338e67188b898d7 0xe8c690c02707c9 0xe8e28d8519064e 0x348e1df820b0645) (w 0x9d25c9c5011725 0xc5c5ec4d25809a 0x30ac1f48a289a4f 0xfec1474c2b8c5e)) (q (w 0x3e44d488729a53 0x347c4124d2b81da 0x347e22f847b08c6 0x205a696c30f17b1) (w 0x34be2f08bd90d0e 0x30a458082b903e5 0x2144056885683e7 0x29c3418976815b))) (q (q (w 0x6a419a88610426 0xbda430c91d0676 0xdf444949778492 0x91c62a437d83ee) (w 0x31561db828e9603 0x5d2698c2f504f9 0xaaa699c081027e 0x1b0414742ab8276)) (q (w 0xff61fe8d289a6b 0x34a6121808104e9 0x1c1a63bc44918ed 0x1b6a69bc0f101fa) (w 0x54155462d8c5a 0x34ee20289aa9a73 0x34f612585d904f5 0x1f844af85791659))))) (q (q (q (q (w 0x2ef610d8bbc9a7f 0x1aac5fa85fd1895 0x124c18a8d309897 0x17b41248d2f17b2) (w 0xffc530828e8bdb 0x7ec5ec888e94c3 0x20661878818911f 0x22160fb8a7d1109)) (q (w 0x296c1e483ff16a5 0x34c618786a5066a 0x256661389591391 0x305e2ef8c170b69) (w 0x30b26a0c5fd0b61 0xf24120835d080e 0xc3c3528d31066a 0x144425686429a63))) (q (q (w 0x253a6a1c68b0dce 0x26b2698c8851a62 0x1aa41ae82750542 0x21cc07c88589a8b) (w 0xcf455089251a8f 0x2ba46a14d4981da 0x1bac51882490966 0x2a044d68c751032)) (q (w 0x8646a486c519f2 0x28543528a7d14b6 0x2ba620a80ed061e 0xc5c37389330321) (w 0x2ecc37582490d06 0x153c4c489ab0512 0x10246818b010282 0x2124352856510ee)))) (q (q (q (w 0x158c6988ae91156 0x163a0c8c0ed110a 0x17f22a7c8ff15ce 0x2f64634835b05a2) (w 0x2462424c2491a5e 0xf24120835d080e 0xc3c4d486a5066a 0x1a2c072843a880f)) (q (w 0x34042bd48778966 0x51c1ff814506ba 0xf444664989861e 0x26a618783351352) (w 0x50c09e8b1f0afd 0x33c455049ab8f9a 0x26aa574c30f14b6 0x21924d5ca7d0432))) (q (q (w 0x26ac05680f91652 0x1a9419a89a915d2 0x3b4442833d061e 0x1bc445440ad8dae) (w 0x233a056c0ad114a 0xf460ca83d107aa 0x2a0407c87cd10a1 0xf1a1eac8cf10ca)) (q (w 0xf441ea87cd980a 0x29f419a8a5b0432 0xf46076830f0d4a 0xf4445286ed1155) (w 0x3b44428191015a 0xffc1e48584815b 0x4f46714191880a 0x29f41e48219148e)))))) (q (q (q (q (q (w 0x4446748b1b110a 0xf46352830f067a 0x6441618d250291 0xc3c1e4824106ba) (w 0x90469a43d58d4a 0x15fc21d835d0d16 0x22960a383ff03fa 0xf52203c885080d)) (q (w 0x18024d5c10d0662 0x10ec1ae868b0482 0x51c1ff878703fa 0x2ae44d68c2c95d3) (w 0x2b0c1098ae90292 0x434352830f1356 0x102453f4ae9822a 0x1a9457488970022))) (q (q (w 0x2b0c1098a808023 0x7e412383c90f0e 0x4540088a4706c2 0xf442b18407021a) (w 0x1a2a1e8c6a5061e 0x11da203c4b30d9a 0x9f42d9870f0926 0x21da366c5df0d62)) (q (w 0x21de120824912e2 0x25c61ac8b4307fd 0x1b140fe843b0d15 0xcf4492813d0286) (w 0xc3c20346c5861e 0x28c407286cd0d4a 0x26b450387c30f0e 0x28541ae88190752)))) (q (q (q (w 0x1b141878a5b066a 0x21dc3528a7d0432 0xc3c19a8a150d4a 0x23a2203ca7d0432) (w 0x177c2f78909171e 0x26b43e1890104fa 0x2ae4123804d0752 0xcd452d81ff080e)) (q (w 0xc3c4428a1514fa 0x57c6a28786880f 0xcc406c830f0226 0x45c4b8814882bf) (w 0x26b20afc0d902be 0x210456187870426 0x1a94187835d02be 0x15dc5af415f81b2))) (q (q (w 0x1ee46a183dd1372 0x154c4dd43dd8a32 0xa3c30083dc8d8b 0x9fc37582a10aa6) (w 0x1a6c36288e70bde 0x6ac48c8d0d120e 0x15fc08987b10056 0x1a941878331140e)) (q (w 0x90411580d90236 0x101c0af83590492 0xf442b180ad082a 0x10ec543857e82bf) (w 0x57c420878703fa 0x158c20380d9061e 0x57e056841507a2 0x3640038143022d))))) (q (q (q (q (w 0x2d5437483de8357 0x57c143828d112e 0x105405684070356 0xf3a0afc56307a2) (w 0x14fa143c335140e 0x1664358827f092e 0x49c4ac428d8bce 0x241c47f888111ce)) (q (w 0x1b7c345435990ae 0x37c48c828d0966 0xf3e352830f0216 0xf761b082470afd) (w 0x17bc48c840906b1 0x44c015827f0bce 0xa8415683cf07ba 0xcc41d48a07051e))) (q (q (w 0x7e4143822b1a5a 0x2b1c3528a4706c2 0x1e1a1acc30f082a 0x12cc520828f1562) (w 0x21045618d1d0426 0x7e4123828706b2 0x34b45638a4706c2 0x1a941e8856302be)) (q (w 0xff20afc30f082a 0x15ac43d43598426 0xf462bd8147079f 0xff455c88a50291) (w 0x84c352830f07a2 0x4444d58ac30022 0x221a008c115021a 0xd642bd43d190ba)))) (q (q (q (w 0xd841e482471586 0xf440088ac7148e 0x1a944d4810d022a 0x460af830f032a) (w 0x296c10c8989079d 0xc3c53e8407066a 0x90443a43598d4a 0x45c420897106ba)) (q (w 0x1efc06c81ab0292 0xd66352830f06b2 0x296c1e383fd16a5 0xf1e352830f1762) (w 0x15fa1e7c30f0f99 0x6ac1e788410de2 0x1a941ac83c701b2 0x29fc2138b5486b3))) (q (w 0xd663528359110e 0x12cc06f8a69051d 0x2b0c68e857b0426 0x34b414388751082) (w 0x91c0fc8a47158e 0xa1e18786a506c2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,28317910084321058956377862563986749229162681122820),(6,119860593524869),(8,30575956032195910462461636211632693300),(9,119860593524871),(11,119860593524883),(12,80273342496854),(18,6024190124117173855499940625031209),(24,130857454854370),(29,71335183677961894102401192),(36,108203214755541699262603271),(40,113263121064073),(46,59847953106111429574983815),(79,76773873955536453938405523),(82,127007083397273),(86,6789226070771495239701),(91,62265583384414002768642182),(107,15975105562108967944211),(115,100067639189659),(117,1531305794707619928),(131,17614157401381870244437316511660556292),(146,93696437024583479422345241),(154,16322454054790491575328774),(155,421996328048354498179238603032272612556818),(168,2352920464969264934159934936088608),(170,17281748995341499459303909360840900616),(175,30575956032195908949774570175760703540),(181,465544829636971239326060838634037904605271),(182,2064511),(183,2941225),(197,2548009),(198,217903743633599948705191215126),(199,842273746303737998),(200,57732960210173972947656861),(201,1108009767241474203),(203,703177750596666467320108105748),(205,4219196807856904024472061639458951),(213,824244503850426503),(214,1445719258235076628),(215,65288783377166663721058440),(219,391857151603376157),(220,1144019871287656606),(226,65289410566464070132859025),(227,96718751334932021088870425),(245,7969862720892540469396),(248,402942841467277458721411719379899694497796),(249,51513548157273643755862782641738768390),(250,20740316599778869641628164038001730407272896828944750114914308),(254,124804368744580),(263,10773348923201055662084),(264,1387141674270367769),(274,810742502202318980),(275,8412562074958963245224),(276,1026919682631049348),(285,262460819745340580137078677510),(286,11953940561512800755716),(287,10847144912193109417990),(297,819750800968704134),(298,1035923583082487942),(299,1035927981531652230),(303,28134709435290878816043794889519273335075110985734),(304,4169360517561298714653),(309,8707894634869595381927),(311,12580972225234800607264),(312,18777597050402363529304283675741339692),(313,6936791021115222950025),(321,32038784983802034472189980),(323,475424592425611873932752896064),(326,609137834401201903230453579928),(327,102266259734690),(331,61146779990769587196180854342714753090),(333,9297875169613139984516),(340,1067452079008948356),(341,544742584684935975686930333843),(343,8744747577974843482260),(346,59488956659663841742907523725196075044),(347,980486596373007170792585642030),(359,32519705027659348935003224510071125509804759826468),(364,231981141862295483620271254846466500397286897097949188),(365,14610330271413866733609),(369,221503179748899273917651246082044149981908098636464132),(370,14610298723676822274079),(376,869296994543542434),(378,1085469776657326242),(379,8523251547150365376678),(396,837769598330101906),(400,11363464596172608667668),(404,16576921686),(417,11437260579666835849238),(421,12544929970198210609205),(422,2109625641027444592703873126547478),(426,139651399213128),(427,16107167856),(428,16809309593883565867960021113968369690838277980180),(429,855785096552431766),(433,1337619672770150432),(446,106115154485411),(465,2531937079850786583787931568639004273142153382754454224902),(466,8377402724800088585502516341825574),(467,126035017979635242799349786),(469,9298023808193998979227),(471,628931575111713238986182017166),(473,9297726496392966553624),(474,373884491442265116450773942310),(482,8412530496426868023321),(484,851279847053607069),(487,609124836972901523919157403810),(490,257284045348261674289032126466384546947218),(498,56494542827987555073916949950638374916),(503,792301272401073634323598729239),(507,76473118411324069437014148),(510,869299743725289634),(511,860288145685758111),(513,77078245219249011094184093),(519,65289410679069454651039877),(521,8523224525002509566087),(524,32154296157678260355164235617031533206875002036268),(535,712768),(538,138554573168781),(539,887298196832829572),(540,896305396087570564),(541,950348591616016516),(542,1026900988382969956),(552,212949263467218831024366600196),(556,7674552683927042113669),(557,112163609419908),(558,125358017388676),(560,262470492369504218070599090194),(565,12027736550504854511622),(566,54172044679000361373051270024059551785),(567,13503584177088541343790),(571,113263121064070),(572,126457663250566),(575,255945842735248666623579901934277183181933299246481428),(576,905316444572688532),(581,84930876147055783683063816),(582,3481897),(593,15053020595190753755202),(595,923326993851793540),(597,932334193106534532),(599,96716463916146682937737233),(600,986377388634980484),(603,1032553218108844285700791181360),(604,522461541803728921),(605,344404972012461013918664546596960299360406),(618,139650057035828),(620,12101532535098526212164),(623,13208332683068297371689),(624,13208400238713586335823),(631,8781582534722819711121),(633,99135754527531525179252804),(644,26296719373020321737285652),(648,14631461010),(654,1108013066178961561),(673,1837528577592639554),(674,56830500705233119050761766377640722439),(676,1474612),(679,881489478710442558681867108388),(683,126457663250583),(703,138548264091780),(705,1032478869355459474338089574450),(706,846777347407716521),(710,107598678076773038438522916),(724,160950945523586523114898718742),(725,19275996696640531701629421660118761508),(726,131404995559591),(729,1071984270166769830),(731,1031423831812808851),(735,3800484191129942917140),(745,1085497268072390852),(753,1085493417432424617),(758,4888632708369844551832503015719062),(764,1819523526945357882),(765,623994324093810174514053849224),(766,1144046262788087982),(767,21103604058719614459712162575398731784),(768,1148555905367113890),(773,762606126775057607192802918405),(774,1639370194458083372),(782,1080994217999302828),(783,1135039063399170220),(784,1785012995462407642489164067422228),(789,711616023815725079),(790,115457101795695841719599151),(791,13503584176538181550126),(792,8523301086745796616327),(795,74357830281905344559374511),(800,1144046262788341934),(801,1080995317645164718),(802,1144046262788145326),(805,287233524580115474450269896712),(806,101710597455926),(815,9298190461721243885704),(816,109961364054040),(826,15938536383718563266610),(829,569516195697485668369336287366),(836,292180447927025258976732454934),(860,287233524912174886024311808008),(861,2892057),(869,3800484190580187103254),(876,130568674500338610961113136),(880,1148549311787319474),(891,6715326459403781218327),(892,7416352313389977116820),(893,1769950938648330244),(894,855784546461016217),(895,1531279404817907732),(896,15237235799160585879571),(897,1823994134176776196),(898,3318039),(899,1842008532686258180),(900,7748447747163028619411),(901,7221300422609028972431230869250068),(902,18777130473263230519975806581998821396),(903,1040450824827363480),(904,1785012995462407642489164067422216),(905,864783493203697717),(906,1148555359906357407),(908,1193512179262144556),(909,3318025),(910,3350793),(913,3481873),(914,3514641),(915,247610980104290664207699984388),(916,1769972931565568044),(917,2409338932062976651926409732367932887999948308714285580292),(919,3252503),(920,122406174453919455710953476),(921,314456417052422382028715196441),(924,693273020434118520414937350149),(926,3514649),(927,3547417),(928,3318043),(929,3350811),(930,3416349),(931,76473302878739515617616004),(932,3252517),(934,3350821),(936,3252519),(937,1328598175166021636),(940,732894658104826098746225115161),(941,13245334269154263154750),(943,3547433),(944,14352044320389790793794),(945,14499618272979467206722),(946,3449113),(947,14794766178158820032578),(948,1819512527466643500),(949,1842030525603495980),(951,139649251729448),(954,3547445),(955,1144019871287582878),(959,3547447),(960,14942340130748496445506),(961,1144046262788169902),(963,1143994578694602878),(969,3547457),(970,3252549),(971,56494340006367398857175951501330653190),(972,3252551),(974,3252585),(975,9076622340864583655447),(978,34156139297190099395354641),(979,3481929),(980,127008962560166),(982,15385134061507276718130),(983,1801509128435875898),(984,86871620378757),(985,67798091991571342582854036646737231920),(986,8523251547150365327510),(987,279804976653788186214161260582),(989,103065280022179525270487078),(993,105015844151461),(996,103065206253218178899132484),(1003,17047027752),(1004,1032473428561865710277509947433),(1006,1134992872366907445),(1008,3416421),(1009,3481957),(1012,65289410679057909577621637),(1014,3449191),(1015,3481959),(1018,4624924240484863793642370216673428),(1019,8449437544858776813732),(1020,32946918338680239438708780),(1023,59489240650539215899052608955766726694),(1024,93694961046367352297766943),(1030,3481969),(1031,8560329705973257527462),(1034,71637415024765417651994760),(1035,8560329705973257527465),(1037,8855301951524280041616),(1038,8892375604550803497161),(1039,1026919682966593668),(1040,8449437547607555735699),(1041,77075810226508334890238102),(1042,1144039663100477509),(1043,824258248953725061),(1044,12987016785231851560985),(1045,63475173286816934754680979),(1046,846777897163571333),(1053,725163654659670032),(1056,103366375415941),(1057,1080943079768596521),(1060,628946084029451144145503854742),(1061,86871619674145),(1063,98967322140813),(1065,93696436785893249061896230),(1069,17614096554156082120668584884350394414),(1071,1531279404549349396),(1072,42041703689753284469790917725640695956),(1075,287229897654830446153943908360),(1079,1108011416911683768),(1084,2393581855892524282402703652732950),(1092,1900382778440186671201445867715959339278727740152667586564),(1095,6789226070776596316262),(1096,107598678058756990325825572),(1098,1785012996067018162277865350152212),(1100,864791195288018969),(1101,1445706063827042336),(1103,8412562077158187901096),(1118,4624934140076169162931527503552660),(1124,85772108734599),(1129,99136086640982995342229512),(1130,70126110225834137407889544),(1132,227807566105550905620778106900),(1134,227807566105550905620778090504),(1144,626473526762809309505936179350),(1159,1878041181351747609),(1161,2292169807269581659542920473477152),(1165,9076653869361651949718),(1166,6936804533563372576901),(1167,69823140833611887920095368),(1168,9076838540031285583911),(1169,3023205),(1170,9371635123209427206198),(1171,3383639),(1172,103669226351078687398985736),(1173,3383607),(1174,9076694401758298259591),(1175,279804976653788186213557207060),(1176,12416393268),(1177,131401304367238),(1178,1071984270166614182),(1179,84628017358724685541613588),(1180,14093884496544566927422),(1181,544759509646406076895413289100),(1182,15975132598552018321433),(1183,93696289450634738238152726),(1184,12544308438262644023316),(1185,1387138925356941337),(1186,3383679),(1187,689133764974657566),(1188,8781695141208258961583),(1189,12617964799721787023391),(1190,139100301541428),(1191,12080627764),(1192,12581143377415884054550),(1193,62870046267194771252543621),(1194,1032256),(1195,2892119),(1196,31133566493744191441780758),(1197,9408668240539762811030),(1198,9408668240540568117398),(1199,3416405),(1200,2892117),(1201,3514721),(1202,2892097),(1203,11400380605617169432624),(1204,571988146213632262875227684999),(1205,3137857),(1206,8523224525002509770911),(1207,2393604140929220610521119093817382),(1209,1112492474403037332),(1210,5866771765253798805646),(1211,8523251547150365376681),(1212,886400735498763035597402202185),(1213,500954135271504611083693451517293977010208),(1214,3023207),(1215,118760746180777),(1216,262470492037476332793191841836),(1217,74355727132375419045724295),(1218,846777897163399315),(1219,135253420482713),(1221,7010591510957722378375),(1222,257519336712197518729844883464),(1223,14564261913),(1224,8560262140434176327816),(1225,9076843046387410083975),(1226,3416373),(1227,2793781),(1228,103065206019002957306298388),(1229,287228687991249170362485997588),(1230,26598877081480082248466452),(1231,119307279974472),(1232,17047715998),(1233,287233524912201908171026235412),(1234,1535778056374452256),(1235,8781695141206178586793),(1238,1148522920622260386),(1239,279807093712962683995903361056),(1240,35062243366094560861356052),(1241,3514709),(1242,26598877040946585889177620),(1243,1044936279962443912),(1244,3383655),(1246,1139531666702352538),(1247,1878064822462644292),(1248,70126220762169645747732615),(1249,2821343744180241810753128682455294829202047109),(1250,72846340749789059542712456),(1251,13171484235866900856880),(1252,13208332683068834390054),(1253,63477898215840277688793395428265082942),(1254,314456417236916848212670988320),(1255,12027664488512367419431),(1256,127008962707640),(1257,1974358),(1258,1581142),(1259,47283094069277),(1260,6936804533563037032601),(1261,75564874335441879613825181),(1262,53198639728292136364343429),(1263,7969822190145161560073),(1264,2793769),(1265,7010478904473088565390),(1266,16913072217),(1267,846777897163235461),(1268,2531625),(1269,609122116668432939773768941716),(1270,65288783422205409042309253),(1271,2629929),(1272,2109531549120834369277268762853408),(1273,108202698242201285109932073),(1274,127245530408389195583528998),(1275,1022420481855627428),(1276,11806488200064675479583),(1277,3449161),(1278,812122821762932697843544236040),(1279,257519336712197518729979101192),(1280,693273021577830176428195479560),(1281,76171182117838041390874820),(1282,1878056576125435972),(1283,1139514621721690274),(1284,3449129),(1285,1022418282630906004),(1286,15680241429891131244592),(1287,89765988985562362099712008),(1288,93091568025198314727579684),(1289,2150183033198643116711202311913476),(1290,1031424932129874068),(1291,93695551342177711003418671),(1292,287233524432505489215082496020),(1293,139648177987608),(1294,139098422173720),(1295,1245208),(1296,4280059004650214948896),(1297,70124486732194071404748933),(1298,9335097462319832735940),(1299,9335097462319832735908),(1300,93696104730989123407880230),(1301,8449437547608159715461),(1302,11437553318590417379366),(1303,1139514621251829917),(1304,9076874545743393079471),(1305,9224412492627606724791),(1306,3514711),(1307,2810167),(1308,1867876),(1309,28317776302989068642133190450579977017154502541316),(1310,732891939054749636707565772838),(1311,732894659137843769623208861734),(1312,77075810226505036154028182),(1313,9334881264245931221125),(1314,186922882736157),(1315,9076626847213997645974),(1316,287221736446443471758726266905),(1317,8560118005450527875111),(1318,108203214782563847118823462),(1319,287229897654938536393492840468),(1320,8523251547150365401238),(1321,3514697),(1322,2695465),(1323,2292130184725032029736488273231880),(1324,1531279404817907785),(1325,828761849185280148),(1326,1787965337157812228),(1327,1785012996066870552296478654775316),(1328,453138648998012049449500778646),(1329,1026930678417629238),(1330,1878064822194044948),(1331,846777897297813668),(1333,287233524432473962368288849928),(1334,1148555360443285615),(1335,1040433780048076967),(1336,9076816013242291151026),(1337,99136086568917154765545480),(1338,12101573059248231096345),(1339,89464680070542517336350758),(1340,8449437548707872874653),(1341,6789226074074929946774),(1342,100617461989524),(1344,77075810226509984157679766),(1345,66497856797758229383905413),(1346,1783483730447679532),(1347,9408979012556504359090),(1348,1572928),(1349,1080989261941514281),(1350,14610298737421724516418),(1351,38386641647448567889256473),(1352,14647012062339038109700),(1353,13023910283276955754544),(1354,279807093712962683996104687648),(1355,99136086627472196929921094),(1356,15301853284),(1357,17114824816),(1358,2089072),(1359,1032304),(1360,5152341163862081262357426180636820),(1361,35062095756106574680268820),(1362,2531609),(1363,2924873),(1364,15053052129185043718210),(1365,287229897654938536393761300502),(1366,11843318661460032618513),(1367,1135039057156775977),(1369,11363446580124630417433),(1370,93696436785892698970439705),(1371,1010193228233142062752431980610),(1372,104465887043719),(1373,8560320698772593418404),(1374,99437395542479395497345032),(1375,111225344864159682825683021),(1376,66497856775238581375606917),(1377,103366375415972),(1378,2292130184725031989195844685602836),(1379,104465887043734),(1380,9335097462319832473764),(1381,841869352861222924866036629524),(1382,1135007172259405847),(1383,105563585519641),(1384,2793753),(1385,1531287650886590532),(1386,1751936540138848260),(1387,8080529675635695730830),(1388,1878064822462644244),(1389,17047715927),(1390,84628054247701536751951879),(1391,15347983836291233349664),(1392,1531287650886197268),(1393,12544920962998284779540),(1394,12544920963000499601496),(1395,138553767559237),(1397,125355601207437),(1398,2072640),(1399,8052809885670516225224695043317785),(1400,1144046262788145329),(1401,96718234826097957221507104),(1402,1657386792460812336),(1403,3023129),(1404,212945636025492529259076435972),(1405,1531287650886230036),(1406,62870636594536924620849285),(1407,99139185693987378546917384),(1408,7010591510957722427527),(1409,93696104730989123407650835),(1410,4103651570837539401708459397597514209157849192),(1411,93696289450634738238152742),(1412,12101519019901194674201),(1413,767558489734897463723628347399),(1414,1144034165945630846),(1415,13208440776058035019846),(1416,435807185773826451725500874887),(1417,1585329197147594784),(1418,9261373541367982907558),(1419,693273021061321334668216442902),(1420,115463853326510728799461423),(1421,6936791021115223023769),(1422,628929156448300163697945788440),(1424,13134604256868827963428),(1425,71952842199210164903807937833893027878),(1426,11437233557518913232918),(1427,84628054252205136379322373),(1429,2150158270771006118223683948429316),(1430,881516070945971054201803571277),(1431,1148556456263868446),(1432,108312969494662),(1433,12544308438262710738963),(1434,732891939054749633958316810245),(1435,17281748935912820717339926705188536328),(1436,13134604256868827963460),(1437,14093884494345342009403),(1438,119860593524822),(1439,2109531549725297279084583350173704),(1440,1148553160883462334),(1442,130869466852459754039721992),(1443,13208364209366676987945),(1444,2941239),(1445,1824027675187576898),(1446,1783495278541242434),(1447,14093884496544365264951),(1448,17281748935912820717348933904443293704),(1450,103366442524835),(1451,2393485284176568275008928950255638),(1452,70126110225834137407783044),(1453,609136625549358428175966994566),(1454,594281344524441472323684532360),(1456,1148548762434330850),(1457,515044718053547161499015979150),(1458,70124486763719268796407943),(1459,65288783476248604302254213),(1460,13577312604388730470417),(1461,279807093712962683995097923601),(1462,7969822189595405721735),(1463,1376296),(1464,279807698175872491310692040736),(1465,7969822190145161560199),(1466,69218419646861845674139796),(1467,1878056576125435977),(1468,391857152408854557),(1469,139099496235048),(1470,55616491367525793297211525),(1471,129757876101316),(1472,3691814546196360548097185681571974),(1473,1040457421293019271),(1474,15237474531176885067814),(1475,609136019573626447386241253544),(1476,15973802213),(1477,33853944744784538091667493),(1478,103669742931986839857840166),(1479,287233524986002395265082097684),(1480,287234733948715503540240941076),(1481,111225344864159680946511889),(1482,1531279404817784852),(1483,107598678099293235598630948),(1484,1531287651759095885),(1485,12617969311017995788313),(1486,1126026915805282482),(1487,306275562933133334),(1488,130869466852459754039722004),(1489,84628054292745229137264660),(1490,67),(1491,287228687991267186410464362516),(1492,74357719601440902302261449),(1493,8449455562006065258644),(1494,11363487114170745634845),(1495,846776247694598292),(1497,55616823417926319323906193),(1498,11806208975238511009809),(1499,2353039321721917269672125079879748),(1500,96716463925156082222342169),(1501,1837526928325197890),(1502,8560329707622390735017),(1503,767561212105432901075004178454),(1504,1108012516423172265),(1505,111225344864159681416273961),(1506,15680241429891399680048),(1507,720663361889681471),(1508,124825944775242850415198246),(1509,70126220762165797121491079),(1510,2352920464969264934159934936031252),(1511,127557845835929),(1512,89466672332408328712167432),(1513,70126220762173494038659208),(1514,65289410679070554162667655),(1515,15975173134797358104608),(1516,8523224525002509721750),(1517,93093892567155380354195476),(1518,125907571761305),(1519,10330568524685056933913),(1520,65289410679062857581273238),(1521,262474118261451783078127394822),(1522,103367511405016790554042387),(1523,846777347407683732),(1524,69822882502617717389164677),(1525,1878049427688955924),(1526,8449455565305607004329),(1527,589329584920792349826102902918),(1528,71335183677961894706446504),(1529,59488916131983744046680402108340305943),(1530,1040457421293019305),(1531,86871082803233),(1532,1842008535035191302),(1533,252563344724350999821138575364),(1534,6789194545579406041221),(1535,125908578394281),(1536,131957436235919),(1537,1405450551820092371050759842112453204520074182730862651961127014137862),(1539,824256599015235647),(1540,70124486754712069675851909),(1541,693273020434064477219409002513),(1542,9335097462319832539309),(1543,130305551278212),(1544,54710129053215347442876561),(1545,12986922207440653254673),(1546,5111761501465225093715592209531016),(1547,74357461319985226348544134),(1548,4990047236500344252625270697410694),(1549,9076653871010986516646),(1550,127557845835945),(1551,2941281),(1552,129757876101189),(1553,8560262138234817019975),(1554,9335092957069864034487),(1555,12618036865563303157782),(1556,93696104843579114092019731),(1557,498224895312966373461292252379429548253237),(1558,2080926),(1559,9408884439712303276198),(1560,1148555359436529823),(1561,215421516141055859897210675204),(1562,13577312602188096593959),(1563,8458527408431780868292013197697044),(1564,16979460182),(1565,917590),(1566,70124486763723117422649479),(1567,128104446869604),(1568,252559716987521837668862312452),(1569,92363339276341),(1570,32702415020820246538968495897277609186466591842308),(1571,609138438975003848568770707606),(1572,127007083389081),(1573,76775645023141753464930473),(1574,1026913079789002789),(1575,7416419876731041906841),(1576,110513200898201),(1577,262470492037476332792856092678),(1578,619027450555899340452879679642),(1579,178283313818643190094904737796),(1580,178283314408939000453610389508),(1581,65288783422203759506407569),(1582,239480563460393099428661136892216743034526909128130566),(1583,13577312605488242303024),(1584,16576921702),(1585,262470492037476332790507159556),(1586,762606126775057607192803090452),(1587,8560118009301034123397),(1589,14647169696025328893958),(1590,163423802254450953630540414980),(1591,1783483732394082370),(1592,7010587001310781128854),(1593,8449433044008532385925),(1594,77078245480485827162505378),(1595,262470492037462823644113813510),(1596,8412530496426800914457),(1597,1071983720276615337),(1598,732891939054749636707565772808),(1599,2150187984958800258232302042628102),(1600,1112492474403037317),(1601,7969822190145161552008),(1602,767558491468922935149192454185),(1603,84628054252211732979302408),(1604,130869466852455905547681800),(1605,314467903544836201234215338025),(1606,812120101642945084477869203524),(1607,55616823422432118175875205),(1608,65893799828924820876370055),(1609,65893467769506650234495111),(1610,4381493223491795752567348965474438),(1611,17614096554156082120668585983862038572),(1612,9076653869361651949734),(1613,846777897163456659),(1614,15089914069593136472110),(1615,2150190453584401461496005454520324),(1616,103367511472571335861264391),(1617,11806208975238511067161),(1618,55616823417928518548480145),(1619,1112492474403037348),(1620,732891938021731965830582009881),(1621,126457663250599),(1622,792301272253486167086011252757),(1623,19608344260406572546786495825784938534),(1624,15237474524030059487254),(1625,107900466719733738002497604),(1626,19275996696640531701773554442528407620),(1627,2292182188181463838263381710028846),(1628,93091014622876103306788905),(1629,107598678058756990325563397),(1630,65968618583412868917103752189239787524),(1631,14093884494345342033979),(1632,15089828501747556081668),(1633,119988322751631005075972102),(1634,262474118076930293647676858374),(1635,14905541226988472623148),(1636,108203399286036679835312166),(1637,119989097627488584571437060),(1638,108203214755541699262930991),(1639,63475357754257671850197139),(1640,229254080405533),(1641,17614319630945720442027993338986151940),(1642,67963718160773255231715753920238338052),(1643,5354734420190529641733038620614660),(1644,8276064952579355525038328714477634),(1645,2194765594839553207262495396354352888779693438820270784516),(1646,812120101089538250969568321543),(1647,111230030337156604477898832),(1648,732894659248564768110910160904),(1649,9297848146915528572982),(1650,93091014645394101443600404),(1651,9298064320797154025604),(1652,1139511323186667673),(1653,111225344855152482161532969),(1654,76776124413251055037677592),(1655,74357498236005667501957255),(1656,74356059178275094828253334),(1657,89464347826477860678443013),(1658,93089686439286747905204244),(1659,122105418783589787358388268),(1661,732891937394538163724829655047),(1662,42207613790411563717682934807806787614),(1663,138553096519884),(1666,59243416400319521383055493),(1667,1040457421158686884),(1668,122105418783588687846744110),(1669,14905446628856040955950),(1671,103367511405016790755368967),(1672,101167217795220),(1673,107598678058758090038738980),(1674,69823103940122639177228424),(1675,8560118005452407636017),(1676,1040457421158785193),(1677,5131994375935408803559223275454609),(1678,1031427681043259561),(1679,628928854548787547234030379077),(1680,462803294846874051165638541636100983767046),(1681,762606126775098141238918266925),(1683,8523224525001905586323),(1684,55617081744409742328144007),(1685,628950011304289882315237302293),(1689,55616823422433217687486599),(1691,1842008533156143110),(1692,66496823753066854348914835),(1693,6789226074075533926550),(1694,69823915520285844989608071),(1695,126034796807881184953172045),(1696,5152341178370962201361576002699430),(1699,1144000077460652053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c1e7858519e1 0x1a941ac836103f2 0x2b4187815f0022 0x2b660081bc8023) (w 0x440afc563129d 0x17b4028827c8023 0x17f4274828f05f6 0x24d440b86b105a2)) (q (w 0xc54343835b0bbe 0x24d2143c6a506c2 0x14f45f042fb8dc6 0x46294801086b3) (w 0x34741ea83d91125 0x11e424d43c78436 0xc0430f84a50a0e 0x9fc1358a070542))) (q (q (w 0x23c01c82410492 0x6ac08b800b1812 0x58c1e386470a7e 0x347435880d9153e) (w 0x2a642f38a150436 0x5c414641ab8d4a 0xf7c15082ad04fe 0x1ac41d48a070792)) (q (w 0x179c50a821b1a3a 0x291c1b081f91532 0x1a9418781ab158e 0xf3c68e8a988357) (w 0x1a942b181ab06fa 0x85c564426b8d1a 0xdf637484d4851b 0xe2c008826b02bd)))) (q (q (q (w 0xc34635851a8023 0x15e423487ad1a6e 0x1804201426b92be 0x18ec58a43c7851e) (w 0x91435385e11862 0x146c5688936879f 0xf560ee8c1287a3 0x26921eecb8d1735)) (q (w 0x1082201ca5909fa 0x18143c9898107c6 0x15d454a87db0c0e 0x2962203c50305de) (w 0x28d423f442792a2 0x1de43be895f0e7a 0x135603f8b108967 0xa3a2b5c3d913b1))) (q (q (w 0x132c22d457b9592 0x16162f08bca8997 0x281c5f689f70af5 0x15ee13d827f0582) (w 0x17b610d80970bd2 0x22e2362c12f18ed 0x18ec5b046cd8022 0xbcc13e46df8bbe)) (q (w 0x128c65087068f7f 0x15fa3e6c69f0ac2 0x30ca40cc08b0102 0x146c2c78c270046) (w 0x1e844af87e1124e 0x15e423184850f46 0x282c36f83c88047 0xc4458d485d8676))))) (q (q (q (q (w 0x32ca43ac3c9051e 0x15dc617854f08be 0x84c43a86df048a 0x241c2ef885d03fe) (w 0x1bac48a84fd0046 0x65408885631232 0x2b9c4738893174a 0x7544aa454f8b02)) (q (w 0x246437589150806 0x153c43885530ac6 0x27fa2a7c6cd11ce 0x1bcc30f485d83ba) (w 0xc4415684cd07be 0x282c19b85970b2a 0x1bce10d85e71756 0xcea43bcc0f0b29))) (q (q (w 0x197a43dc1110792 0x1ee44dc85a50aee 0x241c23185530a32 0x3b4089857f1a7a) (w 0xb0443d88710de6 0x206413f827b0456 0x1a7c2f3821b0b6e 0x22e444988e711fe)) (q (w 0x31ba2a7c0110a9e 0x1124097888594ba 0x28d428b8c270882 0x16943f587f112be) (w 0xfc69e890708c6 0x154c07681130afe 0xb0443d88710de6 0x206413f827b0456)))) (q (q (q (w 0x23fc2f3821b0b6e 0x1a3445c889311ce 0x2e942a786630cce 0x1174250454f8022) (w 0x235402d82568cc7 0x313c13d83370582 0x19f429e80970bde 0x198a379c9870d46)) (q (w 0x198e5ac84a509c6 0x221e4c386a115b5 0x754201454f8a9e 0x21b446288a58aa6) (w 0x229445b486d920a 0x22b64578863115a 0x154c462c6e910e5 0x192427b8b8a920b))) (q (q (w 0x12142c7858b0aba 0x1e9c3f1856112f2 0x29643dc87bd1372 0x21b42bc8463120a) (w 0x241634f868d088e 0x24144a7c6e911d1 0x17ac2ef8563115a 0xcec1e9856b174a)) (q (w 0x9ec0408c1692a3 0x24144744971848a 0x22b437489710ac6 0xf4c33e89510dde) (w 0xcec5058337140e 0x25462b58ba51a22 0x19244c4c6e9122d 0x118c4bc858b090a)))))) (q (q (q (q (q (w 0x1e9c3f1886d0af2 0x146c3dc87bd1372 0x253c34f868d088e 0x92c3c3458b81da) (w 0x14740b886e904f6 0x1bc4456858b0bbe 0x44c085856b0dde 0x241417a8d288b17)) (q (w 0x22ec1e983cb140e 0x329c4748787112e 0x158c2c586a10d46 0x2e944a8810b0226) (w 0x1574362458b8ad6 0x118c2b08c27090a 0x23e2436c69f1a1e 0x27ec4368c3f12e2))) (q (q (w 0x15d43e787d3124e 0x23f42a981d509fa 0x281c33e88c30dde 0xcec505833707a6) (w 0x15ac435888d11c2 0x24163c98812911b 0x23e661f8bcb11f1 0x1f4c49389fb10d9)) (q (w 0x13f40ea85750f9e 0x1bbc37888fd1186 0x23e42b5886b0aa6 0x42c089843d0102) (w 0x162c47088b3111a 0x2a9c54b443d974a 0x1a342bc84630b1e 0xb1c040827c8b17)))) (q (q (q (w 0x91434385b1182e 0x1f4e1ec88751636 0x22d42ef86f1115a 0x298c45b84fd0b16) (w 0x24222c5c6ef115e 0x41a43ac5630dd2 0x121c52c84d9003a 0x4cc3f28a531366)) (q (w 0x2e3c365858f025e 0x111c346857908c6 0x5345d28875003b 0x253a083c1ff0a9e) (w 0x162c08384d98ac6 0x10f40fb81ff0426 0x1f4a083c0110a9e 0x162e2ef821303ee))) (q (q (w 0x29623e9c2c704f9 0x229443947e592c2 0x158c4aa8a9f10eb 0xd542c586e9111b) (w 0x153c21e81070dd2 0x31144e441078022 0x163c08087df1372 0x218c2bc8b8f0d96)) (q (w 0x111c3468ba5116a 0x742b18c608b17 0x445d282590b16 0x1a8c34981ff029a) (w 0x25cc50382b107b2 0x1a841aa81f70a9e 0x442a7843d020e 0x41e2b18908803b))))) (q (q (q (q (w 0x444374888d06a9 0x240200ec54f003a 0xd5637481f78ac6 0x165200ec54f003a) (w 0x10f619d8a0b0da2 0x15ee10d89b70af5 0x22c04081fd07ed 0x179c10d85b70af6)) (q (w 0x25ea00ec54f003a 0x128440687d109e2 0x146421f87bd12be 0x21cc2bc85531346) (w 0x1a342b18909153e 0x44419881c303ee 0x1fd40be82d501da 0x11e402d805904fa))) (q (q (w 0x7fc10c8b590cc6 0x19f4350857b0de6 0x25c29e80a50cee 0x153c00e85ef130e) (w 0x2e4200ec5290022 0x12e401141f78d1a 0x215c483891509fa 0x239c198c68d088e)) (q (w 0x177c47f8ba51172 0x4429f86b10bd6 0x118c5cd43f7803a 0x249c45c8857120e) (w 0x1a8c223851b0f72 0xcdc07688e70d1a 0xfdc00e80110cfa 0x34dc25143f791fe)))) (q (q (q (w 0x12e0258bfa8973 0x2e6a2a7c779068d 0x28d40ab815919ae 0x162e1b8812d0e7a) (w 0x1b2a2c7cc890f95 0x22e442b8907025a 0x22e233bc6a303fe 0x1ac42f585df0662)) (q (w 0xfdc0088ba50cee 0x23fc473801d0a7e 0xfde2b188ba8663 0x1a8c5e046778dd2) (w 0x34dc26d8bba8d97 0x1fbc28d848512f2 0x1f1c11c895f0f4e 0x2e6c21389590f8a))) (q (q (w 0x41c2318a1b025a 0x1a7c29f86e90d96 0x445d284470cee 0x13643468331003a) (w 0x41e19883550662 0x165c2ca8039181d 0x19e433e83370663 0xd5429f86b086ab)) (q (w 0x7408385e70436 0x11a411c834c820f 0x109e5a48a4c869b 0x215a26dc0850b09) (w 0x117448f4585803a 0xb1c5788783094a 0x92c31884730b66 0x28742c24677810a))))))) (q (q (q (q (q (q (w 0x84c1474585803a 0x218e19a833b0622 0x1df4581488d8792 0x162e1b887070b16) (w 0x1f3226ac2f909a9 0x8e45c647cd924e 0x2cac456ccd508d2 0x3f4078869f1776)) (q (w 0x6f2457c54d0aa2 0xbcc05780c5033a 0x101c422809503c2 0x1b9a0cec2b10772) (w 0x1a0c04282430fa6 0x24744c283350afe 0x22042ae840b033a 0x15e42b088af0aca))) (q (q (w 0x3e4438888d03b6 0x2f5a0cec0ed1a22 0x9f41dc87cb05aa 0x117c24983351736) (w 0x91436f8c2f0d0e 0x1ac448a819d120e 0x21c435086eb111a 0x3e468888ff1232)) (q (w 0xdc42f78ba501da 0x41c2b181db0d9a 0x4342bf419d8b0a 0xf3c01f888d022a) (w 0x224c23d890718fe 0x162c1f185f8880f 0x1c74203846904d6 0x113c4388a8d0f02)))) (q (q (q (w 0xf442a985511776 0x2464440868d149e 0x15842ae873711fe 0x6745d185090aca) (w 0x2e9412c837103b6 0x1a7c083856308f6 0x6762c286cd025a 0x2462135c45f1735)) (q (w 0x674203c8cd0dda 0x1814637419d8ac6 0x15844238bbb16d6 0x2a7c69b8a5d05e6) (w 0x90c01f808504fa 0x24744c2888d0f0e 0x3c407e887307b2 0x225c48080ed01f2))) (q (q (w 0x102e0ed85ef0dd2 0xc3438083e30301 0x1e1c01f8a5d0b16 0x1c741ec891d130a) (w 0x2eec4398c6f0e86 0x1cd42a98551089e 0xf442ae85650ac2 0x76c2058ba3149e)) (q (w 0x1a3434f812d06e2 0x9642b189011176 0x10bc374847b174a 0x41c0088585033a) (w 0x102e24b865e833b 0x1ac410d8b751416 0x102c5de45858bde 0x168a205c5ef0afa))))) (q (q (q (q (w 0x16122c5c629046e 0x161610d83370cfa 0x2141f08b410cbd 0x188c2cf857f0686) (w 0x21c414b810d022a 0x1a842c085530ada 0x126c04a88448b3f 0x15d421f84f10a06)) (q (w 0x2c4c483859f11b2 0x1bac35889150816 0x24ac40687db0d42 0x24642b0855d08be) (w 0x142439a873b0e7e 0x4b41b88ba30ac6 0x2e9442b81db1172 0x16162c280ed0bde))) (q (q (w 0x1614203c563080d 0x674083801d0022 0x2dd441084368b0b 0x434439459f9a22) (w 0x220a366c5630f0e 0x15942b18895178e 0xee41fb812d06e2 0xc4c06d80d90666)) (q (w 0x1b340ca811703de 0x36e076841503b6 0x233c3c383d31935 0x286c2cf80db0ac6) (w 0x1ba4042808f012a 0x67410d85850af6 0x7400881070bde 0x19142d740118a52)))) (q (q (q (w 0x1a8c60b8477048a 0x41e3e48514803b 0x22b20cec9050845 0x22a20f7c69f0af2) (w 0x13cc5dd45858022 0x441be85848d9b 0x8428d40118726 0x1b7e16f84228b0b)) (q (w 0x1a7c68784651251 0x122e245815a8e03 0x57a135c92704d5 0x154c55540118022) (w 0x1f26106899c82bf 0x220414dc13f0535 0x16c423886449043 0x22b6124881712da))) (q (q (w 0x127425084e308f1 0x22ce1248286915f 0x15fa45bccc10945 0xe6c42b48cf80b2) (w 0x85c24b89c491f3 0x11542cc45e38bc6 0x9e248fc5e9043a 0x3172494c2171576)) (q (w 0x11fa4a8c7930eea 0x1dcc493873d1366 0x92460b447f8eda 0x2586352857d12b3) (w 0x31c24b8c7750ce9 0x27b42bf497987fe 0x115433c8596934b 0x4ec3c349a9843a)))))) (q (q (q (q (q (w 0xd2426e804a9357 0x22cc484404b8a4a 0x26ee34b869b112e 0xd6a3ddc22b0f75) (w 0x9245ec82fb85f6 0x27665528156938b 0x239a4ffc92d0871 0x15944404a15930e)) (q (w 0x271251ac141143b 0x159409a4a638bbe 0x26e428d85250092 0x1e8c3d0895f124e) (w 0x111c27e8463152e 0x2854024c5790d22 0x2a7451a8a63120e 0x4419e86a515b6))) (q (q (w 0x28561cd814d11fe 0x119438080430319 0x29fe082888494d3 0x325a553c55101ea) (w 0x1e9c1a384f307c6 0x1f043de820b0efe 0x1534553851b133a 0x111c53486910aa2)) (q (w 0x1da555c369060a 0x6c1f183e90e32 0x1dd42bf83471a46 0x77409f813b0efe) (w 0x100c32588810f82 0x29a4555856514b2 0x1a4412c844709fa 0xc141b4814d11ae)))) (q (q (q (w 0x287238cc11b0022 0x43c4674a698df2 0x17bc53480d911aa 0x2eb2534c0970a7a) (w 0xc141b48a45132e 0x1c6453488e69563 0x22e4558887111fe 0x29fc00847198022)) (q (w 0x1b32534c55111ae 0x1ef410687a70e0e 0x4cc534851b133a 0x235c3488aab025e) (w 0x83622380111172 0x117c48389690afd 0x2114242886d194a 0x17c49387a7191e))) (q (q (w 0x1ef40e181dd1102 0x100c2b2864b0f72 0x111c27e820d14b2 0x2ac443888d70d22) (w 0x2872106c0111172 0x25c0be86cd83be 0x1c6410688e70a7a 0x2b6c54e8ab110e2)) (q (w 0x23fc0088a151172 0x261c60b420d8736 0x8544d682f70d0e 0x4f440c8ce317a6) (w 0x177c12489c50286 0x1a7c48c89071172 0x83434986970d36 0x300a106c8930736))))) (q (q (q (q (w 0x23c582890708d2 0x10fc573845f0afe 0x146c2928145028e 0x249c4068881153e) (w 0x1584546899512be 0x1cd439d85650ac6 0x293c0ab85510e6e 0xddc47f88d70236)) (q (w 0x4434880ff0aba 0xe2c106885703b6 0x33045d087f28d27 0x15fc311801b149a) (w 0x8ac34183170dce 0x10244ad895d1602 0x15942b088811776 0xddc00880ff11ae))) (q (q (w 0x169238cc1db0022 0x26e44ad822b0a42 0x146409387b91102 0x241c2bc8719149e) (w 0xe2c3498adb14c6 0x3fc47f86910d4a 0x215c0ed801106ee 0x33944c04127841a)) (q (w 0x13741f183e9132a 0x1a245278737097a 0x4b45ef83d10a12 0x23fc46b81271172) (w 0x1a4407f855d06ee 0x83442b81db0022 0xb545b48844824f 0x2b9c5e98277012a)))) (q (q (q (w 0x2acc28d81ff0b12 0x1cec4ca895f101a 0x271408d81570e6e 0x22e42ef82490716) (w 0x1a7c48c8a9f120e 0x49c33686970d36 0x215c07f837703b6 0x4434888ff041a)) (q (w 0x8362f18978824f 0x10fc1b087bb0a35 0x16542cc86870aee 0x1a4e0ef8c8e8bc7) (w 0x10dc266808b0bf5 0x1a1c18b85970b2a 0xb0412b443796ca 0x280a38cc27f04f6))) (q (q (w 0x4fc09d8b31094e 0x6142888b9c8f77 0x77c0dd80e70312 0x2716115834892d3) (w 0x85c21b895d1439 0x179c56d86eb1482 0x49c51a838b1126 0x5140a3857e886f)) (q (w 0x284c440801b142b 0x146c46b85610aca 0x55c2a8873712be 0x1604348811b149e) (w 0x8344d04a3581fe 0xe2c44984150dea 0x15fa106c5e7183a 0x1a1c18b859708aa)))))))) (q (q (q (q (q (q (q (w 0x85c204895d1602 0x83450e88931482 0x76c23d855d146a 0x10dc42b853f06ee) (w 0x179c008838b183a 0x874410420d824e 0x8ac3bf827b1002 0x118c613818d0f96)) (q (w 0x1eec50e44378236 0x241c2be8c15043a 0x1ac44738169086e 0x246435086eb130e) (w 0xda444985e70ac6 0x145221bc39b060a 0x1c023ddcc771776 0x144c0ba8a6900be))) (q (q (w 0x21c40ef80ed01ea 0x2602380c0111562 0xc941f183bf0ac2 0x8dc3bf8775068e) (w 0x1a7c613818d0f96 0x2086231830506d2 0x268649387a710d9 0x285a51ac76d0ee2)) (q (w 0x21b44c087ab0efe 0x1124444486d8ac2 0x1dfc4af8a170a36 0xeec43687cb0f8a) (w 0xc94193812f077e 0x15442a687011042 0xc141b4869f0d22 0x235c27e8a350022)))) (q (q (q (w 0x17c42e88448e03 0x1ef242ec1751766 0x2172436c7b91342 0x1a440ef870101d6) (w 0x118c0088ab110e2 0x1c0646b84fd10da 0x2b6c36e86e312d1 0x2ac4438831b1712)) (q (w 0x15944408127086e 0x1b76008820d1172 0x241c2b18701153d 0x16042b288810dba) (w 0x83445c84370736 0x239a21bc011024e 0x7d221bc437110e 0x250c1f18551004e))) (q (q (w 0x1a2452785610e6a 0x14242ae856308fe 0x76c0968bdf07a2 0xc1421b885701fe) (w 0x83445c869f06d2 0x1a44093858111ae 0x195a093c5290022 0x1ac20fac4f105aa)) (q (w 0x49c217420d8bce 0x10de2818574824f 0x10a460d447f83b2 0x1a445d3442985e2) (w 0x1b7652e82e48caf 0x2562202c40506c9 0x152c56c47018d4a 0x26ec0a0885890bb))))) (q (q (q (q (w 0x22d234bc38b0d2e 0x2002443c69b0d3e 0x1f0a400c94b146e 0x1d4463747c38802) (w 0x205c249827c916b 0x119c631494b8492 0xb441ad495988d2 0x25a61248c7b1896)) (q (w 0xa32244c0430911 0x12ee36a84bb0cfe 0xc9c1f280270a35 0x9e348899512be) (w 0xeec1a68bf90649 0x128c3b387af07c6 0x1a444ca8d3f0f5a 0x15e40088369060a))) (q (q (w 0x14542fc8582869b 0x15bc1dd87810cb2 0x108c20e84b70ae6 0x20343c4895f0d22) (w 0xc141a3877b1256 0x2e644c043e586d2 0x348c1f283e307d2 0xc14348899512be)) (q (w 0xd342a743e586d2 0xd360088369060a 0x265469f8c0318dd 0x12de2b080110d22) (w 0x153e0ee82ef0845 0xc2c1c5511425 0x257c013851b0a32 0x2a9c28a47678d22)))) (q (q (q (w 0x15742b0869118ee 0x1e9c24447ad81ea 0x343c23287c7031a 0x20346158b928913) (w 0x1ef443680770efe 0x201438b864b0f82 0x2b5463b8aa70f5a 0x1a4412c848917f2)) (q (w 0x15742b084fd060a 0x1de008810501ea 0x4bc2908c771431 0xefc107464b8266) (w 0x194238bc325064e 0x15e43bc88091856 0x18142258107140a 0x20145dd8aa90946))) (q (q (w 0x113c3e441078d22 0x1ef440686588f5b 0x2a1428a860905ce 0x29745dd8aa90946) (w 0x41407a869117f2 0x1f4420c83468f5f 0x257c1df83bb0efe 0x1a4428d86570f82)) (q (w 0x42c14419860a 0x30d41dd87ae8b07 0x2aa4182834512a2 0x1ef440687c10efe) (w 0x2fe45dd86910a2a 0xf8c1f487ae8caf 0xbcc14746578cae 0x1b445b42f385f2)))))) (q (q (q (q (q (w 0x1e9c242848709f2 0x48463b851b0f7a 0x13e65898884890f 0x16244c082df0cb1) (w 0x1a441928ab30776 0x1ebe07f837719ca 0x26543b384490e2d 0x1f1e348895f0a36)) (q (w 0x1f2611c84690319 0x17e40c080d70ce9 0xd343e483e314ba 0xda418286910af2) (w 0xda45df40d78022 0x11dc2dc4181860a 0x16e65fc8bba869b 0x33da2fcc5611775))) (q (q (w 0x17a44d4467587c6 0x2fac69083208bd3 0x2546348899512be 0x26543b583bf0421) (w 0x1cdc5dd83e307d2 0x15844d0c689149e 0x293a4d4c1db1746 0x178a0e8c55303a2)) (q (w 0x116a2f1c2170c2e 0xf6c2cc84bb0ab6 0x179c10b86170d26 0x1245bc8a9910e6) (w 0x25e4474890909fa 0x1a5c0a089871166 0x2a7c4aa8c2d10b2 0x22ec352838b112e)))) (q (q (q (w 0x25ea024c5630dd2 0xb7c4568a2f0cfe 0x33544c089090562 0x33941818309060e) (w 0x157437787af089e 0xe2c44b8a9f185a 0x15440e888730d4a 0x236c5278bbb0ada)) (q (w 0x1cec40689950ac2 0x23a42f7873f0fb6 0x1cd449385251a3e 0x55c39b895f0a36) (w 0x1a444aa81db06ee 0x22ec008804901fe 0x12ee2b181270dd2 0x254431483071a11))) (q (q (w 0xc00089090746 0x2a6414b823d17ea 0x1e5422f8d1f0976 0x31bc3c0851b0a4a) (w 0x26544af8927101a 0x1cd439d85510ada 0x1a440ab8a4f0e6e 0x236c54f855d0ac2)) (q (w 0xddc07f86e91176 0x2554008804903b6 0x22d2000c1270ac6 0x1f443f58bf31626) (w 0x2a7c12c84b70af2 0x76c1bb80ff11b6 0x44024812b12aa 0x46c45989090a42))))) (q (q (q (q (w 0x22ec1c588970002 0x8f609386e90ac6 0x17bc11e85e31531 0x25e4243890911d2) (w 0x46c09585211166 0x15742b086910002 0x236c44b8a9f185a 0x1ba445d86a50716)) (q (w 0x49c02480ff0ac6 0x7fc55940018022 0x1cdc29f8be9132a 0x55c12486cb0f0e) (w 0x148c4848147028a 0x4336869b1376 0x53407f837703b6 0x4445d838b0092))) (q (q (w 0x158c4aa86e9185a 0x41c32b4001824e 0x1dc0998bf918ee 0x3b407a86f911d2) (w 0x30b42ae856104b2 0xda434f88db153e 0x25540008ab110e6 0x1ba42b188590022)) (q (w 0x35c6304049824e 0x1d0c6378781130e 0x1eb4083844b104a 0x216455885650b02) (w 0x1241b48a9f0832 0x15844aa855d0d3e 0x1ba42b188db0002 0x1de203bc011024e)))) (q (q (q (w 0x1d243a881f30f8e 0x31bc25188210e0e 0x13f422484410912 0x1064182869104b2) (w 0x157434f8369153e 0x236c000856112aa 0x4409386e90ac6 0x7ce09f878681af)) (q (w 0x25c3f483591906 0x8f60ef839b0a7a 0x23a4024807701ad 0x2ac44398859047a) (w 0x30b400889550002 0x192c2b181270dd2 0x12411e88e909fa 0x15742b0869110b2))) (q (q (w 0x21cc46d8a9f185a 0x444aa80011562 0x12609386e90ac6 0x4b40ed89a11745) (w 0x1a7c1b4804901fe 0x15844aa88db0002 0x1ba400886910ac6 0xe2c4594001824e)) (q (w 0x1de28181b68093 0x21ca06bc43f1a0d 0x1a444d441278206 0x3fc5d283690d3e) (w 0x2d2416c4297825a 0x322c0128265056a 0xdac1198305040e 0xb6609987c8804b))))))) (q (q (q (q (q (q (w 0x1a4410384471335 0x121e4cc85188747 0x12263b989b31489 0x119611884650319) (w 0xebe31e84ed075d 0x191416882d3037d 0x12ee03989fc896f 0xe92291c07314e5)) (q (w 0xebc25b43a59256 0x178e1bc8b6e896f 0x111c1d186731345 0x309a1d1c691040e) (w 0x1f8c385458f8b1e 0x192e3e087bd0eea 0x152c3678c210a29 0x23ec22381f68caf))) (q (q (w 0xcc36781a883ef 0x115408785970b26 0x164c3a385968cdb 0x115411185968d2f) (w 0x1c2e02b85b48df3 0x9f23a1c31505ed 0x16c2178c9b705e2 0x87468347478c76)) (q (w 0x4243c3474988aa 0x12343f782b48ea3 0x1e5618282070ef6 0x25223d7c4551845) (w 0x35042da47c7858e 0x1fae05880c68f93 0x268c22787070bf1 0x17143488579040e)))) (q (q (q (w 0x208655283208bf3 0x7021d1c5cd0745 0x29bc3a348ad8236 0x2892353c6a7051e) (w 0xa34478474788a6 0x1aac62348b38cfe 0x23c631a8ba8916b 0x16324bdc9db051d)) (q (w 0x77403c458d8b82 0x1db42a687cc80f3 0x267419384870896 0x1eb618286910f5a) (w 0x285c61483e31111 0x804102877f190a 0x1a4428c84870f82 0x2226119830506ea))) (q (q (w 0x1b524ccc0070449 0xa3a4d0c6bf0ab2 0x18de33f86c10c6e 0x26cc2798cdd0f2d) (w 0x1e5e22385cd14a6 0x245c48085cb0c95 0x28fc0b785a48c97 0x10944a8878a82df)) (q (w 0xc841e088c492a3 0x26a63e08775040e 0xbac1e081d50849 0x1e4c4d488fd10d6) (w 0x271c5cb486b8f82 0x15846608ab691fb 0x236c28c8a4f0c96 0x1ac348855d1222))))) (q (q (q (q (w 0x172c17581db166e 0x2c4586464b840e 0xa8c0d280c50312 0x6960f0861d0142) (w 0x33c06382c505fd 0x141c051861b0547 0x1faa051c1e1034a 0x1e0c14786450142)) (q (w 0x141c58641a583c2 0xb4c163863d019a 0x19fc3608031034a 0x78405189a10daa) (w 0x2aca0d2c5dd112e 0x15e42fc830912e2 0x1b5448486b30d36 0x152c61680a3034a))) (q (q (w 0x18c03888470c96 0x24bc59b83b900be 0x310c348841503b6 0xbac48888db11d2) (w 0x28e10385cb085e 0x12740b584731929 0x249c246826900be 0x10fc3b6877103be)) (q (w 0x15944ce83271106 0xe3445d869f060a 0x1a4421780a50bba 0x5e20b5c53d112e) (w 0x5043f48bd50ea2 0x6960ef853d071a 0x1e541198c290f59 0x30b217fc69b040e)))) (q (q (q (w 0xbfc0d2c8bb034a 0x28c42c816b1212 0x244417585cb040e 0x2a7c54c88e911b6) (w 0x28e374842f1886 0x5f20b5c3ff0f69 0x146a17fc38d0282 0x17e62278b3513c2)) (q (w 0x28a30dc7031a15 0x21ac1a540a38ac6 0x310c37780a30ac6 0x28a2051c6e9085e) (w 0xfa41168a770316 0xf943ab8a768697 0x41c5fc81330462 0x2e9434f85610aba))) (q (q (w 0x41e2e5842f05d6 0x23a44888859034a 0x1ba454f8a9910e6 0x15120d2c0ff0206) (w 0x6921f2c7570f8a 0x10bc62180a30ac6 0x1e2a051c6e90fae 0x2544212843117d6)) (q (w 0x1f4459384f8834b 0x257c09581210e7e 0x13e628c8a4f0f82 0x188409581210349) (w 0x185c1ff897a834b 0xafc32a45458daa 0x1ef43c9880d1946 0x164c21f851b0f82)))))) (q (q (q (q (q (w 0xac42a2867f0d92 0x15442b6876b0ff2 0x13e44398bbb0a96 0xeec1e08561185a) (w 0x22ec0d283b9077e 0x1a440ed82970aba 0x244446d88970b02 0x17942178a9f05d6)) (q (w 0x325a0d2c6e911d2 0x1e2c3e884231626 0x14642c1851a857f 0x160e348895f0ece) (w 0x2c4c1f483e310b5 0x19521f1c423084a 0x2e242ca86230c06 0x121c48481ff0afa))) (q (q (w 0xf8c2b785731112 0x160c3c587d11012 0x1a7c18285610aba 0x69442c8bdd1176) (w 0x236c48882eb0bca 0x1a443748a9f11d2 0x28c2c0842f1886 0x20c4158786834b)) (q (w 0xf8e0ef8177011a 0x121e0c687af0f0d 0x2d405382890819 0x2dc0cf81bb0ab6) (w 0x1e1c0c282ab12ea 0x7140bb808d0106 0x22ba053c1df112e 0x1e1c33684550afa)))) (q (q (q (w 0x29c09d813f02ce 0x8cc24340a783be 0x242408d813f02ce 0xc64342857d07c6) (w 0xf6c1e682ab0076 0x225c05386d30da2 0x5e2053c1df1176 0x29c3f48b731356)) (q (w 0xc142b2888303be 0x17945ee853d1176 0x1ba4474885910e6 0x69407680ff0206) (w 0x28c2178c43082a 0x12dc5c440a396f6 0x28e2b180a2814f 0xdf205bc06302b5))) (q (q (w 0x1d4c11f40a38146 0x29dc1348c3500ce 0x41c3cb875d1022 0x4144808911040e) (w 0x13f42e78ba501ea 0x2b12083c42f05d6 0x1b1428d41a583b6 0x8cc43682d9031a)) (q (w 0xaae2318691060a 0x21b416c8bf90f75 0x2e9407a8691060a 0xdf612684048633) (w 0x24221f1c45b0d2d 0x117c231822b0f52 0xbac0ed81a50e1a 0x1b440878a82880b))))) (q (q (q (q (w 0x2dfc34b859703be 0x195c2b2843f1106 0x2f0c404895f0a36 0x17542be8b890c46) (w 0x121e3748a9f085e 0x121432c84410ff1 0x301a2c1c7a7101a 0x15bc2a284230d06)) (q (w 0x1e3c3de89410a96 0x28bc53082910b06 0x22ec1c6814114f6 0x157461682ab03be) (w 0x121c48484630ac2 0xe8c480840510b2 0x236c44b8c430d22 0x21cc17585cf1222))) (q (q (w 0x10bc54f84fd16f2 0x13cc62942ab8dd2 0x144c2a8854d19ba 0x11840338a72890f) (w 0x14542b0855d18ee 0x202c4af89fb090e 0x3d42e786911012 0x166c5c4810688c3)) (q (w 0x1e8409a8cb0820f 0x17c52b8a73046a 0x77c45d838d163a 0x15742b28c2d0632) (w 0x41c48484630c4e 0x21642308c5f0c46 0x21cc15580ed01fe 0x173c17584fd16f2)))) (q (q (q (w 0x310c54f88db1222 0x41e2b186e9085e 0xffc14783150df9 0xaae16f8d0a826b) (w 0x253408386e90edd 0x295446941078146 0x41e2b181068633 0x9ba230c63b1291)) (q (w 0x9be52283c103aa 0xb8a138c62704e1 0x43c56042e3863e 0xdf6355837c890f) (w 0x3a607485470a21 0xede18a8a33076e 0xc141f689670649 0x119609984648a8f))) (q (q (w 0x2d405982d30699 0xd361878c72816b 0x2d92313c3891315 0x1a7c614464b8712) (w 0x19b61cd8c4e8caf 0x33d2342c3891879 0x25468a46b386ea 0x60634c81808d8b)) (q (w 0x23c21acc39b06b1 0x1a3c30545db8bb6 0x1b2621887268c17 0x13ca354c6a918e9) (w 0x2e9462b44f38a5e 0x1c9e5d28c6c8da7 0x32ea3a8c43317f5 0xf241e347538d1a))))))))) (q (q (q (q (q (q (q (q (w 0x1d9e1c58a62878f 0x162a1c8c3910bd9 0x3444446458b8d3a 0x12ee2e784ba8bdb) (w 0x27aa3b7cb5510c5 0x1a3435c47979a22 0x1eb62188a128d73 0x31fa3d7c69f1941)) (q (w 0x18e41d747bb8866 0x10a62168428875f 0x32da216c5e11295 0x10cc4ac45e18be6) (w 0x1e561b587948867 0x2d2138c5f504e1 0x344455040b58596 0x1f5e34689a28f8b))) (q (q (w 0x29223f5c5c1195d 0x1a34596482b8d22 0x21861ec886090b7 0x163a1e8c52d07a1) (w 0x16f447e458f8a66 0x151e1b4854690c7 0x66a15ac2070569 0xdbc2ff419b83c2)) (q (w 0x10c621887b28bff 0xb3a005c00b1385 0x33cc17142cf9642 0x137e26f8cda85c7) (w 0x2612025cba50095 0x78426a47b387b2 0x21ae0848d3889ab 0x66a15ac36b0569)))) (q (q (q (w 0x28bc2a2419b80fa 0x10c657a84308a8b 0xb8a005c1e10015 0x1a7426f42e3863a) (w 0x12e34f804a863b 0x104226fc6ef1311 0x94455c8361028e 0x1ba41138787050a)) (q (w 0x290c18786a3113e 0x89e1c183d90f66 0x1ba43c3892d1705 0x1a8c52187b3044e) (w 0x13e2113c30f0706 0x21641bd8acf0aa6 0x2444439868d014a 0x1ba448088db11d2))) (q (q (w 0x137c2178415044e 0x37c61244118706 0x2f745188117051e 0x87c37488e91712) (w 0x299c5aa84110afa 0xe0c3518335105a 0x10bc20a8227061e 0x22263748896905b)) (q (w 0x281c2ea8a311291 0xc3c351882d0822 0x10465bd83831112 0x1ba44808875122d) (w 0x20b620a82270dde 0x13f43118a930ae9 0xbac0ea8b890aa6 0x1ba454f88730b9e))))) (q (q (q (q (w 0x2dec20a8227105a 0x89e083842f0822 0x1234637879908d9 0xf442b0873b0896) (w 0x1a340ed8ba30a12 0x4b42e582eb06de 0x20b61ca80a48823 0x20b442c8411153d)) (q (w 0x240445d88e91222 0x1ba45d2859b085e 0x19a422683d08823 0x195c1a487bb0ea2) (w 0x1ea45ad822b007e 0x157439a845f1256 0x4b449b85090ac2 0xdbc416885903b6))) (q (q (w 0x22ec47489110d3e 0x1754351859b085e 0x2dec37484110afa 0x113603a8a008823) (w 0x1ab449a813f1701 0x5fc5d7817515d6 0x220c1ec81110ad6 0x211c41d862310e6)) (q (w 0x317c452856500be 0x245c17588d30976 0x113442c83950dde 0x1ef439f87a7101a) (w 0x1734346851b0f82 0x104423d8901104a 0x12ee21788bb06de 0x1bbc48b82eb0eb1)))) (q (q (q (w 0x2e6c22f87a90456 0x1cd439d8927091a 0x12da3acc36f089a 0x15ac0ef822303e6) (w 0x2e241ca86ef0f66 0x12de2a9857483e7 0x220c0f9887303aa 0x2f0c40889630aca)) (q (w 0x13f45c485cf0c46 0x1d6442c86ef122e 0x10bc20a88bb0976 0x89c5bd86e90822) (w 0xf846514227820e 0x1e1c39e8ab90f22 0x330452187b302ae 0x13e42a98bbb10e6))) (q (q (w 0x236c1c181db0ac2 0x17041bd85f91222 0x104621782eb0d1a 0x140c3c38b6d108d) (w 0x33f42ba81130216 0x257c2b28c2d0fa2 0x14f40ea85530a32 0x2624208885919da)) (q (w 0x228c19e89010d1a 0x104621783830dde 0x1ecc3c383ff1571 0x225c1c18a4314f2) (w 0xffc06c835e8977 0x210419a821f022e 0xc3c352838314ce 0x188408d8a4689f3)))))) (q (q (q (q (q (w 0x12ec27c83b9140e 0xdec0ed85651106 0x245c5ee82eb10b2 0x228c47486ef0822) (w 0xe0c2178909112e 0x96c5c244118d4a 0x217c2df8a6b0f72 0x11ec48088250d1a)) (q (w 0x101212dc5c708c6 0x1bbc48b885906f6 0x299c10f8134880b 0x24945238a07185a) (w 0x104412d8405069a 0x1ba448488971146 0x10bc19e83830d4a 0xc7209ac227020e))) (q (q (w 0x24ac4dc8469089e 0x1cd428483d11a7e 0x2e8c0ed855d0e6e 0x4b42e0868d06de) (w 0x217436a425b885e 0x16ac13186030eae 0x15ac5d781ff0d06 0xe5434683d90222)) (q (w 0x10941e182be863b 0x257c2b08793074a 0x157428c87c10f72 0x334a15fc1d50aa6) (w 0xafc43943d18ea6 0x216454f82eb063a 0x1a342bc85c104b6 0xdbc11989111202)))) (q (q (q (w 0x1ac3e6425b885e 0x1f6c32b82671626 0x1cec39f892b091a 0x76c5d1855d0e6a) (w 0x4b41b782331222 0x10bc54f82eb0b8a 0xf640888972857f 0x258c21b8846863b)) (q (w 0x98c3c3875d16da 0x329c4b981ff0216 0x16544fa878c880b 0x10141dc86d1084a) (w 0x7542a985651106 0xbac37c831d10e6 0x147454f86790b8a 0xafc42c853d072a))) (q (q (w 0x8cc474825b0bca 0x163a12dc42f06de 0xed215fc075025a 0x7a45d781750606) (w 0xed61ca83d90222 0x15d43338bc90f9d 0x21cc0ea85531282 0x17c0398847076a)) (q (w 0x244427e8a5710da 0x245c2e384630466 0xdbc15f88590dde 0x228c45d825b085e) (w 0x96e4438ba51212 0x98c3d7858b07a1 0x26e41d287e30cae 0x1ef43bf875f124e))))) (q (q (q (q (w 0x1a3411987c10f72 0x258c25b42bf8af2 0x4d4374825a876b 0x4d62b18107044e) (w 0x8ac5e1897d1499 0x96e37488ba844f 0xb7c65143d18716 0x15841f08981080b)) (q (w 0x2acc1dd830306ba 0x157467285870642 0x1e444ca8a4f0aa2 0x1cdc4af851b0e7a) (w 0x1a441bb81db02ae 0x312c163842c8823 0x10444808c7b0afa 0x4124811b10b2))) (q (q (w 0x23a445d80490a7a 0x1b2c46d89111156 0x1ba437784df1112 0xb1e21786a307a2) (w 0x26c42778503108d 0x156c21f848f161a 0x15142cc89a10a96 0xa1410b86170c82)) (q (w 0x307444b89791166 0x1eb428d44118bde 0x1cdc2a8801b12be 0x51c0ab8a4f0f0e) (w 0x10de488811b028a 0x225c4bc83db0821 0x125c68b826e8823 0x185c2088599118a)))) (q (q (q (w 0x158421b8979042e 0x15742b289011106 0x17bc60e81db0b7a 0x242442c80010d22) (w 0x244445588e91176 0x10bc3748a9f112e 0x9be1e886ef058e 0x21e8c8e30001)) (q (w 0x2a6448889090b7a 0x22ea208c6e9153e 0x104437488e917ba 0x22ac1bb88588823) (w 0xb1c208826f0dd2 0x16ec000426f885e 0x9be1378134858f 0x1ba448882971155))) (q (q (w 0x261c42c4297885e 0x104635186e911d2 0x23a442c823d1105 0x16ec2f783d0847b) (w 0x159411e88c487a3 0x1ba445582971562 0x9be217813504de 0x19fc360828d051d)) (q (w 0x158c13744378a8a 0x64433b814884df 0x6464248a430f66 0x17c1ff821317a5) (w 0x23142a98867185a 0x21241ae811b0322 0x1a342de89090492 0x1a9418781db0b02))))))) (q (q (q (q (q (q (w 0x22ec00889170356 0x225c48888e90dde 0xe4c374831b082a 0x6460a6842f07a2) (w 0x6420d5c53f1839 0x314442c41918ac6 0x6442b188e91176 0x64609a826f0dd2)) (q (w 0xf643d9891d0f0d 0x1a3401f81d1118a 0x244412c85d10f76 0x36c19b41d18726) (w 0xc0c04a8085011e 0x24041a4857b0436 0x1e740e885bd0b3a 0x1f6c54f8b1318de))) (q (q (w 0x1cfc26e855d1256 0x76c5d185090e6a 0x1a7c0a6812d06e2 0x440c8833d174a) (w 0xe4c474831b1222 0x10bc1e8826f0dd2 0x16f454c40db826a 0x24243778391122e)) (q (w 0x4406d841110b2 0xc6c44b891111d2 0x158c09a826f0dd2 0x307448882c681b7) (w 0x17dc0fb41918dd2 0x6420e8c0010be6 0x53423d825b0a7e 0x17240004191852e)))) (q (q (q (w 0x96e488891703ef 0x50c4b0426f8dd2 0x42e189090092 0x22ec48b890110b2) (w 0xa5e23d88971222 0xb1e377826f0dd2 0x4d406d86ef04dd 0x87406b841884df)) (q (w 0x4ec3c385610aba 0x77c053811b027e 0x1594558888310e6 0x1bbc48b85c31212) (w 0x22ac480885906d2 0x10bc20a80010dd2 0xb1c34f833d174a 0x9bc09a80db0322))) (q (q (w 0x35c374891081af 0x16ec2f381d081af 0x35e2b180d68323 0x14fa0e8c6ef04b5) (w 0xd5421e86b102e2 0x96e1c9857b0436 0x158c137c1d11201 0x96e23d825b058f)) (q (w 0x35c0c883558dd2 0x240206bc13501b6 0xad206dc8e90bca 0x1db43b889b9091a) (w 0x14a406b4135864e 0x1f0459187b881af 0xad62e282628323 0x6ea208c1cf02ad))))) (q (q (q (q (w 0x158c69544198312 0x35c25bc3831436 0x108a25dc47b0146 0x1e440258267067e) (w 0x1cf44958927091a 0x4b40ad87350e76 0x2aa448984a2867f 0x18c19f44df9776)) (q (w 0x6320f7cd3703de 0x4b434f83dd0ce6 0x2a543af81f0867f 0x13ec2a8874b0fb6) (w 0x11a421987031626 0x93c3d441f1867e 0x62c131424f88e6 0x157426f418b8692))) (q (q (w 0x3f42e581ef0ac2 0x7be17580f103b6 0x128c5cd89571625 0x3c407e8d370ea2) (w 0x2d6c135873487bb 0x15f41ee803f15ba 0x15742b0890918c2 0x9ae5d288a31222)) (q (w 0x9ac11985c503e1 0x7bc48080db0aba 0x228c488891705d6 0x3c437783f70ac6) (w 0x105407e889903b6 0x2e9418d847b085e 0x28c25d85291436 0x28e29480d708f6)))) (q (q (q (w 0x1cfc28987db1051 0x1d427e815b0916 0x228c47489170b9e 0x1bbc1fb812d0ac6) (w 0x10bc20a889903b6 0x41c25b85291436 0x28e06b85290146 0x7be3e281411859)) (q (w 0x1bc406b80ed020e 0x7c605186a5071a 0x140c1da426b8a52 0x99c42388730eba) (w 0x17c04981c303be 0x4c40bd81791106 0xc0c0c543b58236 0xf642b58baf03fe))) (q (q (w 0x10cc43c418b872a 0x15e415f85150896 0xafe2e282330d1a 0x25cc0ff83b913e1) (w 0x240406d851d087a 0x7542a9855d057e 0x62c439810101e6 0xbac11985c5076a)) (q (w 0x245c45d890906de 0x2e9407688a31222 0xe54217853d08f6 0x158c41688870dde) (w 0x9ac05180d7020e 0x29dc3988d0a81b7 0x36a135c36b0696 0x152c35c40db8a52)))))) (q (q (q (q (q (w 0xf640ef806f117a 0x240445288730e4e 0xc6c217814d01da 0xafe45185cf09fa) (w 0x1bc231823314ad 0x6540f987271212 0xdbc18d8415029a 0x22ec09888830266)) (q (w 0x1f54304858280df 0x31bc2b0855d0a42 0x154c52e8575152a 0x1bc439810103aa) (w 0x4cc44182bf0b02 0xe545d280d30262 0x173c27e88bb1222 0x1be21788a305d6))) (q (q (w 0x1ab43118bef018d 0x6bc62f80b1027e 0x17c404884702ea 0x1ae45028b0d03ba) (w 0x152c2ac855b0806 0x220c0ef88bd033e 0x2bac11586870aca 0x15ac0c58909175e)) (q (w 0x2294439802307b2 0x2e9441289010d1a 0x1a7c1b783950636 0xbac47485cf09fa) (w 0x10bc45186ef122e 0x15940f988828047 0x10540c582331212 0x22ec34f842f06de)))) (q (q (q (w 0xfa43fe862e8263 0x108c613872b18be 0x1e4c3af8927101a 0x15843ed87cf0faa) (w 0x3cc0ea85530aea 0x160409888730202 0x173c175806f0046 0x1a7c377891709fa)) (q (w 0x228c47488bb06de 0x14a42178ba501da 0x41c0f885630636 0x35c05180db0a52) (w 0xc6413440238dd2 0x140c44d854e80df 0x18e45b040a383ba 0xcfa06dc57d0baa))) (q (q (w 0x22aa079c23308c6 0x3fc4554101824e 0x158c06b86e910b2 0x49e18a82f2820f) (w 0x8f2098c35d04fa 0x53406b81010aca 0x8c08386e908f6 0x74414b418b8ac6)) (q (w 0x53437786e911d2 0x1164180827e835f 0x1e1c31e84e5043a 0x4ec00e828d09da) (w 0x15f45c486cb02d2 0x77c48480a71a66 0x42f388830b86 0x404488826f0aca))))) (q (q (q (q (w 0x253c37486ef153e 0x35c07681af067a 0x105401181070736 0x14a42b1818b085e) (w 0x24042de8908803b 0xcec3c3821b0cee 0xf643d98011123a 0x3b46a38911122e)) (q (w 0x1ba41c9831b01ae 0xf442b18023003a 0x29e26c86ef0046 0x406011801d06aa) (w 0x1ba408085e7058d 0x2d62053c023014e 0x1bcc10c86630aae 0x25c1c8897f02f6))) (q (q (w 0xe4c688853d105a 0x3b401183d109b2 0x29e053801d01ae 0x8c00e86e904b6) (w 0x1a342238cb4803b 0x240c47d84fd08c6 0x42f985f71216 0x16ec2ef85e70bd6)) (q (w 0x14a401180a7003a 0x8e503876e803b 0x29e33c868706bd 0x1a9a06bc1110bd9) (w 0x26b417b8687062a 0xb4462541018492 0x4844ec8326820f 0x265461b418b8612)))) (q (q (q (w 0x1d3c021823e835f 0xeec1df82b90e52 0x2dbc1bd884c8087 0x117c57f41d19886) (w 0x7ec0fc836083e3 0x107c155842283e7 0x7cc0b541fb998e 0x223c143416b8d56)) (q (w 0x9242cd838b0ece 0x1c0402c881683e7 0xb0c147423d8bbe 0x9243558c18847f) (w 0x10443cf841e84b7 0xb9c663426f839e 0xf045ed826e850f 0x2e044800a84df))) (q (q (w 0xa5e0fe8439102d 0xd441ff821517a5 0xaae0a38145052e 0x1da2083c10718f5) (w 0x109215fc3bd0786 0x342a143c41f050e 0x7ee0fd82870502 0x1092140c07f00b9)) (q (w 0xa1e1df83210526 0x151a149c68f18c9 0x1072163c3bf05ce 0x1143a84319863e) (w 0x2de09580b6808b 0x1e44095ccad04d1 0x56c39d873d091a 0x172c470435185d6)))))))) (q (q (q (q (q (q (w 0x186a1aaca8b11ca 0x173c1a842b98572 0x1584022435180ea 0xc7c13440458a4a) (w 0xed609686f6863f 0x4ae3c9875f0255 0x4ac3d5852114e9 0x1d40ed82eb06a2)) (q (w 0x78468d412b8b9e 0xe2409e8d2686a3 0xf76033870287a3 0xa021fbc7771035) (w 0x4cc585440388be 0x9a44f483208867 0x5f40bc805f01da 0x10f61cd86ca8643))) (q (q (w 0x256a22cc9671971 0xdac5b744b78282 0x3dc410815c8977 0x27142da44d98782) (w 0x13e611989c889bf 0x3ce2e3853301e5 0x144e34b84a508b5 0x13dc299c5550ae9)) (q (w 0xfc416b84228a8b 0x107c173867485af 0x13ec2994547884a 0x155e03e81748a67) (w 0x160e1e182e10849 0x1b7a2c5c5d70941 0x1e042a382bf07d2 0x16760978cca8b1f)))) (q (q (q (w 0x16fe2f985f519bd 0x137e22f852109bd 0x14863c08d0b0a8d 0x163a2a3c60b0e05) (w 0x842c8458f8a66 0x13142c9401f803e 0x9ba264c50b0992 0xfec3a1426f81ee)) (q (w 0x1aac64c42f185e2 0x2fc21bfc24906fe 0x7540a843fb8da2 0x4ac0d241518782) (w 0x1624675412b8a5e 0x294c4038263090a 0x1fcc3f889b90ebe 0xbac231823309f2))) (q (q (w 0x33ac2c4826889f3 0x123427e82eb11a6 0x20e2297c80d0f4e 0x317a2c4c1d503ba) (w 0x202451e84851242 0x121627e87570f46 0x26022c8c7d915bd 0x13f42df44438886)) (q (w 0xdec1e245bf9216 0x173422387d6878b 0x111c59c45f5840e 0x10de2f384368bef) (w 0x55a2fcc38b1a76 0x94a304c53701fe 0x16e2d885af00b6 0x266a092c6990249))))) (q (q (q (q (w 0x1952224c2050892 0x26413e4617920a 0x7459e409998ce 0x57401085168c37) (w 0x257c3ed873f01fa 0x170c64645178fa2 0x8e4234833e8c73 0x19de00e88b08c83)) (q (w 0x18363b587fb0c19 0x165a33cc4fb157d 0x27ec29146a78baa 0x1ed416888b48a47) (w 0x52236fc285049a 0x3b43cb46f381b2 0x1bde0ad815d0236 0x1c061c585df17a5))) (q (q (w 0xa5a393c02f0bf5 0x92413d864b0116 0x122394c3d10712 0x1bac48c40498ece) (w 0x222c00e88928dd7 0x3d408280048e57 0x7400c4005860a 0x6760ce8c5e8e63)) (q (w 0x217a1fac3f51675 0x273c2d0474381fe 0xbac59b45a18b46 0x14e43a1474f83b6) (w 0x1d0c4cb89428e87 0x75c2124759840e 0x75c605476785de 0x16bc16686448ed7)))) (q (q (q (w 0x18c66147878b6a 0x994184830705b6 0xb6e1038293147a 0x1e5e54687990b41) (w 0x2d6a3cfc075190d 0x2840cf47af8bba 0x2cf400e857e8f6b 0x1cac25884a70956)) (q (w 0x12ae2f28a02894f 0x280a258c6a30f5d 0x2b4442f47af8bce 0x1e7a226c52b089a) (w 0x141c24d437986f2 0xc94082820e8a0f 0x83e1dd83070646 0x1e7e08581130031))) (q (q (w 0x4f609e81430031 0x1f6043807d0031 0x206040808b0031 0x62a045c1dd095d) (w 0x3be07785e3040e 0x1c420c5c0230de9 0x1fc4e044af86e2 0x1f3650782688e23)) (q (w 0x16ae11985790b55 0x2a7a26cc1cf09b1 0xbac15a47f195e6 0xbac2e7819c856b) (w 0x8cc231818c8ff7 0x1c2e3858b5a8ffb 0x67a410c57d101d 0x1eea070c0d901c2)))))) (q (q (q (w 0x77c43544dd89ba 0x6841d581a8904b 0xeae2be86a68343 0x1f42353c53b162d) (w 0x162c23c483999a2 0x1da223cc007011a 0xb5e16b858b9696 0x16a35dc6bb0d4d)) (q (w 0x1654274861f050a 0x280c22a8b3108ee 0x242be870b00b2 0x5de0878176908f) (w 0x1d6e34a875b168d 0x1e5a424c7991699 0x1d6a270cb1309c2 0x1dfc1198699160e))) (q (w 0x14523adcb470fe6 0x2cec33289810882 0x1f3c4af89451272 0x15d417382df0fa2) (w 0x1a542af85c316e2 0x1e5e27e86250ace 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,761166618121928791),(2,3456776133339973017135969551281424523145158662),(5,5131994374424140835061297017135237),(6,119860593524869),(8,761166618121920564),(9,119860593524871),(11,119860593524883),(12,80273342496854),(14,2072663),(15,107598678076773038303551493),(17,76471347307691621823561876),(18,778596043439861475595895261876208434283577282074087833604),(19,567607605159102996941666532547292704161798),(24,130857454854370),(29,71335183677961894102401192),(33,2150187977402460415754767190777865),(34,56826890396704752056054615618369953796),(36,1040432130579251350),(37,3813849396033160534623430702349225468627140612),(40,113263121064073),(45,609138438975003871658447847592),(46,59847953106111429574983815),(55,18777455028960228797934682599940456456),(59,4169356002965145755665),(60,653654103805659210036570800132),(62,689131017068421206),(64,761192459464155222),(69,11806208974138999382033),(76,4706014259679983407852216439144582),(79,76773873955536453938405523),(81,34155549001375342240661521),(82,127007083397273),(83,1022421581367271574),(86,72544367756477362286616730),(90,74357461319985226751139983),(91,693273021577830168732083888135),(107,6789217066326523355289),(109,140203236565199),(112,6936696433976968110220),(115,100067639189659),(116,1728667),(117,1531305794707619928),(119,27916140921087744438399645666351718419),(121,31133049917339089525612569),(128,631419546256306113692793381026),(131,76775645023141754001875113),(146,11437553313092724842521),(147,6752314572629116993681),(149,2292127708844953458975939280314393),(152,40878466859887042547746730854682075272),(154,19275895277151271205660855657860202516),(155,421996328048354498179238603032272612556818),(158,824242854582845526),(168,287221736446425457360216817693),(170,17281748995341499459303909360840900616),(175,35062095648000392212717590),(181,8523224525002106986646),(182,2064511),(183,1315897791625208313022684494235745821764427814),(187,65287897924442826694787205),(192,11437553318590417379350),(197,5152326308581609828783080315568276),(198,217903743633599948705191215126),(199,842273746303737998),(200,6916593860130362618856494126784550),(201,1108009767241474203),(203,703177750596666467320108105748),(205,62870931737938504883249287),(206,2292184663456046368949701737578528),(208,5111711971772587458231506138464396),(210,2292130184725032029736488273125396),(213,1044945076995039384),(214,1445719258235076628),(215,1032474637598514405937420509204),(219,391857151603376157),(220,1144019871287656606),(226,65289410566464070132859025),(227,96718751334932021088870425),(232,810740302104502329),(245,7969862720892540469396),(247,628947895979257966596365426836),(248,99139259899807235830259720),(249,127005875314838),(250,13577744987886713684072),(251,51081285320315832734769225),(253,8194885799887981708993058002346016),(254,124804368744580),(262,1108011416911544489),(263,51181200588555842052601426674272534568),(264,1387141674270367769),(274,810742502202318980),(275,27750028016151047919899036212422778921),(276,1026919682631049348),(285,262460819745340580137078677510),(286,8523413685533043662999),(287,860289795288826018),(295,1040457421494280327),(297,819750800968704134),(298,1035923583082487942),(299,1035927981531652230),(301,70126220951334025176621190),(303,28134709435290878816043794889519273335075110985734),(304,4169360517561298714653),(309,27039096188413661461428653334690322376466584715268),(311,29233467442535760504450947020405123011072693084185),(312,279808000370424893023302664236),(313,6936791021115222950025),(320,59848063818106017361830023),(321,32038784983802034472189980),(323,792374714829082662683344633876),(326,9335097462319832473769),(327,102266259734690),(329,93091014604860055328464916),(331,574474000446768720772995268740),(333,1134994527540666500),(337,4868293345967529398097962876371080),(340,1067452079008948356),(341,4706091014078297540169694620868744),(343,8744747577974843482260),(346,732894659211671279963491057700),(347,980486596373007170792585642030),(348,17613609744135224265723279428187897860),(351,14905446628856040898589),(355,314471832996512338944708681748),(359,3969690555134157295794631275832246199942234148),(363,435582533303357923595324649800469854887968),(364,31133086873877631727976455),(365,28137207182734507936474898553905766685590931316756),(369,3300654586388159899676609725969095097753706514),(370,14610298723676822274079),(376,574474000815771167788012716168),(377,837766848812695697),(378,1085469776657326242),(379,8523251547150365376678),(381,631419546256306113693263118486),(383,7969817686545936883848),(396,792301272474860609518925291541),(398,9335164991572211376281),(399,6003850752647250827762087063887880),(400,2408730955851024605776088851593680351941435428),(404,16576921686),(408,8560320698774136848533),(415,2109625641027444592700574591664153),(417,11437260579666835849238),(421,2393604138207550880198691016532009),(422,1031424932129742981),(424,626464157218677831915835392145),(426,1080989268317118505),(427,16107167856),(428,905316444572688534),(429,855785096552431766),(433,1337619672770150432),(444,84628054328772927718367254),(446,8523220018653901873302),(447,1040435979809628329),(456,76473007604734096521314457),(465,30528623901019922223144980),(466,1022574140041488748930780291110),(467,126035017979635242799349786),(469,127008962543780),(471,591805161882311353947127013526),(473,9297726496392966553624),(474,819741999438700567),(475,75566387139594359240351927),(482,8412530496427472003097),(483,77075699505508196780597405),(484,851279847053607069),(487,9408879919618457936031),(488,1040432130579177619),(490,12986922207440653525009),(494,122406432757876082136391684),(497,5132024103121443053809331965591684),(498,8437774580403684574888220810313735),(503,792301272401073634323598729239),(506,14093884494345341984823),(507,76775644847480476873769104),(509,76473118411324068698947752),(510,869299743725289634),(511,860288145685758111),(513,51083240913905368058355783),(514,96718234826099056733184025),(515,16912146496),(517,76170850062927316989157545),(519,65289410679069454651039877),(520,693273020766173422891324063764),(521,8523224525002509566087),(524,8080529676185585819798),(531,93998336402091954316025894),(532,74356059173768196061970594),(534,571996610465446166234165280937),(535,712768),(536,1010270297401707434704621838384),(537,767558490878600102642631122951),(538,138554573168781),(539,5132016672759537692279395446939805),(540,896305396087570564),(541,950348591616016516),(542,127008089907353),(545,17614319690372887953074616395503091756),(548,2352977413535470478127772096167941),(550,250090184765700300294221668372),(552,212949263467218831024366600196),(556,2048684320914489877800726166896681),(557,112163609419908),(558,125358017388676),(560,9408884439714383716527),(562,217903743744280413147448549383),(565,12027736550504854511622),(566,54172044679000361373051270024059551785),(567,13503584177088541343790),(571,113263121064070),(572,4645206652204947395214702049173637),(575,12987016785232857866257),(576,905316444572688532),(578,311310629902101341453845183913759392609600604758999081),(579,66497856775238581711151237),(580,169880452505629),(581,17281748995341499385625023305551626248),(582,3481897),(593,15053020595190753755202),(595,9798992004),(597,76171182104325591764902084),(599,1785012995462370749001016648318984),(600,69823804916398540524421254),(601,3467926510924654703377433573519982802017370132),(603,9408668240539762811033),(604,262470492037476332790977044486),(605,92362802389045),(612,72544109497576525223542984),(613,121509458256004),(618,6383334645262242160775),(620,217897094025069712935210917896),(621,8523301086745326813319),(622,32040297760944462615863302),(623,421991013448925105511676321005409724194866),(624,2194797022970873886977665111516924728768666792544755531808),(631,8781582534722819711121),(633,12101532534548770398276),(636,1260133678297478504902073531202055485161660457),(643,70125261608051102956265608),(644,26296719373020321737285652),(648,14631461010),(649,5132024103121443067320130847703172),(651,106691098178248142907187205),(654,1108013066178961561),(656,29231292883016454315927818154925089878494765498400),(657,127243611874957283077464081),(663,70617529445880925182032778166033260552),(665,12987016783033096470557),(673,1837528577592639554),(674,12986904186994829819933),(675,67298414518853128058190319615947718662),(676,1474612),(679,11806425149670295011345),(683,55616491349509745386070151),(693,9334881263145278742681),(701,76473118411300978417803400),(703,138548264091780),(705,96716463898126237114302493),(706,12544308436059123949573),(708,85771571175457),(709,38387305824817962178428972),(710,107598678076772488547999780),(711,32156604294336873045026813007496458724378644054045),(712,17282012636953367767704285130952876064),(718,14647106643980540108804),(719,567037293304356864596162691204),(720,59489565169092874325779411905010057288),(724,160950945523586523114898718742),(725,19275996696641136275219697265723908132),(726,131404995559591),(729,1071984270166769830),(731,1031423831812808851),(732,32039965665502441481871366),(735,1657456611449176137),(745,1085497268072390852),(749,9076883578784056991945),(752,279807395833728110513388732462),(753,92362802372633),(756,1112515015532159109),(758,6789217066326523355284),(762,30528992903464736673570836),(763,13134604256868827963465),(764,5132016672759537669757548818047126),(765,623994324093810174514053849224),(766,1144046262788087982),(767,2576123542324171682469133957726216),(768,1148555905367113890),(772,10330428911995687477270),(773,93091014604860055328292869),(774,32947139744644019507281964),(779,11843318662559812943920),(781,139102852333772),(782,1080994217999302828),(783,1135039063399170220),(784,1785012995462407642489164067422228),(787,855784545856987271),(789,711616023815725079),(790,115457101795695841719599151),(791,13503584176538181550126),(792,8523301086745796616327),(795,5132071149981424160061995609325730),(796,812122821726039217393512292420),(800,257522661258232974810745610247),(801,1080995317645164718),(802,1144046262788145326),(805,8560113501852780404871),(806,101710597455926),(811,11437373169657520111635),(815,9298190461721243885704),(816,109961364054040),(817,70126110225837436143992964),(822,905320293467455641),(826,14905446628856175190060),(827,16980033590),(828,13577312605488242532429),(829,569516195697485668369336287366),(834,8560113505701406646407),(836,292180447927025258976732454934),(841,55616823417928518548504709),(843,626467786025566774630070681732),(851,84627500849882925092773910),(852,9408965508352879984802),(857,11363487112520941248532),(860,31435797966662247714988040),(861,106690397057849907531161622),(866,8523328117690751852689),(868,30225949719762040749342724),(869,127008090030249),(870,1134995627320746071),(873,21761550277852453192908804),(876,130568674500338610961113136),(878,2150098845719631791801134055735300),(879,8560329682882506645654),(880,1148549311787319474),(885,16913408126),(889,711652314142908550),(891,381157128444737973078116958102556808257544),(892,8560320698774204096645),(893,1769950938648330244),(894,855784546461016217),(895,1531279404817907732),(896,1040432130579267720),(897,1823994134176776196),(898,3318039),(899,1842008532686258180),(900,7748447747163028619411),(901,609136625549358428175966994583),(902,18777130473263230519975806581998821396),(903,1040450824827363480),(904,70126220762169645747806343),(905,864783493203697717),(906,1148555359906357407),(907,419276395221449458094800193338749927718916),(908,574473698252265855907775185030),(909,3318025),(910,3350793),(913,3481873),(914,3514641),(915,5111761502976492949626276965326981),(916,70126220757662197494333593),(917,163),(919,3252503),(920,139098019905668),(921,314456417052422382028715196441),(924,693273020434118520414937350149),(926,3514649),(927,3547417),(928,3318043),(929,1531279403542552601),(930,3416349),(931,9335097462319832735945),(932,1040457421494231173),(934,3350821),(935,18777455028957810503506034980007608328),(936,30830486416546749686530052),(937,13134550210374361489413),(940,3726571095902254342169),(941,314470019239010168961833033769),(943,3547433),(944,14352044320389790793794),(945,14499618272979467206722),(946,3449113),(947,96718234826097957221376017),(948,1819512527466643500),(949,693273020766173429488393814033),(951,6936804533563708219540),(954,3547445),(955,1144019871287582878),(959,3547447),(960,14942340130748496445506),(961,1144046262788169902),(963,628947897750361596845895565510),(969,3547457),(970,11474338740137988890665),(971,172882219891467662819809727017607510868000),(972,3252551),(974,3252585),(975,815235655193903190),(978,34156139297190099395354641),(979,3481929),(980,127008962560166),(982,262473514794756239832910438404),(983,76171182104325591764861097),(984,86871620378757),(985,1139511872942481555),(986,56825896815999337094086801),(987,279804976653788186214161260582),(989,262474119257666047147497807878),(991,70124486727690471911596168),(993,1148522920622301349),(994,628947895979257966596365402260),(995,8560329707621518287023),(996,628947897750361596845895303334),(998,17281748935912820717339926705188552712),(1001,72241877839982844467003528),(1003,31435797993684394429415444),(1004,1032473428561865710277509947433),(1006,1134992872366907445),(1008,3416421),(1009,3481957),(1010,1589826199973724233),(1012,65289410679057909577621637),(1013,2393596711173106243296563449634854),(1014,3449191),(1015,3481959),(1016,96718714441443873669849120),(1018,4624924240484863793642370216673428),(1019,8449437544858776813732),(1020,32946918338680239438708780),(1021,279807697032052747255499005984),(1022,2089306092919866334079714331009046),(1023,59489240650539215899052608955766726694),(1024,215423632314701069900019286047),(1030,3481969),(1031,8560329705973257527462),(1034,71637415024765417651994760),(1035,8560329705973257527465),(1036,1135000025098764425),(1037,8855301951524280041616),(1038,8892375604550803497161),(1039,1026919682966593668),(1040,8560329707622524969126),(1041,77075810226508334890238102),(1042,990879339733262483),(1043,824258248953725061),(1044,12987016785231851560985),(1045,19647332235247982129446937),(1046,127007083372697),(1052,194069708316701),(1053,725163654659670032),(1056,103366375415941),(1057,1080943079768596521),(1059,343045504485529136212718324918204111184005),(1060,1472746904252678210),(1061,86871619674145),(1063,98967322140813),(1065,93696436785893249061896230),(1069,107606942200102012205072461),(1071,1531279404549349396),(1072,5132043907440438895658787904135316),(1073,287236245327382478658266857508),(1079,1108011416911683768),(1083,70126147164357731277897860),(1084,2393581855892524282402703652732950),(1085,55617266207344130883035289),(1090,32039744295566355363577860),(1096,107598678058756990325825572),(1098,1785012996067018162277865350152212),(1100,864791195288018969),(1106,4169419072604134187037),(1110,855771350710730775),(1114,71939646596753318401589398),(1115,2150158273491163044391430960373764),(1118,4624934140076169162931527503552660),(1124,85772108734599),(1127,1135016517638963332),(1129,99136086640982995342229512),(1130,70126110225834137407889544),(1132,227807566105550905620778106900),(1134,227807566105550905620778090504),(1148,138550881624088),(1159,1878041181351747609),(1165,9076653869361651949718),(1166,6936804533563372576901),(1167,1062975419631083653),(1169,3023205),(1171,3383639),(1172,70126147164342885991891080),(1173,3383607),(1174,9076694401758298259591),(1175,279804976653788186213557207060),(1176,12416393268),(1177,131401304367238),(1178,1071984270166614182),(1179,84628017358724685541613588),(1180,14093884496544566927422),(1181,544759509646406076895413289100),(1182,15975132598552018321433),(1183,93696289450634738238152726),(1185,1387138925356941337),(1186,3383679),(1187,689133764974657566),(1188,8781695141208258961583),(1193,62870046267194771252543621),(1194,1032256),(1197,9408668240539762811030),(1198,9408668240540568117398),(1199,3416405),(1201,3514721),(1202,2892097),(1204,628946084029577244935070228630),(1205,3137857),(1206,8523224525002509770911),(1207,2393604140929220610521119093817382),(1209,1112492474403037332),(1211,8523251547150365376681),(1212,6752283043033209102486),(1215,118760746180777),(1216,262470492037476332793191841836),(1217,74355727132375419045724295),(1218,846777897163399315),(1219,135253420482713),(1222,257519336712197518729844883464),(1223,14564261913),(1224,8560262140434176327816),(1225,9076843046387410083975),(1226,3416373),(1228,810742502202318983),(1230,26598877081480082248466452),(1231,119307279974472),(1234,5111702065834015653545581921583238),(1235,8781695141206178586793),(1238,1148522920622260386),(1239,279807093712962683995903361056),(1240,35062243366094560861356052),(1241,3514709),(1242,26598877040946585889177620),(1243,1044936279962443912),(1244,3383655),(1246,1139531666702352538),(1247,1878064822462644292),(1253,63477898215840277688793395428265082942),(1254,314456417236916848212670988320),(1256,127008962707640),(1257,1974358),(1258,1581142),(1259,47283094069277),(1262,53198639728292136364343429),(1263,7969822190145161560073),(1265,7010478904473088565390),(1266,16913072217),(1267,846777897163235461),(1270,65288783422205409042309253),(1271,2629929),(1273,108202698242201285109932073),(1275,1022420481855627428),(1276,11806488200064675479583),(1277,3449161),(1279,609126650177158998776142250116),(1281,76171182117838041390874820),(1282,1878056576125435972),(1283,1139514621721690274),(1284,3449129),(1285,1022418282630906004),(1286,15680241429891131244592),(1288,93091568025198314727579684),(1290,1135007722082852996),(1294,16912728151),(1295,1245208),(1296,4280059004650214948896),(1297,70124486732194071404748933),(1299,9335097462319832735908),(1300,93696104730989123407880230),(1301,8449437547608159715461),(1302,11437553318590417379366),(1303,1139514621251829917),(1304,9076874545743393079471),(1305,9224412492627606724791),(1308,1867876),(1309,28317776302989068642133190450579977017154502541316),(1311,732894659137843769623208861734),(1312,77075810226505036154028182),(1314,186922882736157),(1315,9076626847213997645974),(1317,8560118005450527875111),(1318,108203214782563847118823462),(1319,287229897654938536393492840468),(1320,8523251547150365401238),(1321,3514697),(1323,2292130184725032029736488273231880),(1324,1531279404817907785),(1325,828761849185280148),(1326,1787965337157812228),(1327,1785012996066870552296478654775316),(1330,1878064822194044948),(1331,846777897297813668),(1334,1148555360443285615),(1336,9076816013242291151026),(1339,89464680070542517336350758),(1341,6789226074074929946774),(1342,100617461989524),(1344,77075810226509984157679766),(1346,1783483730447679532),(1347,9408979012556504359090),(1348,1572928),(1350,14610298737421724516418),(1351,38386641647448567889256473),(1352,14647012062339038109700),(1355,99136086627472196929921094),(1357,17114824816),(1359,1032304),(1361,35062095756106574680268820),(1362,2531609),(1366,11843318661460032618513),(1367,1135039057156775977),(1369,11363446580124630417433),(1370,93696436785892698970439705),(1372,104465887043719),(1374,99437395542479395497345032),(1377,103366375415972),(1379,104465887043734),(1380,9335097462319832473764),(1381,841869352861222924866036629524),(1382,1135007172259405847),(1385,1531287650886590532),(1387,8080529675635695730830),(1388,1878064822462644244),(1389,17047715927),(1390,84628054247701536751951879),(1392,1531287650886197268),(1393,12544920962998284779540),(1394,12544920963000499601496),(1395,138553767559237),(1398,2072640),(1399,8052809885670516225224695043317785),(1400,1144046262788145329),(1401,96718234826097957221507104),(1403,3023129),(1404,212945636025492529259076435972),(1405,1531287650886230036),(1406,62870636594536924620849285),(1408,7010591510957722427527),(1409,93696104730989123407650835),(1412,12101519019901194674201),(1415,13208440776058035019846),(1417,1585329197147594784),(1420,115463853326510728799461423),(1421,6936791021115223023769),(1426,11437233557518913232918),(1427,84628054252205136379322373),(1429,2150158270771006118223683948429316),(1431,1148556456263868446),(1433,12544308438262710738963),(1435,17281748935912820717339926705188536328),(1437,14093884494345342009403),(1438,119860593524822),(1439,2109531549725297279084583350173704),(1440,1148553160883462334),(1442,130869466852459754039721992),(1445,1824027675187576898),(1446,1783495278541242434),(1447,14093884496544365264951),(1448,17281748935912820717348933904443293704),(1451,2393485284176568275008928950255638),(1452,70126110225834137407783044),(1453,609136625549358428175966994566),(1454,594281344524441472323684532360),(1456,1148548762434330850),(1457,515044718053547161499015979150),(1459,65288783476248604302254213),(1462,7969822189595405721735),(1463,1376296),(1464,279807698175872491310692040736),(1467,1878056576125435977),(1470,55616491367525793297211525),(1471,129757876101316),(1472,3691814546196360548097185681571974),(1473,1040457421293019271),(1475,609136019573626447386241253544),(1476,15973802213),(1482,1531279404817784852),(1485,12617969311017995788313),(1486,1126026915805282482),(1487,306275562933133334),(1489,84628054292745229137264660),(1490,67),(1494,11363487114170745634845),(1495,846776247694598292),(1497,55616823417926319323906193),(1498,11806208975238511009809),(1499,2353039321721917269672125079879748),(1500,96716463925156082222342169),(1501,1837526928325197890),(1505,111225344864159681416273961),(1506,15680241429891399680048),(1510,2352920464969264934159934936031252),(1511,127557845835929),(1512,89466672332408328712167432),(1513,70126220762173494038659208),(1516,8523224525002509721750),(1518,125907571761305),(1521,262474118261451783078127394822),(1522,103367511405016790554042387),(1523,846777347407683732),(1524,69822882502617717389164677),(1530,1040457421293019305),(1531,86871082803233),(1532,1842008535035191302),(1534,6789194545579406041221),(1535,125908578394281),(1542,9335097462319832539309),(1544,54710129053215347442876561),(1550,127557845835945),(1551,2941281),(1558,2080926),(1564,16979460182),(1565,917590),(1568,252559716987521837668862312452),(1569,92363339276341),(1572,127007083389081),(1574,1026913079789002789),(1578,619027450555899340452879679642),(1580,178283314408939000453610389508),(1581,65288783422203759506407569),(1583,13577312605488242303024),(1587,8560118009301034123397),(1591,1783483732394082370),(1592,7010587001310781128854),(1596,8412530496426800914457),(1598,732891939054749636707565772808),(1600,1112492474403037317),(1601,7969822190145161552008),(1608,65893799828924820876370055),(1609,65893467769506650234495111),(1614,15089914069593136472110),(1615,2150190453584401461496005454520324),(1617,11806208975238511067161),(1618,55616823417928518548480145),(1619,1112492474403037348),(1620,732891938021731965830582009881),(1621,126457663250599),(1628,93091014622876103306788905),(1630,65968618583412868917103752189239787524),(1631,14093884494345342033979),(1632,15089828501747556081668),(1634,262474118076930293647676858374),(1636,108203399286036679835312166),(1638,108203214755541699262930991),(1639,63475357754257671850197139),(1644,8276064952579355525038328714477634),(1646,812120101089538250969568321543),(1648,732894659248564768110910160904),(1649,9297848146915528572982),(1651,9298064320797154025604),(1652,1139511323186667673),(1653,111225344855152482161532969),(1655,74357498236005667501957255),(1657,89464347826477860678443013),(1661,732891937394538163724829655047),(1663,138553096519884),(1666,59243416400319521383055493),(1669,14905446628856040955950),(1672,101167217795220),(1673,107598678058758090038738980),(1676,1040457421158785193),(1691,1842008533156143110),(1695,126034796807881184953172045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122a30ec4a50c39 0x13f45e1448b8236 0x234c033846a909b 0x11ae27e85cf152e) (w 0x1ffe3bf87ed0ffd 0x82610480fd166d 0x1c9a42cc2fd1445 0x8742ca8597099a)) (q (w 0x21762ce8c6e8e4f 0x20c2433c0e90325 0x1a6436d88370ffe 0x168642485a08fff) (w 0x29722e9c6110ba5 0x1b9a032c06d00ca 0xfb45a740ad815a 0x1b9e14f81008c23))) (q (q (w 0xdc423f89650ecd 0x25144e5447f8a62 0x1b52298c6251372 0x24fc308465b8cb6) (w 0x13862af84e09093 0x2bf2220c44115a5 0xfb45da486b8112 0x3340f480a890db)) (q (w 0xb4432240a98192 0xfb41b8842290e7 0x15f42ec828c90eb 0xd4267845a851b) (w 0x176647c88a0806b 0x8fa441c96b083d 0x9d411fc3a90542 0x215407b8868910f)))) (q (q (q (w 0x34c1934889914e 0x1dec3b88181026e 0x223634c83ed060a 0x47608e81230db9) (w 0x146c28c84bd0d91 0x1aac2398cee8247 0x16541568ac2897b 0x21cc2d846dd843e)) (q (w 0xedc19a834f135a 0x1c22447c30f0d56 0xd4e187833506a6 0x9344a482d106c9) (w 0x207444747098d56 0x13a41d4801708ee 0x15f4355880f06ca 0xa2400a800f061e))) (q (q (w 0x143c07280df0d02 0xea41a78334911f 0x176c00b434f861e 0x133422d83a98c3e) (w 0xf2c19685970b2a 0x15f435583b714a2 0x39434082890012 0x223c2d8432d8a1e)) (q (w 0x1aac06f832d069e 0x207423b432d8afa 0x16c427485fd002e 0x1804363800f101e) (w 0x15f4187832d0d16 0xa2414580150d56 0x165426683a8869f 0x294419783310b2e))))) (q (q (q (q (w 0xec41a7835301b2 0x64c36083ad0d8e 0x1aac144832d0d16 0xa3a0c9c30f0afa) (w 0x542be824d0dba 0x184c439432d8326 0xa3c19786e50b2a 0x1c241b283610d16)) (q (w 0x5418780d901be 0x16c440784e90326 0x37e355857d065a 0x87c2ca82ad0671) (w 0xa3c1c18a30869f 0xcb42d880df069e 0x15f435580150326 0xcc45154015861e))) (q (q (w 0x29c206fc2230df2 0x12b419c828f0a22 0x165423b83310c26 0x64e00382230df2) (w 0x18dc32d84cb0b25 0x1c243228a070c1e 0x203c2d8805908ea 0xc3c35584bd04a2)) (q (w 0x54398857d181a 0x18f423b880e865b 0xce4503824d1292 0x1c11186f90662) (w 0xcb6187857d065a 0xce430f83cb051d 0x16541988457069e 0x88c37c81930b2e)))) (q (q (q (w 0x25240fc82510872 0x15f435585b10b5e 0x31520c9c015061e 0x18ec4d680e9140e) (w 0x30341968a870d7a 0x64e0c9830f0afa 0x94440783831259 0x15fc187857d0d56)) (q (w 0x37a00ac193002a 0xc3c2be80150706 0x338447940158e56 0x208c3e240df913a) (w 0x129a0c9c30f14b6 0x2152086c10d022a 0x7444e4115803a 0x562ea801483f3))) (q (q (w 0x239a111c1d516e1 0xcb648a88a1109a 0x2dfa19ccb83094d 0x14fa154c3ab0552) (w 0xd3e253833908e6 0xe342ea82fb1259 0x94602c82510d56 0xbee2538339069e)) (q (w 0xaa2128c251094d 0x3fc42b42a9802a 0x23d429488a9136a 0x1b842ca830303fe) (w 0xd9c2ea8b610dd2 0x10fc00a85110afa 0x4c15489d1099a 0x12412884a705f6)))))) (q (q (q (q (q (w 0x4e253872b00b2 0x94626984cf16fd 0x11cc229881516fd 0x15f42ea86a31326) (w 0xbee09f85568553 0x6f2066c2f30199 0x1cac1c84339830e 0xd4e0f48486869f)) (q (w 0x17da079c37301e5 0x1a641fa43658d1a 0xea61bb84d88723 0x18321d6c69f0865) (w 0x1a3444843b18be6 0xde629c837887eb 0x1102219c37b0ed5 0x1a3469f44418a6a))) (q (q (w 0x64634e819088af 0x11321a5c36b0695 0x1a54298436b86e6 0x121e1b7886c889b) (w 0x6920c9cd110325 0x26dc09841a58a76 0x11661ba84588263 0x10da265c72b0bf1)) (q (w 0x17042d544378e56 0x4ae1bd812a899f 0x83a224c1050891 0x1ac104420f8d22) (w 0x134e28f84de8413 0x12ca26cc5cd0a5d 0x2e9400244b38a5a 0x137e1b48520800b)))) (q (q (q (w 0x92137c37704dd 0x7542c740258d3a 0x12162e584848a23 0x33c06382c50171) (w 0x33e31687688173 0xb1642b80ff1151 0x12f421c80e305ed 0x2fd44b48249020e)) (q (w 0x682071c72b0afa 0xd22083c435055e 0x25da157c3050966 0x174a17bc3fd070a) (w 0x1c009438588a6 0x15f45fa825b001e 0x21da007c4a9094a 0x4e2be8d190436))) (q (q (w 0x11c431e87830931 0xf212dc5dd0062 0x13140d081a9054a 0x190c354403d898e) (w 0x165a0d4c2890516 0xd1a144c5d708aa 0x239a152c3a1073e 0x18421d0c8df003a)) (q (w 0xff60e783ed1106 0x1b2a21ac4dd1735 0x3f40ac44998726 0x7447640fd80d6) (w 0x76c35d882882b3 0x76c03c44c786f6 0x25543ee87b680f3 0xe401b859711fe))))) (q (q (q (q (w 0x21c48a8175021e 0x15fc2d386331266 0x1a0c18b82550e2a 0x29ec11580530606) (w 0x6fc053895b12ba 0x22840a089190812 0x21c403b8844810f 0x21c0e181df03ca)) (q (w 0x106203bc38d153e 0xe6c0ba408783be 0x9560dd81851032 0x16ec13d829f04f9) (w 0xd644f288f50002 0x9640a6890d0bb2 0x2cc14780531032 0x61412a810f0afe))) (q (q (w 0x6ec0c38893037e 0xe645d688cc8167 0x3e4438425586ce 0xaac1c589768733) (w 0x52e00487b10296 0x106649384d31735 0x212226ec52b10bd 0x1fcc3f7877f1066)) (q (w 0xbbc43a451f87da 0x173463e41d783ae 0x5de04681768a43 0x1062295c6250eb5) (w 0x12cc39a85d50afa 0x3fc348837911fe 0x235c48683050eb2 0xde6096869f0d46)))) (q (q (q (w 0x1cdc0ff895f1595 0x24f220cc15d166e 0x1d0c2fa87c10ce6 0x14b629c80ff040e) (w 0x1522297c75f0a41 0x19cc3eb45318706 0x6142bf4539936a 0x56c0ec88448aaf)) (q (w 0x1bf20ecc05f012a 0xa7c520458f862e 0x15fc671864b0d0a 0x9fa2c9c33d1126) (w 0x155c0dd45a7843a 0x9520bbc1df02ee 0xc140bb88710912 0x147435886e31152))) (q (q (w 0x149442b811b0a7a 0x1a7c35085291736 0x14f437181768377 0x95608d812d10ae) (w 0x115423c82510079 0x5840b3829b108e 0x77c28e86b102ee 0xf62be84b10a7a)) (q (w 0x2e8c05b8b130971 0x15742b0852903b6 0x1b8c01e416186de 0x21c412a816110ae) (w 0x1e4c39f87cf0a22 0x117c0dd87cb124e 0x14a446b890d0962 0x24542be80db0d42))))))) (q (q (q (q (q (q (w 0x2e24319855d0ac2 0x22e445088cd06de 0x2d7437189e2807b 0x2b5a0b3c6330a7a) (w 0x2e7c2d4887107c2 0x59c42b812d03b6 0x16d421f822b00a6 0x11cc2558cff0e16)) (q (w 0xbac01e89930552 0x1a8445088cd06de 0x18cc48a857d01b6 0x195201ec8b91712) (w 0x146458987f90ada 0x257c40687db0d66 0x1cdc39d873f132a 0x2c4a0b3c69105d6))) (q (q (w 0x48c251895f0fa2 0x2dc59381211982 0x15742b081670c12 0x74442b869103b6) (w 0x545ee88a9058a 0x243437688cd007a 0x1604450852911ae 0x2e2431989150c46)) (q (w 0x2de50e803d91ce 0x2e2431989150b9e 0x2a7a090c5bb1142 0x228409088ff0b96) (w 0x8cc15741218dae 0x59e348869b025a 0x48448385c5153d 0x2f3a090c8a10dae)))) (q (q (q (w 0x48456d41778a7a 0x11dc02c81be8243 0x17f427480b505a2 0x24341358954816b) (w 0xfbc53b41bb91ae 0x1e2c37688cd05d6 0x24640dd8a11132a 0x9561a58d0a83a3)) (q (w 0x1d5c4ca832312aa 0x2434082870303a2 0x746182869111ae 0x280c0c48035033d) (w 0x21c425a81df19fe 0x3b45fc81030946 0x243419183270772 0x1492154c69111ae))) (q (q (w 0x26cc269844110ba 0x1db43b9892b124e 0x2d6a157c69f0a52 0x116c003832388ee) (w 0x7fc1d58595099a 0x112442b82af0552 0xf423d837908ca 0x243406d85d50afa)) (q (w 0xcf4450852911ae 0x1a8c18284bb0d22 0x1594440855d0ac2 0x2eec52c804a807b) (w 0x249c1d68bf903a2 0x1d5c3aa895f1256 0xa4c08280f50376 0x14a446b890d1972))))) (q (q (q (q (w 0x158418284bb0d3e 0x246401e88ff040e 0x12e4508647120e 0x6ee52c85b910bd) (w 0x112c38387bb17c9 0x1a7c5fc89b5089e 0xf940dd8cd9060a 0x1dcc4ca89271366)) (q (w 0x23fc103804b0eda 0x24642b0855d007a 0x235c48689070ac6 0x1a7c09088a10a52) (w 0x191c45484bb0d22 0x41401281d0807b 0x1e541a48691121a 0x4b409a83050466))) (q (q (w 0x4843ca86570692 0x228411986910d3e 0x14a418284bb05b2 0x9940108122804b) (w 0x24ac24689b30cae 0xc9c3b687710ee6 0xb641198691136a 0xd8c1314021860a)) (q (w 0x2abc46681dd0a06 0x2b340e281eb108a 0x48445085290236 0x1b4a025c53d0c8e) (w 0x48e132826305da 0xd242b08bbb0095 0x21c409187551256 0x40c08280f517f2)))) (q (q (q (w 0x8407682c501fe 0x235c48688e7004a 0x8cc34f833d0242 0x12ec01e82d91142) (w 0x8629488a9060a 0x257c012c44118dd 0xbac4aa404b8eae 0x297402582630247)) (q (w 0x158c3fe8449025e 0x48446b890d0042 0xb6445082330d22 0x22a418284bb007a) (w 0x64401240218a52 0x1c0c37688cd0cea 0x118c48c812f0b3a 0x235c48685630ffa))) (q (q (w 0x228411986910242 0x14a418284bb05b2 0x9c3c48318804b 0x19d41a287791256) (w 0xc1448688cd05d6 0x8143818201040e 0x1054217402791ae 0x1a7c09780270097)) (q (w 0xc1425d82d90466 0x81410080250a52 0x3d428d412f9142 0x1bb424e8027087e) (w 0x257c246826700be 0x1de43bd89190246 0x6341a4845f0ac6 0x1a7c090853d025e)))))) (q (q (q (q (q (w 0x12ec16c82330d22 0x239c2f28529060a 0x23fc1028201004a 0x59a012c8a1040e) (w 0x81c0128857058a 0x235c486803d0042 0x8645484bb1142 0x2454012c5630dd5)) (q (w 0x582010c021004f 0x1f2c493873f0f9e 0x3c4022403d825a 0x3f45d1815b0d4e) (w 0x4b41b7869f0a52 0x152c45e412383b6 0xcb41e48809140a 0x23fc44986230c76))) (q (q (w 0x18bc506412f95ce 0xf243f882b10f1e 0x10d209ac2eb0772 0xfc42b803d06d6) (w 0x2434076810d0222 0xfe48a852911ae 0x211409680710f99 0x7fc0ef81e110ae)) (q (w 0x56e450833b117a 0x12343d38b0908d9 0xf45cd81230e76 0xfc0ad839510ae) (w 0x1e043cc8803026a 0x15842b6856f18de 0x15342a9855110e2 0x224c46b890d0a96)))) (q (q (q (w 0x23fc01081210a52 0x220420a86f50dae 0x9448a82eb0aca 0xfe20388a106de) (w 0x1d44022848d19f5 0x2e6c09180f10e76 0xf42638a4f0ac2 0x14a409681db0412)) (q (w 0xbac1b7868d0d3e 0x16cc04e8b80807b 0x117c356829b027e 0x2a5c0bf8175108a) (w 0x77c097805f00e6 0x21c435c87a70222 0x13f452c88a50f7a 0x215c1ca80a511ce))) (q (q (w 0x1594440803f007a 0x23fc20384150dea 0x228429488d7121a 0x241c010833d0242) (w 0x21ea01ec025122a 0x88a01fc3c7043e 0x220401f88710aa6 0xbac37a85650c76)) (q (w 0x22842948893082a 0xf45c486230242 0xe5405288e709fa 0x9448a8021120e) (w 0x2dc56d403f885e 0x241c01e85d508f6 0x76c5a28812808b 0x27441c788cd065a))))) (q (q (q (q (w 0x114473853f00ea 0xfc42b812d06e6 0x9401e8b890c46 0x4844508529120e) (w 0x1cfc49b403d8042 0x2dc440985511656 0xcfc23386411786 0x1ac48688d70aba)) (q (w 0xdcc17581db16a2 0x48401e8233025a 0x29b201fc8a10a52 0x141467f803f0d86) (w 0x264424f884509e2 0xf845a8805f00e2 0x76c48c85a90d42 0x4b446682eb0ac6))) (q (q (w 0xcfc22f80f311ce 0x48401e82330a52 0x11648a88a106e6 0x11405bc6ed15b5) (w 0x3c62298506808b 0x2b636181890159 0x31c19c80a1051d 0x33fc27784ed0c7e)) (q (w 0x2e7c43881e1015a 0x286449849b087e 0xfc50186231681 0x3c405084f1092a) (w 0xf8402f8071108a 0x15942d48b511102 0x1bb446682eb03b6 0x1142b189190d42)))) (q (q (q (w 0x117c096859b122a 0x4841198529067e 0x3cc47385e506e6 0xfe012803d1142) (w 0x1d4c25186570e0d 0x1cd43f084571256 0x1162bc82330e6e 0xfe41738203099d)) (q (w 0x1e143b482b708de 0x1c0c52e8ccd100a 0xd0c2d187070df6 0x24ac4dc83a50cae) (w 0x2862bc82330d3e 0x34dc28c856f126d 0x1ee43ef885b0946 0x157402280fd0142))) (q (q (w 0x190409685650ac6 0x8cc294833f08ce 0x23fc2bc868d06e6 0x48446b890d007e) (w 0x2b8a01fc8a1007a 0x339a022c0ed0222 0x1fd40bd8313011a 0x11a40998878811b)) (q (w 0x144443840ad8d3e 0x2840ef87890f9e 0x235c486801b081e 0x1594440855d0ac2) (w 0x2b43468a9f06de 0x1ac42f288ff0af2 0xfc42b83950a7a 0x842b189190d42)))))))) (q (q (q (q (q (q (q (w 0x48401e88a10466 0x1f4428840a18a52 0x21c43e0895f0f26 0x235c4868111008a) (w 0x46c050829a808b 0x23fc3468045011a 0x14f454f86b10bca 0xfc42b83950a52)) (q (w 0x22042ae85610042 0x158c48c86a10aca 0x5f2046c8a106de 0x21140f28b670536) (w 0x2a7c52b805f00e6 0xc0c51540a1872a 0x46c0b1829b0ffa 0x169460f8574815b))) (q (q (w 0x21c4333855303aa 0x2b40ba8111008a 0x1cc47f884503ca 0x13f452b84f900be) (w 0x15841ca869f0242 0x239c23180a10aba 0x1594440836f011a 0x8cc01f88570ac6)) (q (w 0x14a44508021007a 0x25542b189191536 0x152c1a940218ac6 0x19c29787aa807f) (w 0x15dc1fa404599ba 0x1ef44af87e3090a 0xcb2033c447040e 0x204451f8d0b0576)))) (q (q (q (w 0x1e8c529875f0fb2 0x19c0dd84f30f56 0x41407a80450e06 0x11ec22385f10a72) (w 0x48429488d7121a 0xbac01088b90d4a 0x101c1ba8025122a 0x11645088ff040e)) (q (w 0x236171808b0da5 0x1e4c3af83e504d2 0x41407a87e70fc2 0x14a429c8d1301fe) (w 0x1a6c10383750d22 0x3fc07a808c8143 0x1574218408d86ea 0x1e449740ad8e0e))) (q (q (w 0x2eec3c0871d1a16 0x1dcc4d985190a9a 0x2340568309064e 0x28fc1348561045e) (w 0x14a43c587571012 0x112c10383750d22 0x23617580a1089e 0x327c2a682710fd5)) (q (w 0x26541498519060e 0x1f842c6860712be 0x2212056c691040e 0x14a404680ad01ea) (w 0x113c225869b06ea 0x5ba046c2eb0142 0x15e4046823508d2 0x239c2ee89070d36))))) (q (q (q (q (w 0x235c48688ff008a 0x9448a82eb0242 0x116450840706ea 0x22e42b280771101) (w 0x4ac42b80778042 0x179448388e708c6 0x245445080450baa 0x2772022c407004a)) (q (w 0x1c41ef884503c2 0x8ac5a8884100be 0xa1414582c10596 0x2e1c1ae811b142a) (w 0x10244ae837b03b6 0x1a9445088810766 0xc3c1c18919082a 0x2bba038c8b90a92))) (q (q (w 0x159403840a186f6 0x484294859b00e3 0x2284012891505d6 0x2b60108045080e) (w 0xdec0ed80750915 0x159444083b312ba 0x17744738ae709fa 0xc3c0568907002a)) (q (w 0x246402285490706 0x22e409088a10a52 0x9448a84070042 0x11436b86f4808b) (w 0x1160128407082a 0x23fa056c53d05fd 0x8ac26c89071042 0x1c3439d845f08c6)))) (q (q (q (w 0x22e4294815d034a 0x9448a82eb0042 0x101c0ed837b008a 0x1ac2078c8a100ea) (w 0x14fc07882c50706 0x8445c86a510ae 0xeca078c47b008a 0x5342b1831b0aca)) (q (w 0x22a2079c02101e2 0x3c42b180f300ee 0xf241cc862080ef 0x46c50a88410772) (w 0x1594440896d12ba 0x245417585291126 0xc3c2b18919004a 0x215c0ed88a106f6))) (q (q (w 0x15241c186b10a7a 0x11401088b90d4a 0x1c4203807711ce 0xbac01081210a52) (w 0x101c4508025122a 0x5dc45c40718ac6 0x1dc47380450042 0x2340318b3681e3)) (q (w 0xdd41758529040e 0x2c4c3d6408d83b6 0x257c3ed851b0ac2 0x57410287370e7e) (w 0x15741ba85290e9e 0x22da079c69103b6 0x18242b080fd9626 0x1f044af873f0fa2)))))) (q (q (q (q (q (w 0x15843d641238a52 0x48c28d85190aa2 0x157404680f300d6 0x3c442b82c503b6) (w 0x14a446b890d120e 0x1dc01289150242 0x1c41ba86910636 0x1c1a046c8a1080e)) (q (w 0x3be3d684a301de 0x3bc2a884bf135d 0x3be348855d0a52 0x1cfc3e880fd0c11) (w 0x3bc28d87c112be 0x2434031806b0ac2 0xbac090852911ae 0x22841ba8077122a))) (q (q (w 0x76c01280ff0aba 0x3be0388691080e 0x81c47f857d0831 0x76c07f80ef0e9e) (w 0x245417581210a52 0xdd43488045004a 0x234450840700e2 0x1146248856808b)) (q (w 0x22e403b88e7011a 0x14a400040218042 0x682022c021121a 0x2dfc2ca8035042e) (w 0x22e201ac57d020e 0xcc42c981ff133a 0x2882038c0ed0212 0xc6c03880350a96)))) (q (q (q (w 0x1c9c46688570d22 0xd62be82590bb2 0x20040b180b31101 0x22e40d08369060a) (w 0x944007861909a2 0x10fc23e87af16fe 0x274437186cd006a 0x241c47f8b890afa)) (q (w 0x14a447385c30b92 0x16ec12c85d90636 0x191c37a81b710e2 0x114010804b119a) (w 0x320c4d2400f90ae 0x1a844c3800e806b 0x191c42b804b0dea 0x79450e400f8042))) (q (q (w 0x320c01c88ce80e3 0x1284038848106b2 0x239c048853d093e 0x13c428184fd108a) (w 0x215c02285bb001e 0x9c01082590bb2 0x233417e8844801f 0x220413e81cb0392)) (q (w 0x1fa401a829b00ae 0x2112013c0970386 0x74c01b88cd10b2 0x9c438811903aa) (w 0x14f424083591906 0x9e0e180970bde 0x241c57384fd0c71 0x17ac2ef85e7122a))))) (q (q (q (q (w 0xd647380210a52 0xe600781d5085d 0x1c9c2bf84c90335 0x23fc65280db0afa) (w 0x211444086f5120e 0x7740e585c30b92 0x245402588cd0002 0x9c4738529121a)) (q (w 0x8442b82590bb2 0x3c01c8871004a 0x16ec022400f8636 0x257c26e400f801e) (w 0xd447f88e70f46 0x9e01085e70bde 0x76c25984d30a11 0x233434f8305025a))) (q (q (w 0x30741b383971172 0x23fc35189d10afa 0x1142e185c9120e 0x235c486847b0a7e) (w 0x9c0a686910042 0x137a01ac00f01fe 0x15841f485510f22 0x24dc3448a4f0e7a)) (q (w 0xddc294869f025a 0x1a4407f81db0aba 0xb7c31486548073 0x83c4c087f90ba2) (w 0x31bc3a682870f3a 0x2eec4ca880d0f22 0x1cec39e85510ada 0x24343048a4f0e6e)))) (q (q (q (w 0x8412c852911ae 0x76c2ae8377006a 0x1584348800f01fe 0xc5c393857e806b) (w 0xd408d835f014e 0x159444084091602 0xe2c35280ff004e 0x233401c88b90dea)) (q (w 0x23fc48688d7122a 0x405b800f0042 0x9e0108529121a 0xc0c4bb8565165d) (w 0x146c48c85871566 0x1cdc4ca895f0ac6 0xe2c024811b0c12 0xe42de88b9120e))) (q (q (w 0x2334000837703b6 0x243448a80270096 0x84294889311ae 0x9400780ff0d22) (w 0x15f439380128003 0x170c2e4890711fe 0x3e48a85bb11ce 0x154c44083c710e1)) (q (w 0x14a44498a4f0aca 0x23340ed80010a92 0x17b443840278096 0x4b401380ed01f2) (w 0x91410988b906e2 0xe4c13e827f0492 0x400885bb0a92 0x12c466890d0042))))))) (q (q (q (q (q (q (w 0x22041e786f4804f 0x2434008800f0aca 0x8400085490726 0x84c26d40358096) (w 0xe62f683c7021a 0xd401c815f10e1 0xdc409685651102 0x76c37a85291126)) (q (w 0x4400780a510ae 0x42a48393121a 0xd602588cd0042 0x22e41bf87c317a5) (w 0x215c2dd8027006a 0x2434008800f014a 0x842a483930dea 0x269a013c04b0002))) (q (q (w 0x2b9201ac37f0dc6 0x1cdc139898512be 0x4b425781d90772 0xbbc01a88b906e2) (w 0x25425388450626 0x17c04780850926 0x24542dd8529004e 0x215c0ed86f50d96)) (q (w 0x2434008800f014a 0x8400085490726 0x23fa013c04b119a 0x1b2c013868d0816) (w 0x24340088393001e 0x9e01080010a92 0x247c0d484a50bf5 0x15940538881142a)))) (q (q (q (w 0xa841ef88c904ae 0x27dc4c383c9047e 0x197c350867f1416 0x3c02588930dea) (w 0xe4c13f827b0582 0x241c2de88ff0436 0x16ec2a48915004e 0x243401080010022)) (q (w 0x11fc54088b8806b 0xccc2a983b9055a 0xc4c06c88710b32 0x43442b8845092e) (w 0x25435884a70b3e 0x1a840478085012e 0x23fc10d86f5006a 0x3c01389070b7a))) (q (q (w 0x442dd8893122a 0xe4c02588cd121a 0x9401080010a92 0x2302007c8f50003) (w 0x861e280118de2 0x9612c85e30a59 0x2632013c24905e1 0x13fc22380730b9a)) (q (w 0x23ac1e28855133e 0xb9201ac52703ba 0x7c41d5403995de 0x32a411581ff0f52) (w 0x1d44fd8a0904ce 0x1260ef8358808b 0x12e028899316b5 0x14607480e70d15))))) (q (q (q (q (w 0x188c5e180451015 0x173c17584fd1712 0x15e10a8be8808b 0x1c614786011465) (w 0x3a03bc08f0b4d 0x4f448d408d8de2 0xf4c2a4408f869a 0xd640f2883e814f)) (q (w 0xd1c08d854f185a 0x1dec41989390ce2 0xfb436b869d0f1e 0x9f40fa849e8167) (w 0x168c587822b08be 0x17bc05987ef101a 0xfb43ad889d012e 0x15e42de869d0c4a))) (q (q (w 0x108c556883e8167 0x9aa05bc1c303d2 0x28241a38cf301a6 0x1e2c3c6892b035e) (w 0x172c1b782eb0f12 0x34e18283ed0d32 0x8c400f84fd00f1 0x2034131826919d6)) (q (w 0x27e4446848d0fc6 0xdbc46880d30846 0x1c6c103868f0b96 0xc1422c8d0b0e0a) (w 0xd2c47783ed05d6 0x18145a5401f8d32 0x1164685801f00f3 0x234447783050696)))) (q (q (q (w 0x7e1f6869905d6 0x34e03e839502e9 0x4440ef80bb107e 0xe9c1de88690136) (w 0x2ac068800301aa 0x19242b48c2d026e 0x46c2f086b7197e 0x214c1a38231045a)) (q (w 0x24ac3c586070dae 0xf1442a878f0e46 0x1d8c39687210b02 0x1a642af87610e3e) (w 0x25142b388ef11a2 0xfb417584230f12 0x33a04dc60506de 0x1e0404d86710616))) (q (q (w 0x2344477855f0ace 0x251430386050d32 0xfb417584230f12 0x95422c409b86de) (w 0x26c3c08549060a 0x2344477855f0ace 0x18141f6869905d6 0x46c06880d28137)) (q (w 0x4444958347026e 0x111c23540ab90aa 0x2ac3d0882d11be 0x21540e188ed0ae2) (w 0x23bc3b1872d0f36 0xfb4295869911a2 0x20fc0e5860506de 0x15240ea886903ba)))))) (q (q (q (q (q (w 0x159c04d81db003e 0xc0c5d740ab8abe 0x152408883d90156 0x75442a801f10d2) (w 0x26e04d88f503b6 0x2ae325881f0d09 0x205dc39b1949 0x33e4798001803a)) (q (w 0x21a454781e310f9 0x22e2068c1c31162 0xa1401d40d38cee 0x185c212403b8c8a) (w 0x233400e864c81ab 0x21a40f0887c81cf 0x3be29d804481d3 0x2e72078c23d03e5))) (q (q (w 0x3f636180f38a1e 0x1c411280e518e1 0x2dfc1d58619135a 0x118407e801708a6) (w 0x542ea857d01b6 0x13942854017862e 0xf040f0886880e3 0x15a406a80c510fa)) (q (w 0x13c428687c705a6 0x12742fe88f704b6 0x542a486e90942 0x3c3a380310c46) (w 0x17545bf86030afa 0x10cc57b865481b7 0x21f2072c2eb0a06 0x1cfc0f08ca30072)))) (q (q (q (w 0xefc40988690f26 0x234406a86550782 0x39441f81db05d6 0x3a201cc0ff0a6e) (w 0x1cfc3ba826f0142 0x28634888d10f26 0x2a3405087c10a35 0xe427d84f50f5a)) (q (w 0x124400685410546 0x11ec20a870f0b5a 0x76c468801b1886 0x14dc072883f0d22) (w 0xeda006c62301fe 0x35436084010772 0x13c4282828f0c8a 0x342da849b049a))) (q (q (w 0x14dc06d80e5107e 0x45417581db01fe 0x884016860303f2 0x11541448b7f109e) (w 0xc431185810d46 0x17543a3801d0e56 0x1524621857d001e 0xea4434400d802a)) (q (w 0x324065805f03c2 0x26c426087f88037 0x20fc28180e50abe 0x7fc427829f0036) (w 0x63c14782911592 0x19143c184d709da 0x15a443e814506fa 0x76c07f86910a6e))))) (q (q (q (q (w 0x7e408a88d111ee 0x1cac311857d0b02 0xc5c00a8549003a 0x1a5c253843f002e) (w 0x1cac0188015001a 0x15f42ea84bd001e 0x1d2437480e2801b 0x3c2ea800d0716)) (q (w 0x5e2be80f0801b 0x237a00dc53b0cc1 0x310c0fc811501de 0x742a4800d002e) (w 0x23bc4798015001e 0x36069800f003a 0x2b2432282210a25 0x21f40a0816b0dbe))) (q (q (w 0x5c00e88f70ad2 0x341c68bdd0dd2 0x17542be8031002a 0x3c37780d3001e) (w 0x1c02006c08d1512 0x13a42498af10dce 0x1a8c40b85b1085a 0x9241c585df0e56)) (q (w 0x136c0a281fc802b 0x92402b829f0eee 0x1b1200bc68712ee 0xffc18087b108ba) (w 0x9243958429002e 0x25dc3718645094a 0x8a200bc6871462 0xb639582f70316)))) (q (q (q (w 0x364016808d0eed 0x9dc31881fd028a 0x28c4371801718ce 0x7cc05286a30492) (w 0x307400a868712ee 0xb200bc38b0bbe 0x36414f82c30202 0x52c14b870104fa)) (q (w 0x5c4d384730926 0x7cc00a868712ee 0x177c3958c1d014a 0x3c200ac2490716) (w 0x1b8c00bc35d0d0e 0xb6124838b0d46 0x9241c586a3002d 0xc61bb8a5e802f))) (q (q (w 0x22fc46081f71185 0x6aa01cc8c71196 0x15e2ef800d002a 0x1ddc153842b0195) (w 0xfdc01989528143 0x50c013827d052e 0xf440a0816502d2 0x1a1c5ec80570e52)) (q (w 0x17f43c184ed102e 0x1cac01682d110e6 0x177c60e82490716 0xb60068015002e) (w 0x9f401980c707ed 0x5940b489ff004e 0x1cac39483d10282 0x222401840278492))))))))) (q (q (q (q (q (q (q (q (w 0x74425803190aa 0xf8460e85270dea 0x1cac21482d5002e 0x1a8c12485df002a) (w 0x30407080390a92 0x2f9c11487010186 0x5241fb877701b2 0x46c60e85270f62)) (q (w 0x1a8c12485df0852 0x5400b872b047e 0x14040e681548067 0x219441e85c901ee) (w 0x214446588bf1186 0x742c480308073 0x67c2a480390dea 0xac044802914b6))) (q (q (w 0xaac1ff89ff00be 0xcc0a281b50362 0x1cac16a8429047e 0x117c1f085270492) (w 0x138c27580270236 0x307400b805908ee 0x1a8c2ef838b002a 0xc63d986f48053)) (q (w 0x7b2019c38b16c6 0xbdc11480330062 0x26421c81450142 0x9c0148c6704ee) (w 0x9241c5872b0d46 0x13ac27184a5002e 0x542ef8c1d08ee 0xf4429f402780b2)))) (q (q (q (w 0x177c60e872b0872 0x8543944029802a 0x1aa420480290f62 0x24d402c867f004e) (w 0xb44d385b1116a 0xe2c1248015002e 0x177c395800d0d46 0x7ea00bc8b9002b)) (q (w 0x243c3c540279696 0x1a344d88551004e 0xa60ed844709fa 0x5600a8677002d) (w 0x42c09e8413094d 0x21a200bc30f0226 0x74479402d803a 0xce374800e8063))) (q (q (w 0x152201cc01516dd 0x23fa02bc38301fe 0x15a447b4059803a 0xa4c18486e915f2) (w 0x29da04cc78b132a 0xc9c3b8848d17c6 0x108c08e8af90612 0x23bc17581570132)) (q (w 0xefc1dd88f50d1e 0x18c03581db125e 0xae204cc5cb0e9e 0xa4c16d84230612) (w 0x1cf44ca848d0f22 0x172c17587370e76 0x264031806b125e 0x76c2e588ef0e9e))))) (q (q (q (q (w 0x3134475853700c7 0x166c5d280570002 0xd9c0678015001a 0xe406983830a92) (w 0x287c069838701ce 0x9a201cc0d3071a 0x2bcc2118a770086 0x172c103878b0eae)) (q (w 0xf142a4404385d6 0x940068a3880af 0xf9c22c40258742 0xfa035c3070776) (w 0x10c2c88b770772 0x50409e887d0396 0x40c43481e902ea 0x1cc42f883f01da))) (q (q (w 0xbac037806700be 0x45447788c10e26 0x81c223800f003a 0x1a8c2cd85351472) (w 0xe401283a106aa 0x3400a80d3019e 0x70c3044025811a 0x18c460403f8236)) (q (w 0x1bc429385e301fe 0x166c05286b110aa 0x28e410385dd0d46 0x23440068015019e) (w 0x447a8039004a 0x7ba012c01516de 0x23041e28855002e 0x2dbc00086a3011a)))) (q (q (q (w 0xe401280330a92 0x360698015001a 0x5604981e50159 0x3400bc6ef001d) (w 0x21544cf8bce801b 0x127c32e8782804b 0x1ea425882cd009e 0xe62be800d067a)) (q (w 0x2292021c00111ed 0x2e24114404f8a6a 0x135413d847515e2 0x176125805d0e22) (w 0xcdc13f831105e5 0xbec09d84a70432 0x18e04881e51822 0x19e2bd85b70101))) (q (q (w 0x26343d985530059 0x24e00e805f0102 0x24d204cc7e507a9 0x35c58d82450fa6) (w 0x2642a9802d07b2 0x172427e81dd0126 0x7403388eb088e 0x4440318c2c8127)) (q (w 0x18c452802c80c7 0x19c4758093107e 0x2f32031c01d11e6 0x19e348810313ae) (w 0x1dfc2118a4b1459 0xfb42ba87db0f26 0x11c002409386d2 0x6045168327000b)))))) (q (q (q (q (q (w 0xfb434c877f0eea 0x11e1b48691060a 0x5d40cf809d128d 0x1f0407580a183d2) (w 0xbcc1e68187008e 0x1a4413d827d03fe 0x11e00e887d0122 0x61c0d982f30189)) (q (w 0x43c04e86930142 0x9141258a2f0032 0x72c43e80bb008e 0x20fc04881e90126) (w 0xb447984fd0146 0x1524182836900ce 0x10f4293899f00c6 0x10c1f685df0e56))) (q (q (w 0x230437786e9001a 0x3c00e839b011a 0x5d40058946808f 0x17400c400b8122) (w 0x244005810f02c6 0x1bbc37485df0176 0x17643e81df0736 0xc07a885f0e2d)) (q (w 0x257c3a5872f026e 0x2d2c5a6892b132a 0x20fc2a787890f16 0x23cc477825900ba) (w 0x19c01686910d32 0x18c2a4830506d2 0x1cac21e8527133e 0x10c1f68ba50bbe)))) (q (q (q (w 0x230437786e9001a 0x3c00e839b011a 0x15a402385510a96 0x287c00786e90086) (w 0x201c4a28610808f 0x1765db86510cde 0xc141a380050689 0x28b44df8778800b)) (q (w 0x17f401c40638d22 0x3419e86a300b6 0x230202dc5d50afa 0x2345444093803a) (w 0x2961b78b6e8143 0x46c3d483af10fd 0x19c41a283470456 0x70c3bf89450db6))) (q (q (w 0x317c3fd8813100e 0x1a6420a833d0b9e 0xbac2b484e907da 0x28405280330086) (w 0x2b6311800d008e 0x2b4060c56311bd 0x2dba056c0330086 0x2b22056c0ad008e)) (q (w 0x210c06480a9054e 0x2b41ab40c385aa 0x2b601980430c6a 0x2b60568b891471) (w 0x1a8c28e86ef0075 0x2fda01dc5d50afa 0xb4c64887fb0192 0x2bc43c388f30516))))) (q (q (q (q (w 0x1314377864510e6 0x741288b7f11be 0x3c30d81f90c2a 0xcf435183230096) (w 0x10c1f68047014a 0x287c050800d0066 0x188c2ea857d015a 0x33fa056ca391712)) (q (w 0xe1437a40c78c36 0xe427480c70e8e 0x1054023857d1712 0x164064c5dd0142) (w 0xcc0568a1f0a7a 0x2b429e80c911d6 0x26f202cca1f0066 0x3419e86bf00a2))) (q (q (w 0x3c256803b0d9e 0x1642be85d50a3a 0x287c29e80330d46 0x2b651c8b89008e) (w 0x69c016869102a1 0xa2401b81ff109e 0x1b3c056850f0876 0x1afc01d83fb00a2)) (q (w 0x11cc2a48305001e 0x1a8c29e80390a3a 0x11c052872b067a 0xcc021800d07da) (w 0x1642568a1f0142 0x28e45c485d50afa 0x15f425483e2806f 0x10c28e816d0baa)))) (q (q (q (w 0xc8c0038a1f0066 0x28e42be85d5006e 0xcf40238059095a 0x20fa01cc6a3001a) (w 0x1e3446f88f30a46 0x2fda01dc4230ac6 0x30c01d81c3016a 0x1c422f80550152)) (q (w 0x3034307878715e2 0x7e422d83e316fe 0x1c01c8527001e 0x1a8c01b83230096) (w 0xfb402380a5067a 0x28400680330086 0x16425484ad143e 0x28e45c485d50afa))) (q (q (w 0x4141ee82548067 0xe8c22c806f01ea 0x14d45d28305040e 0xde22383ed0d32) (w 0x2a8a01cc5350745 0x13c46f403b83aa 0xcc37480430ac6 0x237a025c0a1001e)) (q (w 0x4442a4801d0072 0x3b4052804b005a 0x11c00680a103f2 0x1bbc018800f0066) (w 0x2dc4ef4031801e 0x7fc1f6809b00de 0xe54374856b0086 0x3402380a50a92))))))) (q (q (q (q (q (q (w 0x1bbc47982eb0066 0x1ba402140398142 0xb401c803700ab 0xbac02584470a6a) (w 0x446f88ef11e6 0x28405281f906aa 0xcc2c0800d008e 0xc6018800f0dde)) (q (w 0x44445e854b16ed 0xe541ec88091076 0x33ac3d28569005a 0x26c27e804f0a92) (w 0x7e42e68581003e 0xcc46f8c39088e 0x11c018800f0a4e 0x3c00e80a1001a))) (q (q (w 0xc650f800f00aa 0x7444e801f11e5 0x11c00686ef0066 0x3c37480430142) (w 0x15244168114803f 0x7e018800f003e 0x129c35f831301e5 0x1d1c127863d0c36)) (q (w 0x15f45c486f900b6 0x177437486ef0932 0xc400e80208063 0x3c24c801f03f2) (w 0x4b431540218a92 0xce63c889c8063 0x166c44e81f90079 0x1144604037801a)))) (q (q (q (w 0x7c44c803311e6 0x6c00e800d067a 0x3c37480430182 0x8401b801f029a) (w 0xb5a00dc5490932 0x1e441c88ca305c2 0x2e9439a873d128a 0x6a010c1db07da)) (q (w 0x7a00bc017011a 0x6e23d8017131e 0x2d3201bc37316dd 0x120c3f1806506ca) (w 0x26c43de811f09ee 0x2e945ca88d911ba 0x3201cc68d088e 0xce2a4801f0066))) (q (q (w 0xf6007801d1871 0x2b745938d371979 0xe444c04045974a 0x159c17382df0c9e) (w 0x157c589857510ea 0x1f443c58ba503b6 0x17540194047905e 0x1b2428a404b8bbe)) (q (w 0x2b745938b130cca 0x1d944b18b030c22 0x1e343c8892b128a 0xbac31188750f12) (w 0xcc44e85811712 0xfb434c81db06e2 0x1bc4460804712be 0x6c007801d11de))))) (q (q (q (q (w 0x7c00b8527007a 0x9143df404f801a 0x281c075876e80b3 0x15ec475868d00b2) (w 0x28c41f804f012a 0x10c02383ed12be 0x1cac29386af0dd2 0xdc401e88df11de)) (q (w 0x12c37888c1001a 0x6c007801d0a92 0x2eea00dc01f002e 0x842b38b4d008a) (w 0x2e24460862303b6 0x23bc019889d0aa2 0x345d28037003a 0x6c00b8527003e))) (q (q (w 0x125c00940218de2 0x4e2bd8d19005e 0x19fc578861d0da9 0x11cc10985b50b66) (w 0x129c12584db0c62 0xb41ec87b3123a 0x152c01e86470d46 0xe4c009801b0aa6)) (q (w 0x14fc2a480170bbe 0x1b5c00b801f029a 0x4e00780550042 0x6f200bc25f02b9) (w 0x49443e81c1007e 0x1db43b9892b0e7a 0xb4c1d581ff1286 0x1e1c3228873091e)))) (q (q (q (w 0x1a8c59e86bf00a2 0x74006836d067a 0x1d1c5c480550dae 0xe8437785dd0afa) (w 0x6e009831b003e 0x46c0df8ae101a1 0xd2443e88c107c2 0x26cc0928a2d1452)) (q (w 0xcf43b687731256 0x1a4407f836d060a 0xf8445640218d32 0x494514834910fa) (w 0xbe34c836d060a 0x219c0178a650ef1 0xeac564843f051e 0x8ac0108ab303fe))) (q (q (w 0x11c4276863d0f52 0x1a8c2be8b890036 0x3fc293836d060a 0x222c00680550d22) (w 0x7c1d085dd003a 0xb74542401b8026 0x47c0948a9118b2 0x2e8c43a83bb02ba)) (q (w 0xa6437888c103b6 0x84455982930c16 0x24ac4ca873d0f12 0xc145d287790efa) (w 0x23ac07f800d06da 0x8600f8013003a 0x159c4af8bbb0dfd 0x1c1c15988750f16)))))) (q (q (q (q (q (w 0x2ad458181291882 0x23040ed83ed0302 0x166c149860b0de2 0x3fc1b68305174a) (w 0x74475800d0d32 0x3312017c01f0026 0x5741df8b1904ba 0x2ad420f83bb10ea)) (q (w 0xdb418281db07da 0x166c09480110067 0x1db44a2800d01fe 0x26543c587730e7a) (w 0x15400d8021005e 0x7c009801d11de 0x60400840378a4e 0x15400d8021006e))) (q (q (w 0x4c00e800d11de 0x11ec29f401b8a4e 0x6e00f814d0036 0x1ea4136899904a5) (w 0x3419e84e90c7a 0x31a01bc0130636 0x182a01ec5590ab6 0xfe0368739154a)) (q (w 0x17242df892306c9 0x15445488b4d1216 0x1a245d28039007e 0x3fc1f6836d0d32) (w 0x9a01cc30503b6 0x19439c873d0f22 0xdb45d28b4d1522 0x28b201fc11f03b6)))) (q (q (q (w 0x1db4158892b198a 0x7fc01b89430c8a 0x1ba402186ef0b36 0x1bc41ce828d04b2) (w 0x4c18d800d067a 0x7c0a6801b13a2 0x331415887c8806f 0x5a022c59b0456)) (q (w 0x15444ca873d007e 0x18c3bc877d05de 0x10fc0228a290e66 0x47c09480370756) (w 0xb1c41586890776 0x23cc46081db07da 0xe7434c825911de 0x2e2437486f10086))) (q (q (w 0x1a8c2be85d513a2 0xdb4182833d174a 0x53418d801d001a 0x1a4407f801b0dde) (w 0x5e00f85370026 0x251439e878b0065 0xbc3b68773132a 0xe434480210252)) (q (w 0x3fc2cd81db07da 0x5c47588ef0a6e 0x4c00e800d0d32 0x1ba402186ef003e) (w 0x3c00e86f11182 0x3e1c98548801b 0x2ee2009c37107f9 0x82c431401786e2))))) (q (q (q (q (w 0x168200dc2e70c0e 0x203400fc5670cf2 0x1a543b687711372 0x862de85790c4a) (w 0xbe34a84271459 0x151a019c39b0165 0xcc08a80ff1606 0xda4182802f0472)) (q (w 0x16f43128695174a 0x25fc33b83ed003a 0x23543318caa805f 0x2544b98c8104fa) (w 0x107c16a883f0772 0x76c1b88ca303ae 0x32ac5ac403787da 0x19b413e82190cc6))) (q (q (w 0x25c1c985ef001a 0x7fc03c88628073 0xb5421083b9194e 0xc7401681d50072) (w 0xe4c3588037022a 0x17bc006802f0a92 0x1a343128ba50b02 0x19dc1f6801d11de)) (q (w 0xbe3bf879312fe 0xa7c1808b6d1859 0x2ebc65382b10f3e 0x75421083b9057e) (w 0xc7401c802d05aa 0x1ac433e8037022a 0x1b5c2f7800d0726 0x23bc3238581082a)))) (q (q (q (w 0xde4bf867707da 0x7ec01981db0229 0xbc01b854906d2 0x23bc4bf86770f26) (w 0x204c00f402f803a 0x23bc010802f0fe6 0x1b5c37a8ba5003a 0x1a5405084150c8e)) (q (w 0x7e2de85790c4a 0x2df2010c2330569 0x1382017c1e10282 0x1cd439f89b90fb6) (w 0x4442a440338c4a 0xe65638548806f 0xfe0e08199037d 0x1522021c3130a91))) (q (q (w 0xcbc13e40459082 0x84c2a4404784f2 0x13e19985488097 0x1522028c91b0a91) (w 0xcec2a44055866a 0x16e48e854880b3 0x1522031c1130a91 0xe042a440658432)) (q (w 0x1c6187854880df 0x152203cc32b0a91 0xf2c2a4408d8622 0x26e10d8548812f) (w 0x8a2050c21f0a91 0xf642a440a98636 0x2ce1eb8548815b 0x152205aca670a91)))))))) (q (q (q (q (w 0x29f42a440b79586 0x30e28e85488183 0x1522063c9e70a91 0x291c2a440c9940e) (w 0x33e4fb85488197 0x1522068ca0b0a91 0x103c2a440d39572 0x35e5f3854881ab)) (q (w 0x152206ccca70a91 0x21842a440db99d2 0x38e1a7854881c3 0x1522072c56b0a91) (w 0x1ecc2a440e78af6 0x8e011854881d3 0x1522075c6f70a91 0x4342a440ef8326))) (q (q (w 0xd601a854881e3 0x1522079c8270a91 0x1e7c2a4408f811e 0x2ae18d80aa81eb) (w 0x5d2023c0470a91 0x3d207ec389027a 0x4060bc817d0106 0x5f408480830031)) (q (w 0x62041c7e902f2 0x234a082c147028a 0xb7c3994107957a 0x145c589410b846e) (w 0x1c0c2b38b4b1776 0x47c0948d0b193a 0x9a086c6891056 0x111408341118f26)))) (w 0x28ec4c080fb00da 0x24ac4a28b030722 0x159c18285c30d3a 0x3ee312853b0abe))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,87),(2,51509978373943148145705046770419171349),(5,2821343746672686279717071505851907897241026590),(6,231),(7,12416524340),(8,16979247168),(9,314473646274561299195126587417),(10,905324141086974097),(11,96716463925156082155233305),(12,80273342496854),(13,287236245327359959558202499117),(14,2072663),(15,534850851729291430068275159112),(16,732894659211671279964430606372),(17,76471347276163675183022132),(18,1044935724635848728),(19,53171695977222786895214226029603627040),(20,1416251145350862519092619936021870195962486804),(22,16979820572),(23,55617339926762582415908997),(24,86865109786647),(25,25669038763576143877838059732811852000971016650784),(26,564566245534435753854857715729),(27,86321931657268),(28,104465886789684),(29,35062095756106576894861332),(30,139103053660317),(31,7010478906672111853710),(33,12013690932),(34,103366375022644),(35,70124191552762044386181172),(36,7416352313389977116822),(37,95119098552372),(39,846777896962129972),(40,9076653869361651695668),(42,846777896961998900),(43,8412102642917127299097),(44,846777896022474804),(45,6936804526965497307188),(46,172882718493960285385667454614096216334391),(49,84122639835188),(50,92919806599220),(51,25994303477698076277620765),(53,38387121307833780555612201),(55,101717107744820),(56,12282388532),(59,70126147051758943091368069),(60,103915862532148),(62,689131017068421206),(64,761192459464155222),(65,534850852282842395259876589654),(67,8080529675635695755414),(69,11806208974138999382033),(70,12550823988),(71,609135717342171543727269134388),(73,16980115520),(75,139100906020916),(76,3726656682438458613777),(77,125905424130100),(79,76773873955536453938405523),(80,125905692565556),(81,34155549001375342240661521),(82,92363339276343),(83,139101174472756),(84,1026915284114505781),(85,574473093752404004852573700149),(86,139100905775156),(89,139100905906228),(90,846777897297674292),(91,103366375276596),(92,515045321926098099812703469702),(93,6235715655576511996049),(96,100616321007668),(97,1108013066178732084),(99,846777894210412596),(100,1139514621251829812),(101,9076626847213594787892),(102,515039277629059442638784151688),(103,1022420481855488052),(104,1022418281489924148),(105,104465886666804),(106,65289410679057909309022260),(107,846777346602205236),(108,1112492474402897972),(109,1139511321576022068),(111,6004187504678473161947400724856840),(112,5132043907440438841610644371963956),(113,9335083936123962204212),(114,9334881253798960111668),(115,76473118411300977612226612),(116,1139511871331786804),(117,381157128444737966426405368446242491932680),(119,74356022284786945529905204),(120,86321663098932),(121,824251650474549300),(122,689132665597247540),(125,2531777676515951591992832263775638476175502131592931049497),(126,453137137397975134398743347286),(128,534850852282842393060651483188),(130,824246153117728854),(133,2576145825244878819315182056243225),(134,778596043165829896812131072100946400640572302445800325145),(136,71947041417684723599980500756063494176),(138,16979787800),(147,6752314572629116993681),(152,4990047224107304998504239606145160),(158,824242854582845526),(172,16980426854),(192,11437553318590417379350),(203,703177750596666467320108105748),(206,2292184663456046368949701737578528),(214,1445719258235076628),(220,1144019871287656606),(227,96718751334932021088870425),(235,96718751551107551914565649),(253,8194885799887981708993058002346016),(262,1108011416911544489),(275,27750028016151047919899036212422778921),(285,262460819745340580137078677510),(304,4169360517561298714653),(320,59848063818106017361830023),(321,32038784983802034472189980),(338,93696104726487173115076630),(351,14905446628856040898589),(355,314471832996512338944708681748),(359,3969690555134157295794631275832246199942234148),(377,837766848812695697),(378,1085469776657326242),(381,55616491376532992417734791),(399,6003850752647250827762087063887880),(400,2408730955851024605776088851593680351941435428),(404,16576921686),(412,7010605009111549714574),(417,11437260579666835849238),(424,626464157218677831915835392145),(429,855785096552431766),(472,4021840609816753848364),(474,819741999438700567),(511,860288145685758111),(513,51083240913905368058355783),(514,96718234826099056733184025),(520,693273020766173422891324063764),(539,626466878998967003452074614941),(545,17614319690372887953074616395503091756),(550,124826276857169123924820030),(552,212949263467218831024366600196),(557,112163609419908),(579,11806488200064608313361),(595,9798992004),(603,9408668240539762811033),(613,626466878998967000702624440470),(618,6383334645262242160775),(624,2194797023793024313923347387180801904798538836626463277088),(655,888879335955602834946219499542),(656,732891031327367257607949852680),(664,12416639028),(665,12987016783033096470557),(673,1837528577592639554),(674,12986904186994829819933),(679,11806425149670295011345),(705,96716463898126237114302493),(706,12544308436059123949573),(709,38387305824817962178428972),(711,855784545185898643),(720,32702515393230615711194873646806616093820554117186),(724,160950945523586523114898718742),(752,279807395833728110513388732462),(756,1112515015532159109),(767,2576123542324171682469133957726216),(772,10330428911995687477270),(784,1785012995462407642489164067422228),(787,855784545856987271),(828,13577312605488242532429),(829,569516195697485668369336287366),(834,8560113505701406646407),(841,55616823417928518548504709),(876,130568674500338610961113136),(889,711652314142908550),(894,855784546461016217),(898,3318039),(908,574473698252265855907775185030),(909,3318025),(914,3514641),(926,3514649),(927,3547417),(928,3318043),(930,3416349),(943,3547433),(946,3449113),(947,96718234826097957221376017),(959,3547447),(969,3547457),(971,172882219891467662819809727017607510868000),(986,56825896815999337094086801),(1008,3416421),(1013,2393596711173106243296563449634854),(1014,3449191),(1015,3481959),(1019,8449437544858776813732),(1021,279807697032052747255499005984),(1023,2576168110282645202702860428959782),(1030,3481969),(1037,8855301951524280041616),(1042,990879339733262483),(1044,12987016785231851560985),(1052,194069708316701),(1065,93696436785893249061896230),(1073,287236245327382478658266857508),(1077,62870636635070971340005509),(1079,1108011416911683768),(1082,96718751334929271772938265),(1091,472950223541155074972583215240),(1098,1785012996067018162277865350152212),(1172,70126147164342885991891080),(1173,3383607),(1176,12416393268),(1180,14093884496544566927422),(1181,544759509646406076895413289100),(1186,3383679),(1187,689133764974657566),(1199,3416405),(1201,3514721),(1205,3137857),(1207,2393604140929220610521119093817382),(1212,6752283043033209102486),(1215,118760746180777),(1216,262470492037476332793191841836),(1217,74355727132375419045724295),(1219,135253420482713),(1231,119307279974472),(1240,35062243366094560861356052),(1244,3383655),(1254,314456417236916848212670988320),(1257,1974358),(1258,1581142),(1262,53198639728292136364343429),(1270,65288783422205409042309253),(1271,2629929),(1273,108202698242201285109932073),(1284,3449129),(1299,9335097462319832735908),(1302,11437553318590417379366),(1303,1139514621251829917),(1314,186922882736157),(1318,108203214782563847118823462),(1319,287229897654938536393492840468),(1327,1785012996066870552296478654775316),(1352,14647012062339038109700),(1388,1878064822462644244),(1398,2072640),(1401,96718234826097957221507104),(1404,212945636025492529259076435972),(1405,1531287650886230036),(1408,7010591510957722427527),(1409,93696104730989123407650835),(1415,13208440776058035019846),(1417,1585329197147594784),(1426,11437233557518913232918),(1433,12544308438262710738963),(1437,14093884494345342009403),(1439,2109531549725297279084583350173704),(1445,1824027675187576898),(1446,1783495278541242434),(1451,2393485284176568275008928950255638),(1463,1376296),(1464,279807698175872491310692040736),(1489,84628054292745229137264660),(1497,55616823417926319323906193),(1498,11806208975238511009809),(1501,1837526928325197890),(1505,111225344864159681416273961),(1506,15680241429891399680048),(1512,89466672332408328712167432),(1518,125907571761305),(1534,6789194545579406041221),(1535,125908578394281),(1558,2080926),(1564,16979460182),(1565,917590),(1569,92363339276341),(1574,1026913079789002789),(1581,65288783422203759506407569),(1583,13577312605488242303024),(1609,65893467769506650234495111),(1614,15089914069593136472110),(1617,11806208975238511067161),(1636,108203399286036679835312166),(1639,63475357754257671850197139),(1666,59243416400319521383055493),(1669,14905446628856040955950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1944083cc9d0a85 0x1f3c403841f1052 0xb9c2b380fb0f12 0x170c0ed810b033a) (w 0xc1427e83ed0c4a 0x41c2ba40fb86d2 0x1a441924107883e 0x2c44ee411381da)) (q (w 0x2c5d9803d128e 0x106c434887d0226 0xb540e181d50396 0x159c083400b8122) (w 0xb7c44e839b0016 0x317c5e18651107e 0x1db43e788070a9e 0x13f446888ef0f12))) (q (q (w 0x41e00e887c8017 0x142089c66b1991 0x108c1e083e100de 0x65a028c2eb15e6) (w 0x42403e406f8ae6 0x2b6208cc17902fa 0xf41a8411d8d22 0x22406284e7015e)) (q (w 0x2260f0809d10d6 0x6144bc83db0f69 0x222c0448019020a 0xf045ab408983c2) (w 0x17bc02340af860a 0x17c12e88df113a 0x54c16a822b0a76 0x1cfc65183430822)))) (q (q (q (w 0x76c07687930efe 0x1bc2ba404786e2 0x26043a085550306 0x2c0c2b48567057e) (w 0x1cd43a2892b164a 0x2e8c1e183bd0e6e 0x23444778537112a 0x11c2af87db01da)) (q (w 0x21a40ed8371015e 0x30ea02fc69907da 0x3433888ed1272 0x108c3c4892b068e) (w 0x2bc023883700be 0x76c1f6869910d2 0xa94141404786e2 0xa5439a892b164a))) (q (q (w 0x14dc44a8ba314be 0xdc40ed88ef01da 0xf04434405f832a 0x1ffc3f7811280df) (w 0xfb451686250ef6 0x8cc1f687fe815f 0x47e1f68796818b 0x47c090c6e911ed)) (q (w 0x234447781d50247 0xbea092c00d11da 0x47c41f8c2d0386 0x1ba447588f70132) (w 0xdc02d80190136 0x21a407480e5015a 0x23bc293899f024a 0xe6c00688ed11a2))))) (q (q (q (q (w 0x5e2074c6ef11e6 0x2b401b805b128e 0x47c43481c30396 0x23444778535024a) (w 0x1bbc479800d11da 0xe6c07486e911ee 0x7c07188ea80b7 0x1ba447b805b11be)) (q (w 0x23cc00688ed01d2 0x77c616405b8dde 0x21a401b86e901c2 0xe6c02d854b0aa6) (w 0xb1c4c0405b8dde 0x15a42b38b3b000a 0x2c11b892b128a 0x23bc1f68625015e))) (q (q (w 0xda434e814d11a2 0x15342a88691060a 0x3447685c30a6a 0x16c37788f30242) (w 0x21f44a38048800b 0x23ac024c5e90ad2 0x267c4c38329003e 0x154c434800511be)) (q (w 0x1bbc479800d11da 0x23ac0248868800b 0xca41f6801f00ce 0x23b446f899f130e) (w 0x7e1828369001a 0x46c14086930031 0x21f405d818108be 0x8ac41f892b089a)))) (q (q (q (w 0x2bc051800b0396 0x23bc1f68625023e 0x170c182836911a2 0x494434800d11da) (w 0x1402d801f0a6a 0x4841cd86ef11e6 0x672002c8f51182 0x237a005c2ef03ba)) (q (w 0x1445886a5130e 0x7a44f6813c803f 0x2040be404998b6 0x30b4412814103be) (w 0x16e2a5855310d2 0x12443481030075 0x111c02d8099107e 0x1ba447984fd0a6a))) (q (q (w 0x23ac34788f50dde 0x22c4460839b17fe 0x98201dc01f000a 0x9d2024cc3b03aa) (w 0x641238361024e 0x222c09e80fd0212 0x26c202dc1e90122 0x10fc43e80678396)) (q (w 0x16c0878d05005e 0x111c033405b8122 0x87401788eb10fa 0x2663748c2c80cf) (w 0x1a142f380a909aa 0x91c1b0831505e6 0x4f407e81090032 0x1a44445805b00ce)))))) (q (q (q (q (q (w 0x244024886903d2 0x22c4352803b0a4e 0x13f4460839b000a 0x23d400f89d311e6) (w 0x19e2b4812080b7 0x3b407e802f10fa 0x12443481e900b6 0x22c401d85270122)) (q (w 0x7c460839b000a 0x142c05c405b91ea 0x27449d84ad0952 0x24003810f005e) (w 0x1ab4342400983d2 0x91c1b0831505e6 0x4f407e81090032 0x274c02d854b0012))) (q (q (w 0x244024886903d2 0x1a94460839b1116 0x7c23d80051162 0x2aa004c03b0a4e) (w 0x206c342405b8d5a 0x1a1c02d85e71252 0x64123862706c2 0x1a941cd81710212)) (q (w 0x26202dc6ef027a 0x23d402d80fd03be 0x14458803b0012 0x1ba404f81a28123) (w 0xd841af8241145e 0x2440408173062e 0x222c2a588f500b6 0x2401d86a50736)))) (q (q (q (w 0x16e00288b1027a 0x2dc4040c6250241 0x1bbc47985c305de 0xec293800d11da) (w 0x20fc27f88c103ba 0x23d402d801f0012 0x30b40a086928013 0xe6c00488f50dd2)) (q (w 0x21a2004c0051162 0xec29380090092 0x260a004c01f1182 0x1c403180f5027a) (w 0x3cc09e80ee803f 0x22c43528009003e 0x164ea839b000a 0x482004c06711e9))) (q (q (w 0x8cc1e08305139a 0x22c400fc00d11da 0x70c1b3838d1262 0x1444e81df10d2) (w 0x2443e81e71182 0x154c01a403b91ea 0x30c37785f0806b 0x1a944584049801a)) (q (w 0x1ba447b80490bfe 0x77c43481c3006a 0x23d40f388c105d2 0x3447685c708f6) (w 0x21f40f2883f00e6 0xd6002889d0012 0xf0429089ef0115 0x21a447580351886))))) (q (q (q (q (w 0x79c46082e903be 0x21f40f2883f00e6 0xd6002889d0012 0x189445884b711ed) (w 0x37c5e1822b0466 0x1e343c78a09101a 0x230462183c10116 0x171c0ef886903ce)) (q (w 0x2274039800d11da 0x79441f84ff000a 0x1bbc479800910fa 0x2f0a024c8f50076) (w 0x23b43c7880d0102 0x16e479889d001a 0x7fc11980b51161 0x18e44e826901be))) (q (q (w 0x196426182bd0761 0x1c9440980bf017a 0xee4031875d0ebe 0x2ed42128583073e) (w 0xba400688ed00b6 0x16e47988f5113a 0xf842a985350f2d 0x1ba404788f700c7)) (q (w 0x16c05288b10d4a 0x160437788f30092 0x171c03984ff006a 0x3447688d111de) (w 0x23040e18005113a 0x20fc0ef886903ce 0x23d4004887d03ca 0x189411340358076)))) (q (q (q (w 0xd842dd88eb0a06 0x1c40128bdd11e6 0x53435286ef0282 0x79c4608005113a) (w 0x2443e81e5107e 0x1ba447b869511be 0x23b447a803b006a 0x171461c403b801a)) (q (w 0x1444e800d11da 0x11444f9404991ea 0x1840348673061a 0x26e40248b3f10a6) (w 0x121c3c485671256 0x22c411980a507da 0x3447688d10076 0x79441f82e90386))) (q (q (w 0x79c4608005113a 0x1ba447b800910fa 0x2f0a01dc8f5006a 0x23cc2dd85030c4a) (w 0x1e3c3778025101a 0xf0400f84251162 0x1ba447b803b1886 0x20fc17488f5006a)) (q (w 0x77c0f288c110d2 0x70c004887d03ce 0x227400688ed029a 0x1bc1904009800a) (w 0x15a443e81410106 0x237c4cf8bdd189a 0x146218009113a 0x2f441ad401f871a))))))) (q (q (q (q (q (q (w 0x50440983e10ebe 0x189443e8bc30016 0xe3400688ed0ad2 0x13fc002889d00e6) (w 0x7c0028c431872 0x21c6498018804b 0x1f44348175021e 0x163c1ad8051062a)) (q (w 0x204c1f0879306be 0x21f45e1819d0282 0x23cc2b484fd0c4a 0x7c012883f0dde) (w 0x2444e800d11da 0x1a941c680051886 0x7c1758c38803f 0x6200fc005113a))) (q (q (w 0x222c17d867b199e 0x5040048005001a 0x2bea00cc38d005e 0x18945e1880912be) (w 0x3b437788f309fa 0x46429386910032 0x21f400a814111be 0x7740e58869107e)) (q (w 0x34476801f03aa 0xe340028009113a 0x2bc61c40158242 0x5445882330242) (w 0x310c44e800d11da 0x30ea00ac8f5000a 0x3447680150b8a 0x16a200ac005113a)))) (q (q (q (w 0x72c1f58233014a 0x46c09e89471162 0x237c4cf810101aa 0x24c4004800d11da) (w 0x227461d82eb002a 0x18c37e4009800a 0x21a40ea856910fa 0x1ba406d807111ee)) (q (w 0x3447688d111de 0x23d40048c3b002a 0x234447781228033 0x23d461d800d11da) (w 0x2429a80191162 0x2b401b80548013 0x7542a98008803f 0x24ac42981208013))) (q (q (w 0x7fc18180210eaa 0x5449880e5003e 0x227411988f51876 0x22c4052800d11da) (w 0x21a2002c0050032 0x23d400880050012 0xed401888b0800b 0x194c14e841c8013)) (q (w 0x1e2c013401185ce 0x26e44b184e0802b 0x14d407f80288033 0x8600e88f6803f) (w 0x24e2012c88706b9 0x18944dc89450226 0x7600e883e8053 0xd7a017c37b15d9))))) (q (q (q (q (w 0x15a4083810507fe 0x1c405a80450142 0x1a9444586e90042 0x14dc31040218a62) (w 0x32c0e780f90236 0xee405680c9005a 0x1bc404982eb0042 0x1a9429886ef11e6)) (q (w 0x293a010c02f1116 0xfb4090402f8cd2 0x1cd4495802f068e 0x3e40e7869d0822) (w 0xbe2a9853706e2 0xbcc47980a30039 0x2dbc04d87f705ea 0x222c11582330682))) (q (q (w 0x154c29b8371012e 0xb40538093005e 0x5640028115015a 0x53c28f401d801a) (w 0x1d54089887501be 0x189401480c50f12 0x1a7447985c505d6 0x21541b8800d11da)) (q (w 0xb612c83ed000a 0x15140368a911699 0x1cf44b1815d02ae 0xc602f8046805f) (w 0x218c11786050b15 0x1894035801b0fd6 0xbac46888ef0d2a 0x3134090868f06f6)))) (q (q (q (w 0x3447688eb00ae 0x215437788f316de 0xd637888c1000a 0x2bcc0ae831f01d5) (w 0x1b643c9873f0ebe 0x14ec27e80750ff6 0xde0ed837b05d6 0x15b45e181111025)) (q (w 0x76c1bd85c50aa2 0x6b4013403b8c4a 0xec5b884fb008f 0x149c010869101fe) (w 0x21f401b88df10de 0x1ba447b86250ad2 0x171446888ef006a 0xdec175800d11da))) (q (q (w 0x1bbc47986a516de 0x2304002885503b6 0x3fc02340218de2 0x2dc427d81db0d22) (w 0xbac2e288d111de 0x21540ed8b6f06f6 0x189437888c1000a 0x3447686ef11e6)) (q (w 0x2dbc46888ef0076 0x1bc4460800510aa 0x3447686ef11e6 0x48400288550a6e) (w 0x482010c0210a62 0x344768233005a 0x1bc44608b6f0dde 0x412010c0211162)))))) (q (q (q (q (q (w 0x22c443e8039008a 0xb61f083ed07e6 0xe425381450de5 0xffc616403581a6) (w 0x11406b804b006a 0x1444588b1016e 0x4459d858a806f 0x20343c488370cf2)) (q (w 0x16f43bd892b0efe 0x26c18188eb068e 0x8c02c80550562 0x222c46888ef0062) (w 0x23b447986250d2a 0x23dc016800f001a 0x84374803706e2 0x230400288550dde))) (q (q (w 0x19e44c040118de2 0x218c3f082e71012 0x159c33285e1059e 0x1a5436d855f1676) (w 0xc62de85790c4a 0x75c5878403107d 0x20c401cc7930fda 0x23ac2538031106e)) (q (w 0x7fc04d80650086 0x16402a82b10592 0x222c46888ef0046 0x1442a800d11da) (w 0x23dc016800f11e6 0xcf40dc80110236 0x8437888c1006e 0x138201dc6e90dde)))) (q (q (q (w 0x3c44348537005e 0x20fc115845f0502 0x258c0eb8a4d161e 0x20c441a87930fda) (w 0x1a5446888ef106e 0x3b41b881db0c4a 0xbe47985bd0af2 0x1fc46f800b107d)) (q (w 0x9dc13a84a70bde 0x103416182c917fa 0x7fc027808d0086 0x1b6c338810b0062) (w 0x234447785bd005e 0x23b447986250d2a 0xb40ed800f001a 0x1442a837111ee))) (q (q (w 0x230401b833d0372 0x83424b845a8017 0x33c5138597018e 0x179c04d80e701b2) (w 0xec00588eb008b 0x8400786e90dde 0x2e008811b0de2 0x110a01dc00f0089)) (q (w 0x13f40ce805d05ce 0x14c01f40458bc2 0x129c042811704f6 0x1c6201fc5ef001e) (w 0x17bc01f80070056 0x13c021804511be 0x1994085803103fe 0x157c59d85670ce2))))) (q (q (q (q (w 0x2344477802f0db6 0x76c00786250d2a 0x21541b8833d005a 0x3447685bd000a) (w 0x90c01c400791e6 0xc425388371062 0xac40ff80650086 0x1c011805900aa)) (q (w 0x2c004803b11d6 0xdc19e80110236 0x222c46888ef005a 0x1442a800d11da) (w 0x1ba447b86ef11e6 0x1bc44608021001e 0x5c4b58030800f 0x414616400987da))) (q (q (w 0x2445886a50196 0x23bc0ff809b11d6 0x23dc00688ed11a2 0x1442a88c1001e) (w 0x2643482b10772 0x1682005c5e70b29 0x16f4008c679008a 0x20342b3800b11d6)) (q (w 0x1adc3c4878f1372 0x5c332866f0d6a 0x22c41f683710026 0x234447780c101a2) (w 0x3447686250d2a 0x1442a81db001e 0x2603280088017 0x26e440685670021)))) (q (q (q (w 0x1ad435b87890f1e 0xdc400980170cca 0x76c312869507da 0x1bca008c5bd0af2) (w 0x32c01283ff009a 0x3c3528241006a 0x744e6401780f2 0x4c008867111d6)) (q (w 0x189446888ef06e2 0x76c007800d11da 0x2b4434800510aa 0xee444580c90562) (w 0x23dc37888c1000e 0x1bbc47980210dd2 0x5c01580248023 0x4445886a50482))) (q (q (w 0x21a4004800b00f2 0x2cc06480ad0562 0x230400383b90da2 0x14445800f0de2) (w 0x23dc01086ef11e6 0x14cc00a40078dd2 0x149c2a98839023a 0xddc46888ef12fe)) (q (w 0x1442a80f703b6 0xddc34a810c8013 0x76c182810b07da 0x1442a88d111de) (w 0x215429b800d11da 0x1c37888c1000a 0x1bbc47986e911ee 0x2d2c40386788017)))))))) (q (q (q (q (w 0x1894685823b0052 0x1e42007c3bb0b7a 0x189434a87890032 0x3a008c5bd0af2) (w 0x9a007c377080a 0x105c11d896f0c0a 0x1a541dd800f07e2 0x1042de85790c4a)) (q (w 0x1ea007c1db06ee 0x71c3b381390006 0x7ec38d8705001e 0x18240ae80410022) (w 0x15e42de801b0066 0x76c1bb86250d2a 0xd7a001c0ff0d22 0x414253808901ba))) (q (q (w 0x21a441f80771602 0x1d9c1f082d510fa 0x107c21285690012 0x1a940ed85ef06ee) (w 0x149c00188eb0716 0x2c46f88b112fe 0x23dc00386f11182 0x23cc01082590dd2)) (q (w 0x23b400288550dde 0x2647788d1001a 0x141405883390199 0x4c41208437007a) (w 0x2541c586a50bde 0xbe413f400f83c2 0xffc0074011842e 0x17bc1c580950022)))) (q (q (q (w 0x1f5425f8bc4801f 0x9c5dd8b131362 0x153c1f88c9d0ace 0x3c41f850305de) (w 0x241e08869185a 0x76c1bb86251116 0xc47580ff0d22 0x237c458897f0a4e)) (q (w 0x1c37888c10016 0x8412c86e911ee 0x1442a86ef11e6 0x23bc468800d11da) (w 0x2be42a58b328013 0x46c02085850996 0x18240ae887d10d2 0x257c3b28569148a))) (q (q (w 0x23ac004878b0f1a 0x149c34880ff0006 0x76c00588b112fe 0x23b446888ef11be) (w 0x96437788f3001a 0xddc37488f70042 0x215400386f11182 0x2ffc4754003800a)) (q (w 0x11ec1bb801f0a7e 0x1442a80fb1162 0x23bc468800d11da 0x23cc37488f70042) (w 0x1c37888c10dde 0x88f50006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h41 h42 h47 h48 h62 h107 h122 h124 h128
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,Z1592,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z175,(R Z3979 u62 62),Z175,Z175⟩,(R u21 Z1044 21),Z1831,(R u121 Z2940 121)⟩,⟨⟨(R u42 Z477 42),Z4147,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1232,Z2030,Z3323⟩,⟨(R Z642 u5 5),Z1423,Z2541,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,Z928,(R Z1630 u64 64),Z2804⟩,⟨⟨Z287,(R Z4032 u62 62),Z287,Z287⟩,(R u85 Z1104 85),Z1870,(R u124 (R u121 Z3026 121) 124)⟩,⟨Z516,Z1309,(R u47 Z2188 47),Z3384⟩,⟨Z719,(R u21 Z1452 21),Z2615,Z3652⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3910,(R u1 Z90 1),(R u1 Z90 1)⟩,Z967,(R u42 Z1723 42),Z2854⟩,⟨⟨Z391,(R Z4069 u107 107),Z391,Z391⟩,(R u85 Z1156 85),(R u37 Z1913 37),(R u121 Z3138 121)⟩,⟨Z544,Z1358,Z2276,Z3447⟩,⟨(R Z776 u111 111),Z1512,Z2651,Z3715⟩⟩,⟨⟨⟨Z147,Z3944,Z147,Z147⟩,Z1010,Z1770,Z2908⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1193,(R u47 (R u37 Z1972 37) 47),(R u128 Z3242 128)⟩,⟨Z594,Z1391,(R u48 (R u47 Z2387 47) 48),Z3517⟩,⟨Z805,Z1553,Z2683,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,Z1598,Z2769⟩,⟨⟨Z179,(R Z3997 u107 107),Z179,Z179⟩,(R u85 Z1062 85),Z1843,(R u121 Z2944 121)⟩,⟨⟨Z486,Z4153,Z486,Z486⟩,(R u57 Z1245 57),Z2056,Z3328⟩,⟨Z648,Z1428,Z2560,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z934,(R u128 Z1641 128),Z2813⟩,⟨⟨(R Z298 u69 69),(R Z4048 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1891 101),(R u121 Z3038 121)⟩,⟨Z520,Z1314,(R u48 (R u42 Z2224 42) 48),Z3410⟩,⟨Z723,(R u85 Z1475 85),Z2630,Z3658⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3918,(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,(R u42 Z1727 42),Z2862⟩,⟨⟨Z402,Z4074,Z402,Z402⟩,(R u85 Z1166 85),(R u101 Z1934 101),(R u128 Z3186 128)⟩,⟨(R Z560 u107 107),Z1365,(R Z2325 u111 111),Z3491⟩,⟨(R u48 Z786 48),Z1532,Z2659,Z3722⟩⟩,⟨⟨⟨Z153,(R Z3951 u107 107),Z153,Z153⟩,Z1015,Z1785,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1199,(R u101 Z1996 101),(R u128 (R u124 Z3291 124) 128)⟩,⟨Z600,Z1395,(R u48 (R u47 Z2392 47) 48),Z3524⟩,⟨Z814,Z1558,Z2689,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,Z1603,Z2791⟩,⟨⟨Z184,(R Z4013 u62 62),Z184,Z184⟩,Z1076,Z1849,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,(R u121 Z1268 121),(R (R Z2112 u106 106) u107 107),Z3337⟩,⟨(R Z669 u69 69),Z1434,Z2567,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,Z944,(R u37 (R u1 Z1666 1) 37),Z2832⟩,⟨⟨Z335,(R Z4055 u107 107),Z335,Z335⟩,Z1129,(R u101 Z1898 101),(R u124 (R Z3102 u122 122) 124)⟩,⟨Z531,Z1331,(R u48 Z2230 48),Z3427⟩,⟨Z756,(R u85 Z1488 85),Z2642,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3925,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,Z1735,(R Z2880 u64 64)⟩,⟨⟨Z406,(R Z4083 u107 107),Z406,Z406⟩,(R u85 Z1170 85),(R u101 Z1939 101),(R u128 Z3199 128)⟩,⟨Z576,Z1373,(R u48 (R u42 Z2340 42) 48),Z3501⟩,⟨(R u48 Z790 48),Z1538,(R Z2671 u60 60),Z3759⟩⟩,⟨⟨⟨Z158,(R Z3959 u62 62),Z158,Z158⟩,Z1022,Z1797,(R u57 Z2925 57)⟩,⟨⟨(R u42 Z463 42),(R Z4128 u107 107),(R u42 Z463 42),(R u42 Z463 42)⟩,Z1213,Z2011,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z606,Z1400,(R u48 (R u47 Z2442 47) 48),Z3568⟩,⟨(R u21 (R u1 Z836 1) 21),Z1562,Z2696,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z923,Z1609,Z2798⟩,⟨⟨Z189,Z4018,Z189,Z189⟩,(R u21 Z1081 21),Z1865,(R u57 Z3012 57)⟩,⟨⟨(R Z510 u106 106),(R Z4167 u62 62),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1282,(R u42 (R Z2140 u41 41) 42),Z3353⟩,⟨Z698,(R u124 Z1439 124),(R Z2593 u122 122),Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3896,(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,(R u101 (R u65 Z1698 65) 101),Z2849⟩,⟨⟨(R Z352 u69 69),(R Z4063 u62 62),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1140 21),(R u37 Z1907 37),(R u57 Z3124 57)⟩,⟨Z538,(R Z1339 u122 122),(R u42 Z2238 42),Z3434⟩,⟨(R Z772 u111 111),Z1500,Z2646,Z3707⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3939,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,(R Z1759 u106 106),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4100 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1188,(R u47 (R u37 Z1960 37) 47),(R u47 Z3231 47)⟩,⟨Z589,Z1384,Z2365,Z3510⟩,⟨(R u48 Z795 48),Z1545,Z2677,Z3763⟩⟩,⟨⟨⟨Z163,Z3965,Z163,Z163⟩,Z1038,(R Z1817 u107 107),(R u121 Z2936 121)⟩,⟨⟨(R u42 Z472 42),Z4141,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1220,Z2023,Z3318⟩,⟨Z614,Z1408,(R u57 Z2490 57),Z3574⟩,⟨(R u85 (R u65 Z868 65) 85),Z1577,(R u37 (R u21 Z2720 21) 37),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,Z896,Z1595,Z2753⟩,⟨⟨Z176,Z3980,Z176,Z176⟩,(R u21 (R Z1059 u5 5) 21),Z1837,(R u121 Z2941 121)⟩,⟨⟨(R u42 Z478 42),Z4148,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1235,(R u48 Z2031 48),Z3325⟩,⟨(R Z644 u5 5),(R u124 Z1424 124),Z2547,Z3602⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3870,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,(R Z1631 u64 64),Z2806⟩,⟨⟨Z288,Z4033,Z288,Z288⟩,(R u85 Z1106 85),(R u37 (R Z1888 u5 5) 37),(R u124 (R u121 Z3027 121) 124)⟩,⟨Z517,Z1310,(R u47 Z2189 47),Z3395⟩,⟨Z720,(R u21 Z1456 21),Z2616,Z3653⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3914,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,Z1724,Z2855⟩,⟨⟨Z396,Z4071,Z396,Z396⟩,(R u85 Z1157 85),(R u37 Z1915 37),(R u121 Z3143 121)⟩,⟨Z546,Z1362,(R u47 (R u37 Z2278 37) 47),Z3449⟩,⟨Z777,Z1514,Z2653,Z3716⟩⟩,⟨⟨⟨Z149,Z3945,Z149,Z149⟩,Z1011,Z1773,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z446 65),Z4108,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1194,(R u101 Z1985 101),(R u128 Z3246 128)⟩,⟨Z595,Z1392,(R u48 (R u47 Z2388 47) 48),Z3519⟩,⟨Z806,Z1554,Z2686,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,Z901,Z1599,(R Z2777 u62 62)⟩,⟨⟨Z181,(R Z3998 u107 107),Z181,Z181⟩,(R u85 Z1066 85),Z1844,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z488,Z4154,Z488,Z488⟩,(R u57 Z1248 57),(R Z2058 u112 112),Z3331⟩,⟨Z650,(R u124 Z1429 124),Z2562,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R u128 Z1642 128),Z2814⟩,⟨⟨(R Z326 u5 5),Z4049,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1110 85),(R u101 Z1894 101),(R u121 Z3040 121)⟩,⟨Z521,Z1320,(R u42 Z2225 42),Z3412⟩,⟨Z724,(R u85 Z1481 85),Z2636,Z3660⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3919,(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,(R u42 Z1729 42),Z2863⟩,⟨⟨Z403,Z4075,Z403,Z403⟩,(R u85 Z1167 85),(R u101 Z1936 101),(R u128 Z3187 128)⟩,⟨(R Z562 u107 107),Z1366,Z2329,Z3495⟩,⟨(R u48 Z787 48),Z1533,Z2660,Z3724⟩⟩,⟨⟨⟨Z155,Z3953,Z155,Z155⟩,Z1016,Z1787,(R u57 Z2919 57)⟩,⟨⟨Z455,(R Z4125 u107 107),Z455,Z455⟩,Z1200,(R u101 Z1997 101),(R u128 (R u124 Z3295 124) 128)⟩,⟨Z601,Z1396,(R u47 Z2401 47),Z3525⟩,⟨Z815,Z1559,(R u124 Z2691 124),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,Z1604,Z2792⟩,⟨⟨Z185,(R Z4014 u62 62),Z185,Z185⟩,(R u21 Z1077 21),Z1853,Z2999⟩,⟨⟨Z499,Z4161,Z499,Z499⟩,(R u121 Z1271 121),(R u42 Z2135 42),Z3339⟩,⟨(R Z670 u69 69),(R u124 Z1435 124),(R Z2588 u122 122),Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,(R u37 (R u1 Z1672 1) 37),Z2837⟩,⟨⟨Z343,Z4057,Z343,Z343⟩,(R u21 Z1130 21),(R u101 (R Z1904 u69 69) 101),Z3105⟩,⟨Z532,(R Z1336 u122 122),Z2232,Z3428⟩,⟨Z761,(R u85 Z1490 85),Z2643,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3928,(R u65 Z126 65),(R u65 Z126 65)⟩,Z983,Z1750,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4084 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),(R u101 Z1941 101),(R u128 Z3200 128)⟩,⟨Z586,Z1375,(R u48 (R u42 Z2342 42) 48),Z3505⟩,⟨(R u48 Z792 48),Z1539,Z2674,Z3760⟩⟩,⟨⟨⟨Z160,Z3960,Z160,Z160⟩,Z1029,Z1801,(R u57 Z2927 57)⟩,⟨⟨(R u42 Z466 42),(R Z4129 u107 107),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1214,(R u48 Z2016 48),(R u128 (R u124 Z3308 124) 128)⟩,⟨Z609,Z1402,(R u48 (R u47 Z2444 47) 48),Z3569⟩,⟨(R u21 (R u1 Z842 1) 21),Z1563,(R u37 (R u21 Z2710 21) 37),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z924,Z1620,Z2799⟩,⟨⟨(R Z272 u5 5),Z4019,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1083 21),Z1867,(R u57 Z3013 57)⟩,⟨Z512,Z1288,(R u42 (R Z2141 u41 41) 42),Z3357⟩,⟨Z702,(R u124 Z1440 124),Z2594,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3897,(R u65 Z71 65),(R u65 Z71 65)⟩,Z957,(R u101 (R u65 Z1703 65) 101),Z2850⟩,⟨⟨Z377,Z4064,Z377,Z377⟩,(R u21 Z1142 21),(R u37 Z1909 37),(R Z3129 u62 62)⟩,⟨Z539,(R Z1340 u122 122),(R u48 Z2241 48),Z3436⟩,⟨(R Z773 u111 111),Z1501,Z2647,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3940,(R u65 Z130 65),(R u65 Z130 65)⟩,Z992,(R Z1760 u106 106),(R u128 Z2887 128)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1189,(R u37 Z1961 37),(R Z3233 u64 64)⟩,⟨Z590,Z1388,Z2375,Z3512⟩,⟨(R u48 Z796 48),Z1546,Z2679,Z3764⟩⟩,⟨⟨⟨Z164,Z3966,Z164,Z164⟩,Z1039,Z1818,(R u121 Z2937 121)⟩,⟨⟨Z473,Z4142,Z473,Z473⟩,Z1221,(R u48 Z2025 48),Z3319⟩,⟨Z615,Z1411,Z2511,Z3577⟩,⟨(R u85 (R u65 Z873 65) 85),Z1580,(R u101 (R u85 Z2736 85) 101),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,Z1596,Z2765⟩,⟨⟨Z177,Z3984,Z177,Z177⟩,(R u85 Z1060 85),Z1839,(R u121 Z2942 121)⟩,⟨⟨(R u42 Z479 42),Z4150,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u57 Z1239 57),Z2044,Z3326⟩,⟨Z645,Z1425,Z2551,Z3608⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3871,(R u1 Z44 1),(R u1 Z44 1)⟩,Z930,(R Z1632 u64 64),Z2811⟩,⟨⟨Z290,Z4035,Z290,Z290⟩,(R u85 Z1107 85),(R u101 Z1889 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨Z518,Z1311,(R Z2194 u41 41),Z3397⟩,⟨Z721,(R u21 Z1462 21),Z2618,Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3916 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,Z1725,Z2856⟩,⟨⟨Z400,Z4072,Z400,Z400⟩,(R u85 Z1158 85),(R u101 Z1932 101),(R u121 Z3144 121)⟩,⟨Z550,Z1363,(R u37 Z2284 37),Z3452⟩,⟨Z780,(R Z1525 u62 62),Z2654,Z3718⟩⟩,⟨⟨⟨Z150,Z3946,Z150,Z150⟩,Z1013,Z1774,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1195,(R u101 Z1987 101),Z3252⟩,⟨Z598,Z1393,(R u48 (R u47 Z2389 47) 48),Z3521⟩,⟨Z808,Z1556,(R u124 Z2687 124),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,Z1601,(R Z2778 u62 62)⟩,⟨⟨Z182,Z4002,Z182,Z182⟩,(R u85 Z1069 85),Z1845,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z491,(R Z4158 u62 62),Z491,Z491⟩,(R u57 Z1251 57),(R Z2061 u112 112),Z3333⟩,⟨Z651,(R u124 Z1430 124),Z2563,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,(R u128 Z1650 128),Z2815⟩,⟨⟨Z331,Z4050,Z331,Z331⟩,(R u85 Z1111 85),(R u101 Z1895 101),(R u128 (R u124 Z3095 124) 128)⟩,⟨Z522,Z1325,(R u42 Z2227 42),Z3424⟩,⟨(R u47 Z743 47),(R u85 Z1482 85),Z2639,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3923,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,(R u42 Z1730 42),Z2865⟩,⟨⟨Z404,(R Z4077 u62 62),Z404,Z404⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R u128 Z3188 128)⟩,⟨Z565,Z1367,(R u48 (R u42 Z2330 42) 48),Z3496⟩,⟨Z788,Z1536,Z2663,Z3756⟩⟩,⟨⟨⟨Z156,Z3954,Z156,Z156⟩,Z1017,Z1788,(R u57 Z2922 57)⟩,⟨⟨Z459,(R Z4126 u107 107),Z459,Z459⟩,Z1201,(R u101 Z2000 101),(R u128 (R u124 Z3297 124) 128)⟩,⟨Z603,Z1397,(R u48 (R u47 Z2437 47) 48),Z3563⟩,⟨(R Z826 u112 112),Z1560,Z2692,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,Z1606,Z2796⟩,⟨⟨Z186,Z4015,Z186,Z186⟩,(R u21 Z1078 21),Z1855,(R u57 Z3010 57)⟩,⟨⟨Z502,(R Z4163 u62 62),Z502,Z502⟩,(R u121 Z1274 121),(R u42 (R Z2138 u41 41) 42),Z3341⟩,⟨Z671,(R u124 Z1436 124),(R Z2589 u122 122),Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,Z946,(R u37 (R u1 Z1678 1) 37),Z2838⟩,⟨⟨Z346,Z4058,Z346,Z346⟩,(R u21 Z1131 21),Z1905,(R u57 Z3117 57)⟩,⟨Z533,(R Z1337 u122 122),(R u48 (R u42 Z2234 42) 48),Z3432⟩,⟨Z762,(R u85 Z1493 85),Z2644,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3930 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,Z985,Z1754,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z417 1),Z4088,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z1957,(R Z3209 u122 122)⟩,⟨Z587,Z1378,(R u48 Z2344 48),Z3508⟩,⟨(R u48 Z793 48),Z1543,(R u124 Z2675 124),Z3761⟩⟩,⟨⟨⟨Z161,Z3963,Z161,Z161⟩,Z1036,Z1810,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨(R u42 Z469 42),(R (R Z4131 u62 62) u107 107),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1215,(R u48 Z2019 48),(R u128 (R Z3314 u112 112) 128)⟩,⟨Z612,Z1405,(R (R u48 Z2461 48) u64 64),Z3570⟩,⟨(R u21 (R u1 Z849 1) 21),Z1566,(R u37 (R u21 Z2716 21) 37),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,(R Z1628 u64 64),Z2802⟩,⟨⟨Z284,(R Z4024 u107 107),Z284,Z284⟩,(R u21 Z1085 21),Z1868,(R u57 Z3014 57)⟩,⟨Z513,Z1300,(R u42 Z2143 42),Z3359⟩,⟨Z705,Z1441,Z2604,Z3645⟩⟩,⟨⟨⟨Z87,Z3903,Z87,Z87⟩,Z959,(R u101 (R u65 Z1704 65) 101),Z2851⟩,⟨⟨Z378,Z4066,Z378,Z378⟩,(R u21 Z1143 21),(R u37 Z1910 37),(R u121 Z3132 121)⟩,⟨Z541,Z1341,(R u124 Z2269 124),Z3437⟩,⟨(R Z774 u111 111),Z1503,Z2648,Z3712⟩⟩,⟨⟨⟨Z139,Z3942,Z139,Z139⟩,Z995,(R Z1763 u106 106),(R u128 Z2893 128)⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,(R u47 (R u37 Z1969 37) 47),(R u128 Z3239 128)⟩,⟨Z591,Z1389,(R u48 (R u47 Z2383 47) 48),Z3514⟩,⟨(R u48 Z797 48),Z1548,(R u124 Z2681 124),Z3773⟩⟩,⟨⟨⟨Z172,(R Z3971 u107 107),Z172,Z172⟩,Z1040,Z1821,(R u121 Z2938 121)⟩,⟨⟨(R u42 Z474 42),Z4144,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1225,(R u48 Z2028 48),Z3321⟩,⟨Z616,Z1421,(R u121 Z2516 121),Z3578⟩,⟨(R u85 (R u65 Z875 65) 85),Z1584,(R u101 (R u85 Z2742 85) 101),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,Z898,Z1597,Z2766⟩,⟨⟨Z178,Z3988,Z178,Z178⟩,(R u85 Z1061 85),Z1842,(R u121 Z2943 121)⟩,⟨⟨Z480,(R Z4152 u62 62),Z480,Z480⟩,(R u57 Z1242 57),Z2050,Z3327⟩,⟨Z647,(R u124 Z1427 124),Z2557,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3872,(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,(R u128 Z1636 128),Z2812⟩,⟨⟨(R Z296 u69 69),(R Z4040 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1890 101),(R u121 Z3036 121)⟩,⟨Z519,Z1312,Z2223,Z3401⟩,⟨Z722,Z1470,Z2627,Z3656⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3917,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u42 Z1726 42),Z2859⟩,⟨⟨Z401,Z4073,Z401,Z401⟩,(R u85 Z1159 85),(R u101 Z1933 101),(R u121 Z3150 121)⟩,⟨Z555,Z1364,(R u101 Z2320 101),Z3489⟩,⟨Z783,Z1527,Z2657,Z3721⟩⟩,⟨⟨⟨Z151,Z3949,Z151,Z151⟩,Z1014,Z1782,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z449 65),(R Z4112 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1197,(R u101 Z1988 101),(R Z3263 u111 111)⟩,⟨Z599,Z1394,(R u48 (R u47 Z2390 47) 48),Z3522⟩,⟨Z809,Z1557,(R u124 Z2688 124),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,Z1602,Z2790⟩,⟨⟨Z183,Z4004,Z183,Z183⟩,(R u85 (R Z1075 u69 69) 85),Z1846,(R u57 Z2955 57)⟩,⟨⟨Z496,(R Z4159 u62 62),Z496,Z496⟩,(R u121 Z1265 121),(R u121 Z2109 121),Z3335⟩,⟨Z656,(R u124 Z1433 124),Z2565,Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1653,Z2830⟩,⟨⟨Z334,Z4053,Z334,Z334⟩,(R u85 Z1112 85),(R u101 Z1896 101),(R u128 (R u124 Z3097 124) 128)⟩,⟨Z528,Z1328,(R u48 Z2228 48),Z3425⟩,⟨Z751,(R u85 Z1487 85),Z2641,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3924,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,(R u42 Z1732 42),Z2869⟩,⟨⟨Z405,Z4078,Z405,Z405⟩,(R u85 Z1169 85),(R u101 Z1938 101),(R u128 Z3198 128)⟩,⟨Z570,Z1372,(R u42 Z2336 42),Z3500⟩,⟨Z789,Z1537,Z2666,Z3758⟩⟩,⟨⟨⟨Z157,Z3957,Z157,Z157⟩,Z1020,Z1791,(R u57 Z2923 57)⟩,⟨⟨Z462,(R Z4127 u107 107),Z462,Z462⟩,Z1202,(R Z2009 u111 111),(R u128 (R u124 Z3301 124) 128)⟩,⟨Z604,Z1399,(R u48 (R u47 Z2439 47) 48),Z3564⟩,⟨(R Z829 u112 112),Z1561,(R u124 Z2693 124),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,Z1608,Z2797⟩,⟨⟨Z187,Z4016,Z187,Z187⟩,(R u21 Z1080 21),Z1859,(R u57 Z3011 57)⟩,⟨⟨(R Z507 u106 106),Z4164,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 Z1277 121),(R u42 (R Z2139 u41 41) 42),Z3351⟩,⟨Z693,(R u124 Z1438 124),(R Z2591 u122 122),Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,(R u101 (R u65 Z1692 65) 101),Z2839⟩,⟨⟨(R Z349 u69 69),Z4061,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1133 21),(R u37 Z1906 37),(R u57 Z3118 57)⟩,⟨Z534,(R Z1338 u122 122),(R u48 (R u42 Z2236 42) 48),Z3433⟩,⟨Z771,Z1496,Z2645,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3938 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,Z988,Z1757,(R Z2884 u64 64)⟩,⟨⟨(R Z429 u41 41),(R Z4099 u62 62),(R Z429 u41 41),(R Z429 u41 41)⟩,Z1187,Z1958,Z3211⟩,⟨Z588,Z1381,(R u42 Z2347 42),Z3509⟩,⟨Z794,Z1544,Z2676,Z3762⟩⟩,⟨⟨⟨Z162,Z3964,Z162,Z162⟩,Z1037,(R Z1813 u107 107),(R u121 Z2935 121)⟩,⟨⟨Z471,(R Z4132 u107 107),Z471,Z471⟩,Z1219,(R u48 Z2022 48),Z3317⟩,⟨Z613,Z1406,Z2488,Z3572⟩,⟨(R u85 (R u65 Z862 65) 85),Z1572,(R u37 (R u21 Z2719 21) 37),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,Z927,(R Z1629 u64 64),Z2803⟩,⟨⟨Z285,Z4026,Z285,Z285⟩,(R u85 Z1103 85),Z1869,(R u57 Z3015 57)⟩,⟨Z515,Z1305,(R u47 Z2187 47),Z3372⟩,⟨Z718,(R u21 Z1449 21),Z2613,Z3651⟩⟩,⟨⟨⟨Z88,(R Z3908 u107 107),Z88,Z88⟩,Z962,Z1712,Z2852⟩,⟨⟨Z379,Z4067,Z379,Z379⟩,(R u21 Z1144 21),(R u37 Z1911 37),(R u121 Z3137 121)⟩,⟨Z543,Z1352,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3439⟩,⟨(R Z775 u111 111),Z1511,Z2650,Z3713⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z1001,Z1765,(R u128 Z2900 128)⟩,⟨⟨(R u65 Z441 65),(R Z4104 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1191,(R u37 Z1970 37),(R u128 Z3241 128)⟩,⟨Z593,Z1390,(R u48 (R u47 Z2385 47) 48),Z3515⟩,⟨Z804,Z1550,(R u124 Z2682 124),Z3775⟩⟩,⟨⟨⟨Z173,Z3973,Z173,Z173⟩,Z1041,Z1822,(R u121 Z2939 121)⟩,⟨⟨(R u42 Z475 42),(R Z4146 u62 62),(R u42 Z475 42),(R u42 Z475 42)⟩,Z1230,(R u48 Z2029 48),Z3322⟩,⟨Z617,Z1422,Z2537,Z3579⟩,⟨Z883,Z1591,(R u101 (R u85 Z2745 85) 101),Z3821⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
