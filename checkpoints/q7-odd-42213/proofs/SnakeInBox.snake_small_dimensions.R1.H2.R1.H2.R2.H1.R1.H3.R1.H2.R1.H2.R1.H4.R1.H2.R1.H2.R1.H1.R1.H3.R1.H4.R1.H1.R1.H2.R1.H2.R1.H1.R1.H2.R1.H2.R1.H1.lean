import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17047576702) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 68723839311901) (lf 69825498701855) (lf 3391797)) (node (lf 1319061) (lf 55531042086981) (lf 128108608659625) (lf 3260777)) (node (lf 99517145063557) (lf 1695823) (lf 1007735) (lf 13422362654)) (node (lf 12819243183) (lf 53332287348821) (lf 114852565098911132447113276) (lf 13423370312))) (node (node (lf 40134926016521) (lf 139100905971885) (lf 106390194929471083827036192) (lf 3424585)) (node (lf 14631010459) (lf 56630687899719) (lf 9150634525732254580904) (lf 3219847)) (node (lf 15503532199) (lf 16040714383) (lf 2056403) (lf 704547)) (node (lf 12953460911) (lf 6241869851) (lf 115457138711704186097745982) (lf 17046683715))) (node (node (lf 918828892453707908) (lf 140200686117039) (lf 130307766132901) (lf 3490133)) (node (lf 1318945) (lf 119311039013061) (lf 139104127590573) (lf 9663963152)) (node (lf 1044931881915957384) (lf 15101206729) (lf 16712114357) (lf 125355600674856)) (node (lf 1532083) (lf 68725987057693) (lf 3252619) (lf 14227955796))) (node (node (lf 29139004465171) (lf 106115489988768) (lf 128108608413863) (lf 3440993)) (node (lf 12953329809) (lf 1925339) (lf 16040960209) (lf 10469531676)) (node (lf 12685025453) (lf 102762974726248130400518164) (lf 8523849851) (lf 15772057652)) (node (lf 1466535) (lf 139103322218653) (lf 3522845) (lf 138553498501216)))) (node (node (node (lf 10000343173) (lf 106115557187741) (lf 140202833862875) (lf 3522869)) (node (lf 1777825) (lf 112713432342661) (lf 136904835915945) (lf 3211631)) (node (lf 125906229502117) (lf 6375989319) (lf 1007715) (lf 15301640222)) (node (lf 16040452263) (lf 123709622493385) (lf 139104127525053) (lf 1597526))) (node (node (lf 110510650499205) (lf 9298023808194401697964) (lf 1013431976714764448) (lf 3195211)) (node (lf 51129237069837) (lf 56630687883271) (lf 1958123) (lf 3441021)) (node (lf 2751782949) (lf 53331750395977) (lf 1728691) (lf 1925155)) (node (lf 11879686313) (lf 14832853147) (lf 140204511707358) (lf 123158724870216))) (node (node (lf 13825605775) (lf 1581121) (lf 9003074085041039229124) (lf 3424599)) (node (lf 35736342749201) (lf 8560262138234951729288) (lf 69826438291503) (lf 116557896908816)) (node (lf 1532077) (lf 1728595) (lf 16443547861) (lf 16644374568)) (node (lf 29140480991253) (lf 105181121531399715726917660) (lf 3416479) (lf 139652204838996))) (node (node (lf 46732801187861) (lf 680003) (lf 1044962122311188646) (lf 3539297)) (node (lf 303139) (lf 7315529805) (lf 15906709713) (lf 10469687324)) (node (lf 15906218149) (lf 9003002018649834406036) (lf 8523833403) (lf 13087801408)) (node (lf 4228358203) (lf 139103053652125) (lf 3522847) (lf 16644866148)))) (node (node (node (lf 11074183301) (lf 139100906021021) (lf 139653010940110) (lf 3408193)) (node (lf 118757994430600) (lf 117111747289221) (lf 15638241449) (lf 3342703)) (node (lf 1026919682362613892) (lf 14027448519) (lf 811059) (lf 16912449566)) (node (lf 1450033) (lf 14564368585) (lf 1139548160517701820) (lf 15302418532))) (node (node (lf 13490069641) (lf 69823350956091) (lf 6913040483) (lf 3342667)) (node (lf 103914654638235) (lf 1646665) (lf 68726792429645) (lf 3359103)) (node (lf 2751766537) (lf 12396576851988690042896) (lf 8389566549) (lf 98967321215016)) (node (lf 12953460905) (lf 53332555817045) (lf 1148555359906676926) (lf 15772221512))) (node (node (lf 82209907429036952849055752) (lf 106115691421857) (lf 9003074083391570215076) (lf 3359067)) (node (lf 53328528777233) (lf 1695949) (lf 16040911055) (lf 15771762704)) (node (lf 128655344124076) (lf 14698586323) (lf 8523800663) (lf 12080144436)) (node (lf 93091568025196665124454420) (lf 139103053766869) (lf 3383707) (lf 1925206))) (node (node (lf 14295474325) (lf 1728707) (lf 57731273498697) (lf 3457381)) (node (lf 1351717) (lf 6241755149) (lf 130857723297968) (lf 16644276252)) (node (lf 1433647) (lf 52232775721031) (lf 17114816731) (lf 123158187999296)) (node (lf 12685107355) (lf 9298154428528259072156) (lf 3195179) (lf 15772467302)))) (node (node (node (lf 4764803079) (lf 106115557073053) (lf 106390194929471084095537232) (lf 3522881)) (node (lf 50029859676187) (lf 8412634141899923931268) (lf 16712016073) (lf 3506547)) (node (lf 56627600613383) (lf 14966972615) (lf 2007267) (lf 12885426211)) (node (lf 106114751783081) (lf 16711950553) (lf 70927023726687) (lf 2031683))) (node (node (lf 86321394720901) (lf 12953575611) (lf 107598678076773038304280644) (lf 3375445)) (node (lf 8117414157133615939732) (lf 99135754527523827993837576) (lf 16980484325) (lf 3506559)) (node (lf 128104447385737) (lf 123709085556937) (lf 7852433461) (lf 109962437656616)) (node (lf 3959857203) (lf 53332555767885) (lf 70926889394241) (lf 14227783764))) (node (node (lf 7674638256168252850312) (lf 106115624304816) (lf 108203214782563847118798886) (lf 3277149)) (node (lf 12953329821) (lf 1695939) (lf 16040714415) (lf 10469269532)) (node (lf 7315267629) (lf 102762089264516544363790356) (lf 136905574121688) (lf 12080300084)) (node (lf 1098981675319574676) (lf 139103322218709) (lf 3244315) (lf 125359358771296))) (node (node (lf 99516339626117) (lf 55530505183301) (lf 1621353596925313064) (lf 3424615)) (node (lf 55528894275589) (lf 15906513101) (lf 129757943038128) (lf 11274616862)) (node (lf 7449468967) (lf 12618104419557713788998) (lf 70926889492573) (lf 16644571200)) (node (lf 68723570860085) (lf 53332690034719) (lf 3326251) (lf 2031723))))) (node (node (node (node (node (lf 1597573) (lf 16913465468) (lf 1597573) (lf 1597573)) (lf 68723570810925) (lf 69825364451415) (lf 3424565)) (node (lf 1220745) (lf 55530505150469) (lf 16712016103) (lf 3178861)) (node (lf 125906229469349) (lf 5436465223) (lf 974947) (lf 14227767326)) (node (lf 16040468655) (lf 48934106603593) (lf 114852675792886373586534460) (lf 14227767363))) (node (node (lf 9740061023700435124228) (lf 139100905971869) (lf 106390194929469984315408416) (lf 3457353)) (node (lf 14631256219) (lf 47833655336967) (lf 893035) (lf 3375485)) (node (lf 15503581351) (lf 1712209) (lf 2056371) (lf 15033172003)) (node (lf 11879702673) (lf 104576584825608357357961242) (lf 115457138711701987074490430) (lf 17047249022))) (node (node (lf 17043571204103) (lf 17114325179) (lf 128108474179749) (lf 3539285)) (node (lf 18144022470673) (lf 8560262142083443769540) (lf 9298226494919463764140) (lf 92368640737296)) (node (lf 1044931881915941000) (lf 14027399313) (lf 16980549861) (lf 126455112319016)) (node (lf 1482805) (lf 51132995575837) (lf 3293443) (lf 15772319828))) (node (node (lf 46731190509587) (lf 1597507) (lf 131407143297191) (lf 3473761)) (node (lf 15100813457) (lf 1053962173398220994) (lf 16040960177) (lf 13087506460)) (node (lf 15906250925) (lf 121510330671253) (lf 8389615707) (lf 16644472884)) (node (lf 1564839) (lf 139103053717709) (lf 3359007) (lf 139653010145376)))) (node (node (node (lf 11074084997) (lf 139101174472891) (lf 140202833862863) (lf 3391803)) (node (lf 1777801) (lf 125908377215173) (lf 128108608430249) (lf 3244399)) (node (lf 125906229436549) (lf 7449731143) (lf 1007699) (lf 15435874334)) (node (lf 12819226767) (lf 136904298930389) (lf 1139548161054703836) (lf 15033172035))) (node (node (lf 11342520453) (lf 9298023808194401632412) (lf 1013431976714698912) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 127007486189767) (lf 1925347) (lf 3473789)) (node (lf 22542605918217) (lf 53331750395921) (lf 1126034062429536434) (lf 2031651)) (node (lf 106114751766673) (lf 14967070875) (lf 140204511707326) (lf 125357748158536))) (node (node (lf 13825851535) (lf 35738356260897) (lf 9003074085041039229092) (lf 3473751)) (node (lf 53328528793617) (lf 8560262142083443769480) (lf 13503516619794991923246) (lf 9664380944)) (node (lf 1925293) (lf 5839167571) (lf 16443547829) (lf 138549740404776)) (node (lf 4094074901) (lf 105181121517887267174711324) (lf 3449251) (lf 15033172054))) (node (node (lf 46732801122309) (lf 811075) (lf 1071984270166769830) (lf 3375461)) (node (lf 319523) (lf 6241755205) (lf 15906709681) (lf 123155772080156)) (node (lf 12684992653) (lf 9002984002601856041108) (lf 17114833147) (lf 109964048269376)) (node (lf 94905178124558541550665754) (lf 9298167940976811344076) (lf 3309863) (lf 138553766936676)))) (node (node (node (lf 13221666949) (lf 106115557138605) (lf 139652943790286) (lf 3440961)) (node (lf 1269787) (lf 125908377182341) (lf 136904835899593) (lf 3482023)) (node (lf 1026919682631049348) (lf 14966989007) (lf 679987) (lf 17046683678)) (node (lf 35737416605713) (lf 16711885013) (lf 9335178535360133824700) (lf 15435874371))) (node (node (lf 13490266249) (lf 69823350956063) (lf 15504023779) (lf 3391821)) (node (lf 121508719763613) (lf 44535120453701) (lf 68726792429613) (lf 3383707)) (node (lf 89464347790445215167578120) (lf 14027448521) (lf 8389566517) (lf 105564391079976)) (node (lf 11879653521) (lf 68725987057755) (lf 70927023841377) (lf 16644636744))) (node (node (lf 6493974569610265067656) (lf 106115691323553) (lf 9003074085041038983332) (lf 3440987)) (node (lf 53330676293661) (lf 1679555) (lf 16040911023) (lf 16644177936)) (node (lf 1417261) (lf 119860996235458) (lf 7986798679) (lf 13087703092)) (node (lf 134702859460773) (lf 121510733455517) (lf 3178761) (lf 2031702))) (node (node (lf 12147925125) (lf 1859779) (lf 57731273498665) (lf 3506533)) (node (lf 29139809902597) (lf 100344827939109294114897932) (lf 1071986469257216176) (lf 138548935098396)) (node (lf 3288719399) (lf 103367511432038939215151174) (lf 17114816699) (lf 125357211287616)) (node (lf 16845873339) (lf 1826911) (lf 3244331) (lf 16644882534)))) (node (node (node (lf 2617368583) (lf 139101174472877) (lf 106389051217826615441096736) (lf 3547567)) (node (lf 32437673615379) (lf 8412670172895966150788) (lf 16712016041) (lf 3252619)) (node (lf 10846892702916925472774) (lf 16040714439) (lf 2007251) (lf 1597475)) (node (lf 97318524493969) (lf 16711885001) (lf 115457138711704186634747998) (lf 2031811))) (node (node (lf 95117487743109) (lf 140200686117051) (lf 107598678076773038304280612) (lf 3391829)) (node (lf 8117414157133615890572) (lf 99135754527527676485877768) (lf 16980484301) (lf 3539327)) (node (lf 792726454291169416) (lf 14027432137) (lf 16980582645) (lf 116559507521576)) (node (lf 3557187603) (lf 68725987057749) (lf 3162371) (lf 123159530176596))) (node (node (lf 7674638256168252833928) (lf 106115624304800) (lf 108203214755541699262988326) (lf 3318163)) (node (lf 15100813469) (lf 1794255) (lf 140203773452463) (lf 92369446043676)) (node (lf 3020201997) (lf 102762974726248130400632852) (lf 16712007896) (lf 123157382692916)) (node (lf 1098977826827436180) (lf 123709890928797) (lf 3277083) (lf 126458870415456))) (node (node (lf 117108525670533) (lf 55531042054213) (lf 15638257893) (lf 3457383)) (node (lf 99517413531813) (lf 14832738501) (lf 974965) (lf 12080021534)) (node (lf 7449600047) (lf 12618104422856315822150) (lf 114852675792889672658419804) (lf 138551351017536)) (node (lf 35738221977645) (lf 53332690001999) (lf 3211569) (lf 2031851))))) (node (node (node (node (node (lf 1589380) (lf 17047683198) (lf 1589380) (lf 1589380)) (lf 68723570810909) (lf 52232641437727) (lf 3473717)) (node (lf 1777813) (lf 117111747322053) (lf 15638257865) (lf 3195245)) (node (lf 125905424130181) (lf 7449747535) (lf 974931) (lf 704542)) (node (lf 12819226791) (lf 53332287348809) (lf 139105067180221) (lf 14228676692))) (node (node (lf 9731907717) (lf 139100905906333) (lf 123710025113761) (lf 3490121)) (node (lf 1286173) (lf 56629748359175) (lf 909419) (lf 3391869)) (node (lf 126455515512999) (lf 53331750412361) (lf 1859795) (lf 15301640227)) (node (lf 106114751766697) (lf 14967087323) (lf 115457101795695841518534718) (lf 116561655005256))) (node (node (lf 25840603766799) (lf 17114325167) (lf 130307497435301) (lf 3359063)) (node (lf 35736342749213) (lf 7969930299079227113608) (lf 1957999) (lf 98965710602256)) (node (lf 10994736881380318609442) (lf 15101206673) (lf 16980549845) (lf 11275165736)) (node (lf 3557187621) (lf 68725718556701) (lf 3326211) (lf 16644735060))) (node (node (lf 46732801122323) (lf 565315) (lf 1071984270166999238) (lf 3490145)) (node (lf 15101075617) (lf 5436448837) (lf 16040927409) (lf 109961632350236)) (node (lf 12684992677) (lf 9003002018649834406084) (lf 8389615675) (lf 138550545711156)) (node (lf 12752142502) (lf 121510330736797) (lf 3408159) (lf 126459138850916)))) (node (node (node (lf 13221568645) (lf 103916399665309) (lf 123160269373646) (lf 3350935)) (node (lf 10805747849) (lf 117111478853765) (lf 16712016101) (lf 3260783)) (node (lf 810742502202318980) (lf 7449862223) (lf 1007667) (lf 1925150)) (node (lf 16040583343) (lf 15101272277) (lf 1139548161054703804) (lf 15033983072))) (node (node (lf 13490004101) (lf 9298010295745849426076) (lf 1013431976446263456) (lf 3260747)) (node (lf 85837127663781805736280076) (lf 113263121064130) (lf 2056427) (lf 3506557)) (node (lf 3288670247) (lf 53331750363153) (lf 2007157) (lf 16912449571)) (node (lf 12953460909) (lf 9224371956933029675162) (lf 140204511576254) (lf 126457259802696))) (node (node (lf 44533509398543) (lf 96718788228421268288176160) (lf 8707908163813707907236) (lf 3490135)) (node (lf 53330676293663) (lf 8560262142083443753096) (lf 13503584176538449985582) (lf 123154966773776)) (node (lf 1532079) (lf 6107619411) (lf 16443416757) (lf 139649252048936)) (node (lf 3557072917) (lf 123709890978005) (lf 3514795) (lf 15301640278))) (node (node (lf 10537312389) (lf 1614019) (lf 1071983720075411622) (lf 3391845)) (node (lf 417827) (lf 7315497029) (lf 15906513073) (lf 125354795368476)) (node (lf 15906349229) (lf 9003002017000365523092) (lf 16980599003) (lf 116561118134336)) (node (lf 12819341499) (lf 8265136760400524181660) (lf 3375401) (lf 139653278580836)))) (node (node (node (lf 13221798021) (lf 106115557138589) (lf 1843297) (lf 3473729)) (node (lf 17044376608787) (lf 8412670172896167502018) (lf 136904835899561) (lf 3359091)) (node (lf 1368103) (lf 16040730831) (lf 111830139851395718072385586) (lf 11274616867)) (node (lf 35737416572945) (lf 136904298930377) (lf 1139544861982818492) (lf 15436636262))) (node (node (lf 24740957921293) (lf 69823216705567) (lf 1053968771944571074) (lf 3178833)) (node (lf 6936696433977169445004) (lf 57729796874309) (lf 13429720636300764741676) (lf 3408255)) (node (lf 128104447402149) (lf 15101206735) (lf 7852564565) (lf 11274838056)) (node (lf 12953460881) (lf 53332555816989) (lf 70927023841345) (lf 138551887888456))) (node (node (lf 7674638247921714299016) (lf 106115557105825) (lf 1892455) (lf 3490139)) (node (lf 53330676293649) (lf 1794253) (lf 17114718415) (lf 138548129792016)) (node (lf 3288703013) (lf 1744981) (lf 16712106216) (lf 109963242962996)) (node (lf 846776247694688404) (lf 139103053766813) (lf 3375377) (lf 16912449622))) (node (node (lf 14295408773) (lf 1613893) (lf 57731273269289) (lf 3359079)) (node (lf 55528894308389) (lf 14027432133) (lf 130857723101360) (lf 139648446742556)) (node (lf 7449485359) (lf 12617996333166656897094) (lf 2072701) (lf 126456722931776)) (node (lf 9224227824150620029082) (lf 53332690034775) (lf 3260715) (lf 138553901154406)))) (node (node (node (lf 4764852231) (lf 139101174472861) (lf 106390194929471084095537184) (lf 3375433)) (node (lf 10404369013426366930962) (lf 1630279) (lf 15638012073) (lf 3449251)) (node (lf 11745435815) (lf 13893165199) (lf 2007219) (lf 13422362659)) (node (lf 11879702697) (lf 1117015867454554312) (lf 115457138711704186634747966) (lf 16912449603))) (node (node (lf 95118293082253) (lf 12953575599) (lf 107598678058756990325784612) (lf 3424597)) (node (lf 10551960982613844549658) (lf 99135754527527676485861384) (lf 16980484269) (lf 85771570872336)) (node (lf 1044931881915957412) (lf 15101206733) (lf 16712114405) (lf 11274993704)) (node (lf 1482931) (lf 53332555767837) (lf 3187075) (lf 125358553464916))) (node (node (lf 1812111379) (lf 869299194305052832) (lf 108203214782563847118569510) (lf 3375457)) (node (lf 106113677893777) (lf 1925327) (lf 9372022478413690945710) (lf 98966515908636)) (node (lf 7315234853) (lf 102762974708232082422267924) (lf 136905574121688) (lf 125356405981236)) (node (lf 1098981675319459988) (lf 139103322218701) (lf 3326235) (lf 15772418144))) (node (node (lf 117110136348821) (lf 46734143692805) (lf 136904835916005) (lf 3506535)) (node (lf 95119098552453) (lf 15906480325) (lf 1007733) (lf 12885426206)) (node (lf 7449468943) (lf 12618104422856248672326) (lf 114852675792889672658419772) (lf 139650862661696)) (node (lf 35738221977629) (lf 69825498701911) (lf 3244337) (lf 16912449643))))) (node (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 106115557187765) (lf 69825364418591) (lf 3506485)) (node (lf 1319049) (lf 125907840344261) (lf 15638257833) (lf 3309933)) (node (lf 99517413499013) (lf 5436465167) (lf 974899) (lf 15033171998)) (node (lf 11745419407) (lf 53332287332425) (lf 139104664395965) (lf 704579))) (node (node (lf 92918464454789) (lf 7084401006900703232156) (lf 1013431976714764496) (lf 3162443)) (node (lf 51129237069845) (lf 56630687948871) (lf 1941739) (lf 3416479)) (node (lf 1384489) (lf 53331750412305) (lf 1859763) (lf 15435874339)) (node (lf 97318390276241) (lf 14832853203) (lf 140203773386943) (lf 13422477384))) (node (node (lf 43432789811215) (lf 1144019871287689390) (lf 134705543946405) (lf 3408215)) (node (lf 53328528793629) (lf 8560226109437932765320) (lf 69826438291535) (lf 13087408144)) (node (lf 1433773) (lf 8265082710607389065360) (lf 16980549813) (lf 15771959336)) (node (lf 3557187605) (lf 68725718491165) (lf 3350935) (lf 138552693194836))) (node (node (lf 29139004465157) (lf 581699) (lf 1071984270166999206) (lf 3514795)) (node (lf 1008911880453062800) (lf 6241787981) (lf 16040730801) (lf 116558702215196)) (node (lf 11611185293) (lf 8117540287063797563540) (lf 8523833435) (lf 139650057355316)) (node (lf 4362510377) (lf 139103053717661) (lf 3440927) (lf 15772450916)))) (node (node (node (lf 11074117765) (lf 139100906021045) (lf 139653010940122) (lf 3375425)) (node (lf 14563942549) (lf 125907571875973) (lf 15638241481) (lf 3285391)) (node (lf 1026915284316102788) (lf 7449731087) (lf 811091) (lf 2031646)) (node (lf 8781505959783715618958) (lf 136903762026697) (lf 1139548161054572732) (lf 15301640259))) (node (node (lf 11342585993) (lf 1564735) (lf 1013430876934635680) (lf 3293515)) (node (lf 85837127663781805736230924) (lf 126457663250626) (lf 1941613) (lf 3539325)) (node (lf 2751782921) (lf 12396644407632502292552) (lf 8389566565) (lf 17046683683)) (node (lf 106114751733905) (lf 1810525) (lf 140203706269886) (lf 13422649416))) (node (node (lf 82209907429036952849072136) (lf 106115691421873) (lf 9003056068993060733092) (lf 3539287)) (node (lf 35736342732817) (lf 12175328519692063703106) (lf 17114718439) (lf 126453501706256)) (node (lf 1925295) (lf 5839151123) (lf 8523800679) (lf 105565196386356)) (node (lf 33538661720085) (lf 139103322218715) (lf 3547567) (lf 15435874390))) (node (node (lf 12147990677) (lf 1630403) (lf 1908841) (lf 3424613)) (node (lf 811043) (lf 7315628109) (lf 130857723298000) (lf 126454307012636)) (node (lf 8707709976289488437388) (lf 9003002018649834291348) (lf 16980598971) (lf 12885606464)) (node (lf 12685107379) (lf 9298167940976811278492) (lf 3424553) (lf 15435915366)))) (node (node (node (lf 7231862348606289805445) (lf 139101174472885) (lf 70925010329689) (lf 3506497)) (node (lf 32437673631771) (lf 7822338331541218279556) (lf 128108474212521) (lf 3391859)) (node (lf 56628003282983) (lf 14027448463) (lf 2056437) (lf 12080021539)) (node (lf 11215841098488869093392) (lf 15101272265) (lf 2089087) (lf 1925315))) (node (node (lf 42333143965709) (lf 69823216607263) (lf 1876069) (lf 3211601)) (node (lf 8117288054694580748428) (lf 99135754527527676485877828) (lf 13429788191944845393964) (lf 3441023)) (node (lf 128104984289447) (lf 14027448465) (lf 7852564533) (lf 13087604776)) (node (lf 7084346957107568115856) (lf 68725718605853) (lf 70927023611969) (lf 139651399532616))) (node (node (lf 7674638256168252850316) (lf 869299194305052832) (lf 108203214782563847118798918) (lf 3178845)) (node (lf 10805813393) (lf 1925325) (lf 17114718383) (lf 10469228572)) (node (lf 3288702989) (lf 102762974726248130400632900) (lf 16712106200) (lf 116560312827956)) (node (lf 1098981675319574692) (lf 123709890928845) (lf 3457297) (lf 17046683734))) (node (node (lf 14295670933) (lf 46734412161093) (lf 57731139051561) (lf 3408231)) (node (lf 55528894341157) (lf 14832771277) (lf 130857454665904) (lf 286750)) (node (lf 4228243495) (lf 12618104422856315822162) (lf 68727732019293) (lf 15772155968)) (node (lf 1548349) (lf 69825498701915) (lf 3309867) (lf 139653412798566)))) (node (node (node (lf 1122313) (lf 103915996946589) (lf 106390194929471084095471648) (lf 3408201)) (node (lf 12483526811) (lf 47834058006599) (lf 136904835670185) (lf 3187075)) (node (lf 127005338443943) (lf 16040845519) (lf 2056419) (lf 14227767331)) (node (lf 106114751783057) (lf 1794139) (lf 115457138711704186634616894) (lf 16913031292))) (node (node (lf 112710479093893) (lf 17114341567) (lf 107598678076773038304034852) (lf 3473749)) (node (lf 10551960982613844549646) (lf 119310502125705) (lf 15906480301) (lf 9663922192)) (node (lf 1044928033423917192) (lf 14027432081) (lf 16712114389) (lf 123156577386536)) (node (lf 12550840499) (lf 68725987057741) (lf 3227907) (lf 126458065109076))) (node (node (lf 1220629) (lf 106115624206496) (lf 131407277777063) (lf 3408225)) (node (lf 123708011454621) (lf 1794243) (lf 16040960233) (lf 105563585773596)) (node (lf 11879686309) (lf 102762974726246480931749908) (lf 2056315) (lf 126455917625396)) (node (lf 1564851) (lf 123709890863261) (lf 3440925) (lf 16644833376))) (node (node (lf 117110136283269) (lf 55530236715013) (lf 128108608659657) (lf 3539303)) (node (lf 125905692598437) (lf 15906611405) (lf 958547) (lf 1597470)) (node (lf 11879702695) (lf 1777753) (lf 114852675792889672658288700) (lf 13422362691)) (node (lf 68723839311925) (lf 53332690001951) (lf 3375413) (lf 16913358972))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2026150838506e5 0x202e15383fb06e5 0x772406c0250009 0x4040eac1d50a3a) (w 0x15842cf480f80f2 0x204e1a583769023 0x205611d824102a1 0x205e282850b0b3d)) (q (w 0x19b240cc02d0009 0x14141ba481b8d4e 0x145c2c8437586f6 0x1acc322437b8b2a) (w 0xdd42cac61d0b23 0x207e35386a4903b 0x146422948218cbe 0x149c233444d889a))) (q (q (w 0x12e4009829888a7 0x15b42c5836506d2 0x28a411c3510a8a 0x2de05b80bb03e2) (w 0x2096283851306ed 0xd9e1b7851b06cd 0x15142c5852106d1 0x209e2b5858a86df)) (q (w 0xe0c1ad48298a8a 0x1cc002482b8696 0x20be35986b0905b 0x101c2bf859f0d46) (w 0xdaa418c5610aa2 0x209a419c07f051a 0x1d8c3b287670a76 0x15042a38802904f)))) (q (q (q (w 0x20de2188456906b 0x20e61c9839b0f49 0x20e43d983910f89 0xe6c1cc87a89077) (w 0x1f7c1cb87b2907b 0x15ac2c7483d907a 0x210603b8368907f 0x18e22aec53b0ab9)) (q (w 0x18a2421c6450d66 0x1acc32e48458d42 0xd72424c6b1108f 0x21361b9884b9086) (w 0x213e2e886950a29 0x192a428c53f0ab1 0x215633d88538d26 0x8fc42bc4cf0b55))) (q (q (w 0x127c2ad48598ad6 0x2176287843c90b7 0x197c42fc6a70c75 0xe0420d835910c3) (w 0x125c22448638696 0x211e423864490cb 0x17442ff486786e6 0x21ae090846890d3)) (q (w 0x185c332c6670cc9 0x155a436c24d0842 0x1a7431e486f8a76 0x2bc1af85df0c7b) (w 0x21ce285859a90e3 0xd9243ac8610835 0xe5c3834285850a 0x15ac2c648778e02))))) (q (q (q (q (w 0x21062a6884090f3 0x54243dc4990ab5 0x1dc373487d81f6 0x6940a8487f8dba) (w 0x1d541cd87629103 0x22160d882609107 0x1d92443c341085d 0x1562444c5410a76)) (q (w 0x2236444888b893e 0x223e3b180770f89 0x1632448c4b906f5 0x15143e248938a46) (w 0x196c31748958a76 0x51416788978bee 0x12a426b81509133 0x151c29d87629137))) (q (q (w 0x1ecc2a08754913b 0x22860d88258913f 0xd82451c0fb03a9 0x17e21acc35909fe) (w 0xd721b0c1450b8e 0xe041a5842110c2 0x88c2a3858e8bf3 0x229e2a88804914b)) (q (w 0x1d5a454c56f02a1 0x21fe43f806f00e2 0xb2a455c1bd03b1 0x542456c2c905ea) (w 0x1a9c30048af82be 0x22c63cd80048c03 0x22ce32086670c0d 0x22d63d3839b0fa5)))) (q (q (q (w 0x22de33886930c7d 0x76245cc43d06ba 0x90c0a848bb8446 0x744289835e917b) (w 0x23063338640917f 0x230e3ad80e50e9d 0x23163dd80e50ed9 0x19d2463c1b10285)) (q (w 0x232e33588c98d66 0x13c22b3c5670b3d 0xebc21748cd8972 0x234618d84dc919f) (w 0xc641d282fb05c5 0x162a469c42d085e 0x3ec0a148d58a3a 0x6c412f48d7834a))) (q (q (w 0x12f40d484f891b3 0x237640b837691b7 0x17e237fc6ff0009 0x5a427848df87fe) (w 0x238e24e814311c3 0x22ee0de85471175 0x9823d1c7a30009 0x1aa2472c0d9043a)) (q (w 0xf042bf48e78d3a 0x1d541c3875691d3 0x23b6036800491d7 0x23be1bf84610ab5) (w 0x242478c37f0ab5 0x1440c88f380da 0x14fc1c7855891eb 0xb3c4228688871f)))))) (q (q (q (q (q (w 0x1a7432448458996 0x188247cc6b711ef 0x23ee33086218d3a 0x16a247ec4210576) (w 0x8dc0a248ff8ad6 0x1a6c2df4901846a 0x241600085f31207 0x241e107822102a1)) (q (w 0x240c315490983b2 0xdd2481c2cf0002 0x15fa485c5cb0c92 0x15fa486c5c90d4a) (w 0x2446211890f9042 0x76a43ec87d03b5 0x6f40ed4913820e 0x245e29f8554922b))) (q (q (w 0x154448cc3fd06e5 0x18ec353861e9237 0x8441128150923b 0x248607a843c923f) (w 0x1084491c8490b3d 0x1712492c2330802 0x143c21c45c58b8e 0x172431d866d06ae)) (q (w 0x249e0e0852a8b8f 0x1932494c5910d45 0x1e445d492b8cce 0x15fc1258810925b) (w 0x197435186b7083a 0x191432485d10b96 0x15841a5855106e6 0xd6a125c3bb0a62)))) (q (q (q (w 0x174629c83bd00d2 0x1552497c4af09dd 0x208421149318a82 0x3d423b843c9267) (w 0x24de11c825a926b 0x107249cc53b0aa9 0x9ec3b5486790ce 0x218420e493b8ee6)) (q (w 0xc4425f82e2927b 0x12fe13784f709e2 0x107249fc34b06b5 0x58c2774941921e) (w 0x211c20e494389ee 0x13bc4a184c2928b 0x251e2b981509287 0x18924a4c31109ed))) (q (q (w 0x9ec1ab494b8cce 0x253e1918422929b 0xd6a4a8c63d0d51 0x1aa4320857f0a16) (w 0x180c30385cb0b9a 0x17042df80008b97 0x172e29885ca8b83 0x24622e6c53d0891)) (q (w 0xd2c2a8835b1086 0x6140bf82588c07 0x254e1a384ee9233 0x130a4aac32309dd) (w 0x130e27884f705f2 0x255e3aa827b0eb9 0x16724acc1bd03ad 0x173c304495b845e))))) (q (q (q (q (w 0x182648281448b9f 0xd6a47dc8fb0845 0x25762bd890592a2 0x5424afc62b059d) (w 0x3c40ea4961840e 0x8340a84963887a 0x1ddc36f820d843e 0x148c0f9887c92cb)) (q (w 0x142c2bf487d895a 0x172431d86a506ae 0x1a9628789628b93 0x7624b1c01103b1) (w 0x1a4c311496782ca 0x25ae48e835c92d3 0x112a4b6c0390175 0x14342cf496f8982))) (q (q (w 0x25ce1d8890292e3 0x16ee2de85bb0001 0x14f444480f50fd5 0x25d62c885fe8b7b) (w 0x92a4bbc23f0b55 0x12b44a3424b87fa 0x25e64968004928f 0x25161fe89451235)) (q (w 0x246a4bdc56b0b55 0x6f4484497d8696 0x25fe149844e9213 0x1b224c0c0150009) (w 0x211c210498380b2 0xff43a6498586ea 0xef430149878e7a 0x19ac497843e9313)))) (q (q (q (w 0x11dc4be86450d66 0x1fac40385bd04f6 0x1f1c3ea87b50e96 0x14b429d853d0b52) (w 0x79c3b7492f8a2e 0x14e44c4498b8e7a 0x1db40f3873a9313 0xc444978554931b)) (q (w 0x9bc14e82ad0632 0x23bc090846108c6 0x24be034898891df 0x156a4c4c0cd0df1) (w 0x23bc230898f8736 0x17b2477c461122e 0x31c4a049918d66 0x10624c9c533040a))) (q (q (w 0x61c02949958652 0x26660198090932f 0xe6c47a499b8736 0x267630e82b691eb) (w 0x25824cfc5410ab1 0x59411549618426 0x268e1a9852a9343 0xb7416883111285)) (q (w 0x156c29e839b055a 0x118c230826f0aaa 0x156a477c8ef0aea 0x269e3f189a58732) (w 0xe6c2d483190559 0x9bc2aa855b0a2e 0x23bc2318461134e 0x118e1cc899e88c3))))))) (q (q (q (q (q (q (w 0x9ec2c1895106ad 0x26a6359866a934f 0x26ae20382330b3d 0xf1441589510afd) (w 0x26b6299820500d2 0x15624d7c1870095 0xe5443d49b18932 0x10f4094845a9367)) (q (w 0x189433386730cfa 0x1d7415c84310a6a 0x18963aa847512ae 0x26d622b85090b49) (w 0xb8425587971345 0xf1441549a3895a 0x26e62a08556936f 0x20524ddc48d0aa9))) (q (q (w 0x26f612d82610356 0x1634291815f03ad 0x68412f49bf82c6 0x270e0de81e49383) (w 0x22624e2c3c506b5 0x24024e3c0970132 0xdc01a82cf112e 0x14fc1c58556912f)) (q (w 0x272624185549203 0x272e0a38149048d 0x7924e6c5411391 0x247415e49cf8a3a) (w 0x239e473866e923b 0x258c4ac49d18afa 0x7524e9c1bd12c7 0xd6a4eac26102be)))) (q (q (q (w 0x276640989d79086 0x826104821902a1 0x54210cc27508a1 0x6b41304451835a) (w 0x277629a835c93b7 0x15fa4efc7731276 0x27861e28905920a 0x5240df810f03ad)) (q (w 0x188c429837893c7 0xe9418c84128c47 0x256400888b090a7 0x2f24f2c1bd03b2) (w 0x115c0008599012a 0x1a6c2f286770b7e 0x51433685f30d4e 0x4a408b81190876))) (q (q (w 0x166623984310a9e 0x17ce26384c91131 0xb324f3c50f08b5 0x188c15c49e98682) (w 0x27ae241855a8c47 0x188a4f6c5950571 0x27be158834b1276 0xe0c415884306f1)) (q (w 0x27c61a585530542 0xf144f884990ed5 0xe0c4f749f380d2 0x2443b5801f0542) (w 0x1b7c06d88ed11ea 0x1d3c3b7855313e6 0x14fc2a0877b0eda 0x155c296853b0a7a))))) (q (q (q (q (w 0x11bc1cc87750ed2 0x24400581da91db 0x23b42ad48f580e6 0x4bc22d48ed8732) (w 0x1a9c30f86770572 0x9ec1c189350cda 0x22fa4f7c5530862 0x22fe0348205078a)) (q (w 0x97c130823d0411 0x544104893693eb 0x24de4fa81ad0342 0x10ba4edc21313b5) (w 0xe8a4fbc3dd0672 0x25442c049f98132 0x14bc14084b106be 0x19be34e866e93f7))) (q (q (w 0x10e24fec4990f61 0x12bc2c649ff916e 0xc8c1f9842c9403 0x281603489f09407) (w 0x1a4c33d4a078a72 0x28262a987588cf7 0x282e31283830eb1 0x1acc335843d0262)) (q (w 0x10c415889570cea 0x4bc5054a0d8eba 0x10c41588a0d08b6 0xa843ac4a0b8eba) (w 0x14f42968a091416 0x28261cc85570a82 0x24da4f7c2a113dd 0x22fc4f786e90fa2)))) (q (q (q (w 0x19c4349863f0c0a 0x39413d80f5126a 0x20ac19188ce9417 0x145409781c70576) (w 0x18e433e869908b6 0x193435986670c3a 0x153c2b083790c8a 0x4be1c1834b0542)) (q (w 0x8fc2d584e504bd 0x1f3409787ed038f 0x4be072846f1416 0x233e3f589ef0fa9) (w 0x4940a8823903c9 0x281a505c1a1035a 0x27d43768a07878a 0x10c43f387cd1416))) (q (q (w 0x11bc50488cf025e 0x14b428e851701ca 0xe642ab853d0a76 0x2a405e412f824e) (w 0x1a742ea85e700a2 0x30c32286490d66 0x178c35985d48153 0x25c02380bd009e)) (q (w 0x17dc3158145059e 0x170c2df865b0d36 0x30c08b81190002 0x4cc4c88674822f) (w 0xdf41a7811708b6 0xd1436480210152 0xf1c1db842f0646 0x1c7c3c187c1075e)))))) (q (q (q (q (q (w 0x1662054c2a10aa6 0x116c04b81170962 0x10c42f18675017a 0x12c408b41198186) (w 0x1a8c2f685810266 0x45e2b081190d66 0x1841be897503a1 0x17ca030c34f0376)) (q (w 0x26d428a84b10372 0x19f434c858113f2 0x199c35186530d6e 0x192432686b30d3a) (w 0x154c218837d0c8a 0x137208cc4070ac2 0xede21684f5063e 0xd143648021022d))) (q (q (w 0x4641a683b70646 0x5b4054883100c2 0x7dc373815102a6 0x27d41178239047a) (w 0x282c203825f04c2 0x154c1508703000e 0x71c3dc80050f92 0x1f1c3de843101ea)) (q (w 0x1f043c1871f0eae 0x49c09787850f86 0x145c07289a508de 0x14f429d852d0a3a) (w 0xe642ab85410a7e 0x12643d2406191da 0x74443486948153 0x16fc00081bb0a2a)))) (q (q (q (w 0xe7c167862b0d36 0xaa419a833d05c6 0x27ec08c83b7054e 0xf14034815302da) (w 0x8f40fb86e502a2 0x9844fa822f0472 0x1c505856104be 0x1edc2a9834b0e02)) (q (w 0x3d40e387a7000a 0x1c743d787ab0862 0x227c3da877f0f02 0x39423781270932) (w 0x14ec296851d0a2e 0x14fc05489fd0a7a 0x49208bc3990aae 0x23ca08cc1e502fe))) (q (q (w 0x1144e341bb805a 0x10c02286088b33 0x2f405f8097012a 0x18408b40458186) (w 0x155a030c8ed134a 0x18e41ab40978a7e 0x191437786b3078a 0x101c0d6881313ea)) (q (w 0x5441a583830aa2 0x8f43e787f70e16 0x155c28b81c70472 0x1eb413d85310fe2) (w 0x39448087bf0932 0xe642ad848d0fca 0x17de4218356838f 0x97c2ab851d0231))))) (q (q (q (q (w 0x3941cc8127038e 0x71c43787f4838f 0x18647680610732 0x8fc2d5845f03c9) (w 0x18fc30288be8c13 0x193634986708c0b 0x11f4329c53d0ab1 0x7640f689a08d2b)) (q (w 0xe644f5469983b6 0x97a030c0610f5f 0x148c0ec486982fe 0xebc02f858f117f) (w 0x10fa476c35706ba 0x76407885231402 0x8f4228497583ba 0x114612d82610472))) (q (q (w 0x199c288860703a1 0xd5c3388641126a 0x18141e280690d26 0x822320c0f504f6) (w 0x7924c8c9f50342 0x26041b349a18246 0x26d611f81e49303 0x27ee004800b03a9)) (q (w 0x1912500c4b90b19 0x9ec1bc843d1352 0x1fa24d4c4310542 0x6044574a0988f6) (w 0x7640ee81bf115f 0x1e2400241dd84c2 0x283603b836a8f13 0xfc2507c8151381)))) (q (q (q (w 0x10bc16283a505f6 0x75a508c341085a 0x16a2509c5190a4e 0x149c0ed4a15899e) (w 0x17140004a178a32 0x2bc01a89c68b8b 0xaf201ac0c30156 0x21a40f240ab8042)) (q (w 0x258422840af847a 0x1fec434c1bd015e 0x2866124806101ca 0x25da50dc239115d) (w 0x26e43fd49778a2e 0x81c109823d02a2 0x24250ec26104be 0x287250fc82d101a))) (q (q (w 0x258250ec19101ca 0x1fec130825f047a 0x6440728a1d0732 0x23d40024a199432) (w 0x28862a889aa943b 0x183c35986b10fa6 0x15842da8233049a 0x492358c70f0ef2)) (q (w 0x16ac0f284d7099e 0x4021804e9447 0x1a6c31a85bf065e 0xb3c313862b0d3e) (w 0x18c09884b1080a 0xd7c21e8439008a 0x175431c866b0bce 0x19d433c86b30d3a)))))))) (q (q (q (q (q (q (q (w 0x13e1e285310696 0x18fc022837106ad 0x19c435386930bca 0x1164094843d0cda) (w 0x10c41cf804f08ae 0xa243f982e30aa6 0x13d426284cf09aa 0x1fe420a82b10682)) (q (w 0x1cac3cc879b0ff6 0xf14298834b000e 0x169c213404f84ea 0xa5419e82fb09ea) (w 0x5b40b58017009e 0x8bc0f6822b02a6 0x152c0e987e91446 0x6f43cd81270a2e))) (q (q (w 0x13e3e286f10aea 0x18e12181f31445 0x8ac489854d009d 0x20400287d300c6) (w 0x15d40de879b024e 0x201407186d30e1e 0x36c37882010d62 0x21c50c87790182)) (q (w 0x4a61198830809f 0x91445e41d38b6a 0x74c4028a2303e7 0x153408387c5078a) (w 0x7543e985170a5a 0x1fec04089e5000a 0xcbe10081bd0f36 0xcba1b8c00b021d)))) (q (q (q (w 0x28643bc8127009e 0x13e06d86f10e1e 0x153419e83410529 0x244c27c80170a96) (w 0x8ac0b2816d02d6 0xcbc358880500c6 0x1e6c0408087000a 0x1c3c0608575037a)) (q (w 0x1de406d86f10402 0x2864093804f08de 0x6dc0a6822a809f 0x264481440582c2) (w 0x13c202832e8133 0x38c3878575024e 0x28643bc80db0de2 0x152c08581da809f))) (q (q (w 0x101626285aa865f 0x187c0228a030579 0xd5c31d86a70bca 0x8340a986f1078a) (w 0x18c117824502a2 0x1e643fd87f91446 0x1ac440281bd0e56 0x32423b838304f6)) (q (w 0x1f1436987b30696 0x1fa400f880d1032 0x24428b852d0a9a 0x1f4c00388f5065e) (w 0x49c002870f105a 0x7dc0de879b0ef2 0x20b44fd80908b7f 0x1e6c02785bf000a))))) (q (q (q (q (w 0x25404c404f9432 0x2fc05e82810086 0x1a7433585e7087a 0x192421883010d66) (w 0xdf43f982af0c8a 0xb14166829d090a 0x1e643cd87f90682 0x14d43e9834b0e56)) (q (w 0x25605380bc8087 0x18e42f3835d06ae 0x191432486b30d3a 0xd2c1c1827b06ee) (w 0x11bc16640998a6a 0x2643d983410086 0xf644c040438fa6 0x15442038042814f))) (q (q (w 0x792021c7d30466 0x9142d585bf8312 0x10c3e245d58ad6 0x3c400a80a70fd2) (w 0x140ed8007065e 0x6f43cd8081010e 0x36c378870f0182 0x175440280e30da6)) (q (w 0x1fec110820f02a2 0x200c50c8779037a 0x762021c04f106a 0x20d40de80430102) (w 0x13c41a8a1d009e 0x287a021c1bd0f36 0x10c0ca86d301c6 0x10e50c87790f36)))) (q (q (q (w 0x76a027c43108b1 0x102450a40a792ce 0x1796495837c832b 0x10a315c96b0571) (w 0x13142d840439372 0xf1429881d28c77 0x186c30c46458402 0x192635d824d0c33)) (q (w 0x286402183990ef1 0x241c04281d88cdb 0x19c60de85470baa 0x19d6150843108b5) (w 0x1bc43f480c50131 0x25e419784070466 0x6f404280050e1e 0x19c440285510f36))) (q (q (w 0x105441e87fb1006 0xe643e9838d0f8a 0x26ac47c83768ce3 0x15442b085b5080e) (w 0x5fc25084c28d37 0x18c0a884d70246 0x279405381f303ca 0x15d43fd8397024e)) (q (w 0x2143cd8005065e 0x1c3c34d8805037a 0xe343e2834b0ce2 0x10c1cc837f0fa6) (w 0x169c21546b18cda 0xa5419e82fb09ea 0x5ac0b0816d002e 0x288c0f9810703aa)))))) (q (q (q (q (q (w 0x1ac428b81bd065e 0x14387869b100a 0x49c042808b0112 0x1e6c3fd839706fe) (w 0x1f1433887d30696 0x10c1c683990cda 0x10e2a98674802f 0x41e2b085b50afd)) (q (w 0xa560de85d5120d 0x43a336c9470b55 0xe0c40946718516 0x19e634e86788ceb) (w 0x2702358c3d906d1 0x86c1058151047a 0x5440e08062901b 0x251a031c1610342))) (q (q (w 0x18c12f482d8306 0x86c105815080c7 0x1fec40688029063 0x1d8c0f3877901ca) (w 0x1a44e248bd802e 0x53411648f98a72 0x210c47c4903828e 0x2842489c34b1026)) (q (w 0x2064217842d10a6 0x244c1c187b30682 0x1e6c3fd89910de2 0x15442cb835501ca) (w 0x1d8c2ba870f080e 0x244c4c886f09033 0x1fec45e881906fe 0x1d8c0f3877901ca)))) (q (q (q (w 0x1c3c2038551002e 0x1de407287fb08a2 0x206600b876303ce 0x214e418818312f5) (w 0x96a45ec5230b55 0x18e402823f00c6 0x3943fd81271032 0x5c3b181e70ef2)) (q (w 0x8e40b681509033 0x13ba489c25f09ea 0x4cc25780f51412 0x14cc35185ed0b02) (w 0x259e21984648bdb 0xd344fc496b9286 0x8dc4e380ad112e 0x160425984b1008a))) (q (q (w 0x17bc34e86a90bbe 0x3d42f186510266 0x11ec2f687e90d66 0x79408a896b08de) (w 0x93c11681c11416 0xc7c489819102c2 0x49c19a842d0632 0x1cac3cc87fb0ff2)) (q (w 0x81429981e70ef2 0xc0437880c30ec6 0x240c4018561080e 0x1de43fd8451002e) (w 0x18c00b876303ce 0xf6c1eb83cd05c6 0x1b4c1b383af07b2 0x24400f8025001a))))) (q (q (q (q (w 0x20643e2838d00ea 0x49c002870f000e 0x1de4072879b0ff6 0x18e00b876303ce) (w 0xdca056c34b13b1 0x18c3e941338542 0x154c150862480c7 0x1d7a116c7550706)) (q (w 0x1d54010822d13d6 0x5c36287570932 0x155c29f853d0ab6 0x27cc4f58774879b) (w 0x79c4c686df0ef6 0x38c06d8127079a 0x14ec296855b01ca 0x18c1cc85570a7e))) (q (q (w 0x158432489aa879b 0x26a21edc5510466 0x154c11683830262 0x27ac24c875f0eaa) (w 0xd2c00b875d08de 0x1d5c29e855b0a5a 0x18c1cc85570a7e 0x27bc3b54131802e)) (q (w 0x11bc4f584990eea 0x79c4c6877303ce 0x14b42ad81270262 0xe642ab853f0a7a) (w 0x233c3fa422d80c6 0x4bc08b45818f6a 0x27ac24c8581038e 0x14b408bc46f0732)))) (q (q (q (w 0x156c2ab853d0a76 0x4c411680630732 0x4c630d85e8825f 0x1b2433f8007008a) (w 0x1efc1a28043000a 0x11bc4f583b70152 0x1f043e187850ab6 0x14f43de871f0f06)) (q (w 0x155c29f87c9080e 0x1b9c0a9816d0732 0x1f0c38189f502a2 0x8bc11f8239025e) (w 0x644096825f04c2 0x8b412480af00c2 0xe642ab851d0a7e 0x1d62030c3cd00c6))) (q (q (w 0x49c4c58061002e 0x45c3dc40a980c2 0x14ec29e853f0eb2 0x2a42ab855b0a5a) (w 0x5c031839900c2 0x1862b089aa802f 0x16bc2d684d7128d 0x148c253858c80c7)) (q (w 0x85c12d81d903ba 0x1ed413d87ea8153 0x3c0b3810e822f 0x59e25484dc825f) (w 0x10d20e3c26f055d 0x9bc15641dd84e6 0xab61388352845b 0xa5a14dc26d0535))))))) (q (q (q (q (q (q (w 0x9b414c429784da 0xabe25488d08533 0x16f21a9c54112b1 0x150448a43b78a76) (w 0x10d625184b6879b 0x46a25ac4a30969 0x1294266411b81d6 0x132e25284ca896f)) (q (w 0x25f2266c54312dd 0x15244bf44dd8702 0x16f62a68a0c8b03 0x2022021c4710085) (w 0x154c40545df8aa6 0x17b629b89348bd3 0x1822f7c5311389 0x14c430240618aa2))) (q (q (w 0x88611089be8c0b 0x234a312c1a911c5 0xe04301464984da 0x92e1c0824a8c07) (w 0x21f225fc14b097d 0xb7c41146518a2e 0x1a762db89248cff 0x25723cdc3c11325)) (q (w 0x151c48448098a62 0x17ce25285f29017 0x23b2320c5330c81 0x151c4ba48198a8e) (w 0x21f62a989a89047 0x512000c5c30001 0x17d40a245c38be2 0x7ae30581ea828b)))) (q (q (q (w 0xb3a2f8c627059d 0x18b416745f58c52 0x189e31782ce8c17 0xbca167c631059d) (w 0x19541d142f38c66 0x145634b85148747 0x7aa2f1c6b30bc5 0x1a9c17941eb8d4e)) (q (w 0x1456353851485e7 0xe8a2ebc6930bad 0x186c2f043a38cce 0x17c634f85f08bc3) (w 0x170a30dc6a10d09 0x1a842fa45c38d42 0x18a6347868c8beb 0x512316c68f0d01))) (q (q (w 0x1a3c30541458d1e 0x632d80008c17 0x1772313c65b0c4d 0x1e5c00245dd8c1a) (w 0xb6616c80048c1b 0x12138c2710009 0x1c6c002426d84da 0x98e13180048c5f)) (q (w 0x12137c26f0009 0xb4c002427384e6 0xb7e16f800485a7 0x12318c7370009) (w 0x1e0400246338f22 0x196e3c280048cab 0x12333c7690009 0x1e5400246818f3e))))) (q (q (q (q (w 0x1a363c680048d0b 0x12347c7530009 0x1b8c00246938d8e 0xe00182e2800b) (w 0x182171c54113a5 0x151c11040618b6a 0x92e2db824a8443 0x19fa34bc381125d)) (q (w 0x33434e467f85aa 0x1a7e12788528d3b 0x21f2320c2050c81 0x3d421f46a188e2) (w 0x123c14582cc8d4f 0x76c05383708d67 0x1fec00188b086e3 0x1a6634c81e48d8f))) (q (q (w 0x163a371c3c51409 0x8ac0ec471b82da 0x8ae2918573014e 0x1cde28b851d1445) (w 0x1d4e1a0849d0595 0x1da63aa82a10ebd 0xdd41a782a30b81 0x9ec3db434f86ee)) (q (w 0x9bc16447818fda 0x4040ed478584da 0x151c3c8c1bd0f1b 0x8ae28b822a8f2b) (w 0x1e5e0ff82010db9 0x1e7e2058335084d 0x4fc0f28243115d 0x133c24384530282)))) (q (q (q (w 0x166405f48538242 0x11e05f8047017a 0x133c2ccc12108cd 0x225e248843310fb) (w 0x97a416c1611059 0x20c434f88cf8482 0x234611e825e8d3f 0x16a34fc69f04b5)) (q (w 0x62c02948d38646 0x440eb48e38302 0x544476c9e3037e 0x98412d82210302) (w 0x4bc05d49098152 0x23ec15e491383aa 0xd5c02f86a491f7 0x217c40d853506b2))) (q (q (w 0x163c0b188a88d4b 0x15ac2d648a986f6 0x85c2a38908922b 0x440b4810e9213) (w 0x163c29181d703b2 0x23b40ec492586f6 0x67c0a848ed837e 0xfdc2b3492f8356)) (q (w 0xfe61fc841c8acf 0x24d626283f30b51 0xfdc2b388490839 0xec41fc43f78762) (w 0x20bc40b835a87f3 0x107432f865d10be 0xbfc1e886c692bb 0xbfe2b588790b1e)))))) (q (q (q (q (q (w 0xda2142c3e30509 0xe402d496b80fe 0xe4014805a92df 0x1aec09880bc92eb) (w 0x25f614682cc92f3 0xd5a419c54d1065 0x10d24bfc26904ca 0x1a0e25185f10d06)) (q (w 0x17c431a498182b2 0x62448346358662 0x5cc02749918952 0xc3422b417382ea) (w 0x85c455430d8612 0x10c421c49938a8e 0x151c10b89589353 0x26fe11f82589357))) (q (q (w 0xbae17582ef087d 0x1f1a4e0c2ef0871 0x27405e49c58a9a 0x2766257858a93a7) (w 0x18ca4f1c01504d9 0x133c2d849e58006 0x27162a389c493df 0x132a4f9c4cf08d5)) (q (w 0xbec1f7468b8d16 0x135447f49f986d6 0x282625e88789407 0x12d24adc4c512b5) (w 0x132a25ac6270d0e 0x12bc27c46278d22 0x134c09184668d0f 0x1f4400187888d23)))) (q (q (q (w 0x283611e82589417 0x167c2d0854f0995 0x226434482310ad2 0x14042d042318bea) (w 0xf5436345a18b46 0x15bc2c945a387d2 0x68440a866c8b27 0x239c21c4a11835a)) (q (w 0x14bc25882e50af6 0xccc19d86c685cb 0x28762b7858c9433 0x24b4111810f12b1) (w 0x2564171810e925b 0x12f42c64a1f8a82 0x2502511c151120e 0x10042d98a258ac2))) (q (q (w 0x28a61e0841c944f 0x6b60d681a102a1 0x12a425685a91001 0x28b629181da9457) (w 0x28be35281f70b91 0x982518c81b0871 0xa6c1644a33836a 0x12ac0ee48ad915a)) (q (w 0xb2c00682c283bb 0x28d6430835a801b 0x21242cd4a37883a 0xc8c20f4849883a) (w 0x166a51cc2c5075e 0x13544a14a3b8ac2 0x28f626b85aa9287 0x28fe25d83e31051))))) (q (q (q (q (w 0x76250fc295143d 0xe3a520c07d041a 0x5a41a9438f8932 0x15ac14a8a1f0b1a) (w 0x12c421c4a1f8a82 0x1082521c52f04f2 0xc0c22b430d861a 0xc361868303860a)) (q (w 0x79225bc689096d 0x14bc5174a45848a 0x291e08a8140945f 0x1192524c11d03c9) (w 0x21f2525c4cf090a 0x1184233487d890e 0x8b2230c59708ca 0x1bc45d4a4d8632))) (q (q (w 0x29461968420949f 0xdaa529c319038d 0x23d43184a558a7e 0xb4039809094af) (w 0x205410989d494b3 0x2a62a380a893ab 0x26252dc9b30e91 0x21ba52ec4070aa2)) (q (w 0xf641b34a5f8732 0x298e25c858a94c3 0x8fc34f4a658a86 0x203640684508d3f) (w 0x1d0a533ca5f0e91 0x14c43718a698906 0x155c2a087310e7a 0x296c39c83990ab6)))) (q (q (q (w 0x36c36d8a670e96 0x24043a446e38e92 0x295a371c6e30e76 0xe643988541037a) (w 0x29ae1cc855694af 0x1d0c2a982a10c45 0xd2c1c1827b13d6 0x11bc29e873b0e82)) (q (w 0x7c2ad85571202 0x27ac3a146238732 0x1cec1e289f11203 0x17c03680750db6) (w 0x18c439e86230122 0x1d241cc8a570a66 0x299c3a58a5b0e72 0x133c50846238dc6))) (q (q (w 0x295e11f825e8dc7 0xe6452dc53d0aad 0x29b62e781d094cf 0xdd204bc0970e91) (w 0x29c62c88a6f8542 0x1be2410c821083d 0x29d639e8a7387fe 0x29a253bc6230e7e)) (q (w 0x211c1bb4a698bbe 0xcb44c24a79883a 0x29f61ff873c94f7 0x21e253fc59106ed) (w 0x135c418825909c6 0x15843cd4a8192f6 0x243435a4a838802 0xf0410288110ac2))))))))) (q (q (q (q (q (q (q (q (w 0x2a1e25e837a950b 0x1b4544c0250121 0x31c06586db0d86 0x2a2e06086310df2) (w 0x1d2c2d987370e99 0x492546c5570a76 0x156c0f286090312 0x155c4bb85170a3a)) (q (w 0x25de2a88a788313 0x29f439e834b0702 0x1d345468a8b0df2 0x1d2a546c1890776) (w 0x1d245468a8f90de 0x25c39d86230e7e 0x2a461c0873c951b 0x14e44a081cb12b9))) (q (q (w 0x2a2c2b085b30776 0x100411780970e76 0x1cfc437874b0df2 0x2a3411f874d0c46) (w 0x1cec311873f1522 0x25ca0e5c749012e 0x17e41ab80650772 0x1d0c34a874104f6)) (q (w 0xa8414f82a310be 0x1c5421089850cbe 0xd2c29c87450e6a 0x16e454745f98702) (w 0x1ac13e88de8d2b 0x240213ec5390bf2 0xd2c31c85910bbe 0x150c24685588bf3)))) (q (q (q (w 0x9ec1dd87410e96 0xd2c1c3835d1056 0x18c601286308e2b 0x35c38a805f0122) (w 0x1b0c2fc85d10db6 0xe1c29c827d065a 0x120c2ac427d8696 0x1cec13e873c8bf3)) (q (w 0x3343a48695012e 0x72c39986230e7e 0x1ce443d8748812f 0x188c39f8a7d012e) (w 0x124c32940978df2 0x276c40a825a8397 0x1cc44dc874884fb 0xebc53c4097812e))) (q (q (w 0x29e234ac3490927 0x115a38ac9410a16 0x1d1615085df126a 0x20ae3118a730e7d) (w 0x160a338c28d0ce1 0x29c08748df9266 0x1d22499c1db1203 0xdb24b9c0970736)) (q (w 0x11f42aa4a7d86a2 0x9ec3a187410a7a 0x217c2c883570bbe 0xeec20c865f0cba) (w 0x177a545c34b0a62 0x1d043a1827b0bee 0x123424183bb0a62 0x1cdc54085550e96))))) (q (q (q (q (w 0x17de1a58747047e 0x1cc436d822f1509 0x6d443489f504be 0x2a2c19686c301c2) (w 0x15443a385310b66 0x218a2fbc5f70e9a 0x1a4196874104f6 0x1b0c2468731077a)) (q (w 0x3842aa89930db6 0x14ec060808f01b2 0x29d42fb874b101a 0x1d1c1c9873d0e76) (w 0x25cc39c874906fe 0x17de311873f012e 0x177a361c54d03b1 0x1a4056473793ce))) (q (q (w 0x29d62c8867493cf 0x167c35b88f714d1 0x15543a685b70aa2 0xd2c29d855f0ad6) (w 0x1d0c32385de94d3 0x120c29a827b0b8e 0x12e42aa874108de 0x16342c784af075e)) (q (w 0x1be22e3c34b0a76 0x15ac534874d0466 0xe4c39e873b0b8e 0x25c1bf86230e7e) (w 0x17dc39989730e72 0x137c2d445c78e92 0x15ac43c85550df3 0x1d241f9853b130e)))) (q (q (q (w 0x171e311873f0b8e 0x261e1ae81cd0879 0x23be23288ef08cd 0x14d442f881b130d) (w 0x253629a894c930f 0x9ec21889870c8d 0x12343a187410bbe 0x1cfc2aa846f0906)) (q (w 0xd541ce873906fe 0x261e04b862312e6 0x29a62ef88431299 0x120c24687430e82) (w 0x1b6c1de8a8b8aaa 0x20ac4c387310446 0x1cfc1aa839d0a76 0x1ce404b837f0c46))) (q (q (w 0x1d222e3c5c712e6 0x171c36dc73b0726 0xd2c36d45c7812e 0x171e39e80970b8e) (w 0x1b6e31f864d0879 0x219a415c0cd10cd 0x154c150898914e6 0xd2c2dc837f0e86)) (q (w 0x1cf41c9873b0776 0x171c3a58749012e 0x25cc39c85f70e66 0x17324c3c6230e7e) (w 0x1d04257847d0866 0x17244a6858304ea 0x11f6298885f103e 0x2a2a2c1c5511021)))))) (q (q (q (q (q (w 0xeec1a5837f0a82 0x25c39e83930e76 0x1ce42e3874b0e92 0x29dc311873f12e6) (w 0x197c4c4841c8e83 0x1d0439881ff08fa 0xd2c1dd898714ee 0x1d241c9873d0e76)) (q (w 0x1ccc2e3874b0b72 0xdfc4b987390bee 0x25e311873f012e 0x204a23ec18d0b7d) (w 0x142c53f45bf8aa6 0x1544210869d0cba 0x17de11f8a808b8f 0x13d2311c8c90085))) (q (q (w 0x1d06257869d8646 0x48c26d88bd1369 0x25ce29e89ba917b 0x10722fbc5470bed) (w 0xebc2af89239246 0x14ec4dd49878b1a 0x5760ae86829313 0x1552341c34f12bd)) (q (w 0x29de29d8a738932 0x2a2e33e892b06e9 0x251a546c5510159 0x7cc2d785ad08fa) (w 0x2a4613d88b8951f 0x2a4e29a843108e2 0x256254ac1a104b1 0xd0427c4a1b9436)))) (q (q (q (w 0x2a664ff835c952f 0xd6254dc59106f1 0x29e254ec38704f6 0xecc1fa8a9f869a) (w 0xd9400983689543 0x23ce01588f29547 0x2a961dd853112fd 0x25161de80d31289)) (q (w 0x16dc1de80d30839 0x29e2553c38107fa 0x2102554c3ff018e 0xa341b34aab871a) (w 0xaac232407b80f6 0x2abe08181d4955b 0x28201fc03f016d 0x102c2d74ab181b6))) (q (q (w 0x150c5004ab389aa 0x28606c80a09403 0x239255ac1690219 0xa2c1b54ab78362) (w 0x2aee10d858c9573 0x2af626085430ad6 0x137255fc5450d61 0xd5c3c386390b22)) (q (w 0x994134826706fe 0x9ac13289209583 0xda417d836a9243 0x2b160d981409587) (w 0x10724fcc9f906d1 0x762563c5b9019a 0x126c39a4ac98a82 0x118626784609597))))) (q (q (q (q (w 0x120c566c5550a32 0x222e1cd888a959f 0xa1255cc5491571 0x138c12e42858a8a) (w 0x2b4e290858e95a3 0xd9a56ac2171109 0x287256bc0770516 0x15c41d64a1d8972)) (q (w 0x126c2ad4ad98812 0x248629b892095b7 0x13c256ec33309ed 0x13c256fc4f9062a) (w 0x49c2504ae189b2 0x2b961ff841c95c7 0x112256bc39115ad 0x146c292844f156a))) (q (q (w 0x2b9e090813e956b 0x298a574c9730f31 0x155a531c5430ad6 0x2bb629f8aeb8726) (w 0x276621c83af13b1 0x14ec2b5853512fe 0x2bb43c18aa50f3a 0x19ac31c826b04ca)) (q (w 0x2bc60e4851495df 0x14ec2c587510abe 0x1e7425780f1079a 0x10e421e83af00be) (w 0x14d44bf835d154a 0x9941348aed0f06 0x1e8448d864704d6 0x99c31c866b15de)))) (q (q (q (w 0x99c54d855304d2 0x1dfa135c55304d2 0xe041c28783071e 0x2a6e1cd885a92ff) (w 0x11c4239877f0e6a 0x1e4a135c97f04d6 0x2b343d0473593d6 0x24e43ce83bb1582)) (q (w 0x245c3c185350e6a 0x1e6413587930906 0x9ae3c38ae90f1e 0x1cd61358a6b0f15) (w 0x11bc3c789211595 0x1dfc1c182b88f27 0x36c04881bb003e 0xd7a133c26504ce))) (q (q (w 0x9941348069078a 0x1b84036826684cb 0x252c460826304ca 0xe6423787930ce6) (w 0x1e2c52f879d0a5e 0x1e1c574878f04d6 0x14fc3c185410ea2 0x1e2c1cc855b0e6a)) (q (w 0xd92132c79904d6 0x20a2133c3d90a8a 0x15340ed426987b2 0x126c48b426b80ee) (w 0x1b8603b89928ce7 0x1d1239ac39310dd 0x120c49c47458aa6 0x72e1cd81ca8ea3))))))) (q (q (q (q (q (q (w 0x1dfe0de854b03b5 0x1dfa3c3c40b1405 0xa4162477f8206 0x1f342a987e48053) (w 0xb4419a89428f17 0x1f0c001865a8f1f 0x1e86039865a8f27 0x248608181bf03ad)) (q (w 0x22024a1c2a709b9 0x67427848818332 0x252e1bd891f09a6 0x47e08f819d0281) (w 0xd8e00983630535 0xef42e880c71279 0xa8409582b8927b 0xe2c428497f8086))) (q (q (w 0x280e00a810c90a3 0x2a960a1817f027d 0x2122560c43310d5 0x1afa565c3bb0ac2) (w 0x164a566c0d5019a 0x17122c9c151123e 0x1722574c06500d6 0x7cc4bd4aef8776)) (q (w 0x5b40f6815095e7 0x4ea0b6c58f0b16 0x23a257ac0110012 0x242474c561040a) (w 0x108257bc0330722 0x2b0257cc32d0196 0x8742c64ac18902 0x18ba57dc5190a3e)))) (q (q (q (w 0x1a8257ec39b14b2 0x2a2c02146a18696 0x8044a04a8b8542 0x4840f24aff8782) (w 0x241c171862e9603 0x1ca40f2811d1607 0xdfc4374b05837a 0x18bc57a8794960f)) (q (w 0x2c26039832e95eb 0x1c72585c5411375 0xe5438f872114ba 0x1c7252ec86f0716) (w 0x1b04073832d15fa 0xf341b8800f00aa 0x18bc2e380730646 0x1c8c2db84010e42))) (q (q (w 0x24b436c80c514ba 0x2bd45838b0b0e4a 0x91438c86f70e5e 0x8f40c2818b0302) (w 0x8bc2a081bd028e 0x29ca317c7291606 0x100454546c18a82 0x297c37b87230e42)) (q (w 0x1c9c360871d01d6 0x6f40f2880b0246 0x2c2c50f872f0e4a 0xdfc3178b050e52) (w 0x155c04285410aae 0x126c2aa462f8a82 0x292236cc5410d83 0x100420e480b847a))))) (q (q (q (q (w 0x1c640448868925b 0x155c1cc87230b72 0x18bc39685410e52 0x9ec51786468e33) (w 0x26ec39387250bbe 0xeec23785410906 0x1c8438e83ff0696 0x2bb41bf839b0e3e)) (q (w 0x1cb42a089310aae 0x18be37b87190c5e 0x15043178a6b0e45 0x1bde2a08a6a8c5f) (w 0x1e3238cc3930b79 0x10f2394c54d00fe 0x3bc074878d84f6 0x28be039879481d3))) (q (q (w 0x29760808009027d 0x162419c3911065 0xdda539c34501c6 0x18bc395487390e6) (w 0x2bd625d88788c5f 0x133257ec52903b5 0x133c4bd4b038212 0x2c1e17e8296960b)) (q (w 0x166a585c49b0ab1 0x24fa2cdc56107fa 0xcb4211493f8776 0x2c3626784c28847) (w 0x2c3e2a582071241 0x9f44ed8a0f12c1 0x236611f88d884fb 0xc6c11649db81ca)))) (q (q (q (w 0x2b72588c467141f 0x2bb43954add89aa 0x11843974b138e3e 0x213c02185610e4e) (w 0x1c744a686391192 0x146429e839b0e4a 0x3b407585550ab6 0x18bc38b853301de)) (q (w 0x2c4c1c083bb0696 0x10c46580e881db 0x120c38e87250e4e 0x11bc0758499091a) (w 0x18bc38b853301d3 0x2694076872281d7 0x1cac58980eb0e56 0x3b61cb888681d7))) (q (q (w 0x2662077c1f703a1 0x22dc4a6471d872e 0x14e407485548e47 0x1cac29d862f0e2e) (w 0x1c7a074c0eb0e5a 0x3ac39680e90e6a 0x3ae26b883081d3 0xe341ec8ad30d61)) (q (w 0xc4c217462f8a8a 0xf2e17383ca8d63 0xb241668311038d 0x48404381408e2f) (w 0x3a6074872a8e3f 0x1cbc2a98acf0e4d 0x3a6074872b0aa2 0x1c82230c48308c1)))))) (q (q (q (q (q (w 0xac04840e981d2 0x13e418a81668e43 0x5414b472589e2 0x1cae26b897a8e4f) (w 0x21e21b1c2fb06c5 0x1dc3d0472d8a76 0x1e862a18a1c8e5f 0x47a427c54d12d5)) (q (w 0x152c490411f890e 0x19fe1e8867e910f 0x8aa353c5370d4d 0x16cc541422b8ad6) (w 0x1e3e16e878e9197 0x166a474c53311d1 0xe0c350459b8b66 0xbfe2a282fe8d43))) (q (q (w 0xb922e4c5310b91 0x153452042e585ce 0x24962a389249243 0x288a1edc5b507b5) (w 0x16cc542496b8a8e 0x21ce2a888729333 0x252a2e3c3fd0b8d 0xb6c208494b890e)) (q (w 0x16cc474440f881e 0x166e2a8859a8823 0x22f2350c5350d41 0x14cc4cc48bd848a) (w 0x171e2db85c691d3 0x22b616480131159 0x26661d883b9059d 0x10c407a85370879)))) (q (q (q (w 0x88c45f88a4943b 0x1f62a283e700fa 0xdca452caf106b9 0x145c1508457126a) (w 0xd5a45fc6770c8e 0xd2c1c1827b123a 0x24d624d8938923b 0x288e1118891124a)) (q (w 0x17c07886db06b1 0x14d41c388bb06a6 0x1dcc3b5893b0862 0x120c24684990eea) (w 0x1db4498822308de 0xebc1f083e70ee2 0x25fc21e43539446 0x23244b4864d06b3))) (q (q (w 0xd2c4a686390c7e 0x1b6e29a84310706 0x5c3b84a238ede 0x1db449d8a23077a) (w 0x1ccc23783530dbe 0x1dcc24187750936 0xd4e24c876b091a 0xd4a511c2fd06f5)) (q (w 0xd4e498853b15d6 0xa62520c0730ccd 0x2a0e56180150886 0x115a542c5530fe5) (w 0x2b0e21884578542 0x14aa4f2c7e713c9 0xe242134ad38ad6 0xa841bc43898682))))) (q (q (q (q (w 0x1cc54443798aa6 0x1534480826a9513 0x6f4394490180ee 0xe3407280909627) (w 0x9b41f7836c962b 0x1f5a58bc2d305be 0x1c4a58cc40107fe 0x2c6e58c870507fa)) (q (w 0x85410b854d162d 0x2c4c13880771626 0x211e4238374962f 0x1dc2a68b171155) (w 0x1b440018692962f 0x1ac635884288da3 0x289a58ec1211369 0xe643dc87cb0776))) (q (q (w 0x107a58fc37f0726 0x199412680bf009a 0x1abc35686190262 0x32411985b5020e) (w 0x1abe33987b8809b 0x1f2c58c804d0776 0x32458f809101b6 0xac03687050fae)) (q (w 0x3343e5404d8f12 0x35c0488399163e 0x1b4015804d0d96 0x1363eb87890e0a) (w 0x1072014c28d0051 0x11258cc42105ce 0x3a44e3404581d2 0xd60748034938f)))) (q (q (q (w 0x16ea2f9c0e90be5 0x3a42e245bb81d2 0x170607485c08b8b 0x11a000c0e90001) (w 0x3a41b0404781d2 0x170e07485c286c3 0xd3a0a2c0e90289 0x3a4118434f81d2)) (q (w 0x226607488988463 0x2ba2341c0e90d05 0xe9420640e981d2 0x2c7e19184f895d3) (w 0x1f4a4b8c50712e1 0x126c27b4b2190de 0x2c961c987d29647 0x2c9459086731005))) (q (q (w 0x116c2488a469643 0x9ec15982b50fd2 0x1f14369835d005e 0x132c2ef8b211646) (w 0x18dc34481930662 0xc8c18285f51132 0x129426284211632 0x644132850909fa)) (q (w 0x5408942b582ea 0x50c16684b9097a 0x1f4a198c49d09e6 0x2a8c13646378702) (w 0xf441a88a4786ca 0x151401983311432 0x2c861c287d28663 0xdfc1988b278f66)))))))) (q (q (q (q (q (q (q (w 0x200c198c6370f8a 0x16840c88811098a 0x18de2db84010466 0x146429d88ef0fe9) (w 0xe043ea4b298ab2 0x2cae29d853f0f8e 0x2cb624d837f0ab2 0x184412682b50c6e)) (q (w 0x164446488c10cca 0x3342ff86070c02 0x159c40885a1102e 0x16dc200859f0ad2) (w 0x204459642b58466 0x17fe11985b70802 0x10843348131017d 0x132c193830f0c03))) (q (q (w 0x1ee2193c4010b42 0x2572303c83b0bbe 0xe4c303495d9332 0x19742c8895d0ab6) (w 0xc9c26385f31632 0x159c40b80cd032e 0xd840f3826509fa 0x5d42e186890bf6)) (q (w 0x167c2b485a1094a 0x126c11985b70802 0xad40e881550bfe 0x25c40e181e7012e) (w 0x16dc200859f09fa 0x126c04b43278466 0x1f1a303c1e70bff 0x181c339c6731272)))) (q (q (q (w 0x10040f380971022 0x1372344c2330b6e 0xe6c3da87d50566 0x21b449c837f06ba) (w 0x217c307859106fe 0x156c2db824d0c22 0x167c27e8811102e 0xc9c344849b0b6e)) (q (w 0x100406681e7012e 0xbbc20f43278466 0x226413c83290872 0x1fa426384c901ee) (w 0x127424887f30f66 0x185c40d8665090e 0x12942db824d0c22 0x18dc57c42ef88de))) (q (q (w 0x1f4a308c4010b6e 0x19742c886898bbe 0x12743f987b30c22 0x17ec40b8197090e) (w 0x16840ba84a50b86 0x16dc200859f0ad2 0x168417781550466 0x9942b485090ace)) (q (w 0x79c04b82b503a2 0x167c27e83270386 0x16dc066840112e2 0xac45842ef8466) (w 0x21b60c881430c23 0x144178815b1131 0xcc3d9832d083e 0xa341644051803e))))) (q (q (q (q (w 0xdf41c0829d0f8a 0xdda0adc78506ee 0x1ecc3e9815b06fe 0x131c26480510d12) (w 0x14613284a50802 0x50a0adc61115cd 0x144369802f0366 0x175c332815b0fe6)) (q (w 0x183c30a86170b22 0xc9c177886d049a 0x25c15a81d101e2 0x205c06681c303ce) (w 0x13f42b385a112e2 0x16dc200859f0ad2 0x2c8457c40518466 0xbc01986d30f66))) (q (q (w 0xf2c3058658856b 0xf2c03289d285df 0x17c42ee8657012a 0x108458c8305059e) (w 0x178c2528095883a 0xbc630b86650c1e 0xa741468a3906cd 0xe041be87b30f8a)) (q (w 0xdfc45887d3070a 0x185c33282b505e2 0xddc3e942b580be 0xad412681910662) (w 0x3340e188f71006 0x20442d084c5102e 0x99402885690ace 0x16dc11984010b3e)))) (q (q (q (w 0x93431b8094856b 0xad430985e70cc2 0x129406681c304ca 0x15a42b388110b42) (w 0x8cc2db84010b3e 0x79c04b409580a2 0x46a04ac095056b 0x17400d80010bd6)) (q (w 0x274a000c0bd017e 0x274a00dc2cf0bba 0x17613285c10bb2 0xad41bf8adb0129) (w 0x2c64182801a8237 0x1644098865d0842 0x19403484a50c9e 0x108418289988037))) (q (q (w 0x1742f1865d083a 0x1a413284a501d2 0x180202ec06b00ca 0xc16200830f060a) (w 0xca413b82f30cbd 0x26640ac81571632 0x176c2ee81450c16 0x10841918b22828b)) (q (w 0x27405e85e30cba 0x12942628305028a 0x19403481750322 0x51620085a104ca) (w 0x2c6431a81931131 0x7405f41578842 0x4140847908b6 0x182c4cc84cb06ae)))))) (q (q (q (q (q (w 0x176c2ee86290c5a 0x217c46480bd013a 0x19a432f865d0262 0x5d425280cd02ae) (w 0x742638b28803b 0x142427e805d116a 0x994035806500d2 0x3342b3859f0ad2)) (q (w 0x204440b85a1098a 0xddc11985b70802 0x6c40b849b028a 0x159c2cf856904ca) (w 0x16dc20080cd0b42 0x2c943dc401b8466 0x6c24d8672803b 0x79c15a82f1049a))) (q (q (w 0x20442d080cd04ca 0x10042cf85690ace 0x25402882330b6e 0x1abc3e9401b8236) (w 0x14600d8551056a 0x1ba402689390fa9 0x15442cb87cf0912 0x14440b893d0a9e)) (q (w 0x16dc200801b09f6 0x14642ac404d8466 0xad2028c48911de 0x1204233404d809a) (w 0x1f4a02ec4330242 0x13600d8551009a 0x1f4c1bf80510f9d 0x6c2a8854f009a)))) (q (q (q (w 0x16dc20085a1098a 0x3d439e401b8466 0x6c15a404d8f9a 0x127c01981428037) (w 0x9ec4c0843880a3 0x74204ac3f90776 0x41c595409d8372 0x10741bf85590a5a)) (q (w 0xbf4279411b8b6e 0x47400a829b055e 0x50416682cb0242 0xe6c0e5803300a2) (w 0x24e43404051922e 0x11c42188094828b 0x1fd43f58539064a 0x41449c87c70f6a))) (q (q (w 0x50c0a08121028a 0x207c08d82651036 0x14458c89170d6a 0x1ae433284210646) (w 0x64415a86070802 0x6c35d8619049a 0x165c2db80cd0466 0x1ed419686d4812b)) (q (w 0x14404a802f1272 0x1ae433284210646 0x64415a86070802 0x6c35d8619049a) (w 0x165c2db80cd0466 0x16419089ae812b 0x13cc01780d70282 0x1e94257832d0d92))))) (q (q (q (q (w 0x1e6c1dd857d0dce 0x14404a85330ac2 0x46c2cb84210646 0x19941268191056a) (w 0x100435a881f0d72 0x1aec30c8607122e 0x16dc06682330036 0x1e941c287b8812b)) (q (w 0x103c04983ac828b 0xccc19d8793017a 0x2cac1dd814500a2 0xdfc2ac85170a36) (w 0x46c1d78917012a 0x100420a85970c0e 0x199435a881f0262 0xad412681910d72))) (q (q (w 0x8cc00d86bb0c32 0x22c2028c5b7019a 0xb341c087c5051a 0xcc1bf83110fa6) (w 0x46e4f182c8812b 0x256019837f012a 0x48404a81c70235 0x2c9c01981430282)) (q (w 0xb3a04ac19106fe 0x250c154835d01d2 0x14e41fb84dd0696 0xb2c163883b04ea) (w 0x1fe413287d3038e 0x46e3f9854f0562 0x111440185930de1 0xeec1de80ff088e)))) (q (q (q (w 0xe4441d80150536 0xebc3fd82cb058e 0x1f4a0a2c0330562 0xb440a2829d06ea) (w 0x504090811d0236 0x15208dc0330286 0x164c27980410642 0x10616885430972)) (q (w 0x14cc2b086870af9 0x10408941459006 0x10f4159845a8083 0x206c29b84710862) (w 0x55e35b86790d6a 0x12e4020816709e5 0x55c3f480ff020a 0x4743f9854f028a))) (q (q (w 0x50407881150242 0x2be4369802f0286 0xebc191811b0f66 0x25420e84211632) (w 0x217c20085970386 0x1adc47b86b5103e 0x9340c886b90cca 0x186402887fb056a)) (q (w 0x334119801b0d76 0x2742e140418b6e 0x9fc0cb85fb0002 0x5cc21d843d02b2) (w 0x1fcc2a7843102ae 0x4c4200832d090e 0x1ad440d86bb0b9e 0x11bc3fc86b70cf2))))))) (q (q (q (q (q (q (w 0x624887e90a6e 0x6000849d0f65 0x10d42b2809b03d5 0x170421c861b0b86) (w 0xa9415985fb0bfa 0x4540b9845b032e 0x1fcc09d854f0862 0xca43698487005e)) (q (w 0x3e424e87b3065a 0x407881c502aa 0x206c24887e90a6e 0x64435b86790d6a) (w 0x2c9a000c46f0ff2 0x1040008421093a 0x79c15a826500a2 0x1ae430c8665049a))) (q (q (w 0x16dc119801b0d76 0x1b02000c0cd0802 0x1254329401b8a7a 0x14647988b08083) (w 0x1a3204ac4311521 0x204a04dc7dd0006 0x1714167409d91ee 0xc9414f82b681f3)) (q (w 0x46e0698a2881ff 0x288a0a2c4b909f1 0x15b41f6415585f6 0x25ea0abc58d06f6) (w 0xbdc16240eb81d6 0x504005813c82b3 0x5ce29188d482cf 0x14a0bac52f134d)))) (q (q (q (w 0x646012892f0076 0x5360a3814d044d 0x65e1fd83f512bd 0xd9a0dcc3bb158d) (w 0x71614680750722 0x12ac254848311dd 0x72c1cc87dc8397 0x6c43a341cb93d6)) (q (w 0xa960e587fa83d7 0xb5c22487270895 0x1ffa157c4ab094e 0x129c1d783bb06f6) (w 0x1d1c00b87dc8567 0x1f0c35087b0859f 0x28aa178c3930736 0x1fea179c3f307fa))) (q (q (w 0x42c4f280f105e2 0x75416e82d705c2 0x1cc0488a0b00e6 0xb8416e82d713f6) (w 0x1fc4129824f0c1a 0x1a844fe42fd854a 0x14f43e189e501ea 0xb7416b855715da)) (q (w 0x1fea182c7fb05c2 0x1f440f583050ab6 0xbf43b082a50fe2 0xc1629d858c83d7) (w 0xb5c25481b512a5 0xe64187c4a705ba 0xc9e3fd81eb0736 0x14e4159832d1239))))) (q (q (q (q (w 0x26c3e8802113ca 0xe644fe848d0f86 0x1b443a387fb0726 0xb7416b81b50362) (w 0xbf43b0824f05c2 0x26e193846f03d6 0x7ae25384ad0609 0xb04187838b055d)) (q (w 0x12342e684ef0ab6 0x12ac25384a90a7a 0x792157c7e70ff6 0xb060de82b3824a) (w 0xb8416e82d71415 0x26c0a782c085fb 0x1d458a42c188aa 0x155c07a82f0860b))) (q (q (w 0x53c3fd82b30a3a 0x1d8417e84550136 0x26e15787470582 0x26a157c0750121) (w 0xd84313409b8362 0x12b429d858a8583 0x6f44d142f1894e 0x26c15287f085fb)) (q (w 0x112c50184488137 0xc3e00b8096854b 0x23bc3ee834509dd 0x1fec25584a70952) (w 0x53c04d814b036e 0x53e0de89008297 0x52e0a584830ff5 0x121c25584a90b31)))) (q (q (q (w 0x334386414b8296 0xd2c15082f310ce 0x1f443d883bb0aa6 0x1fc448b839b0f86) (w 0x26943ee85b90296 0x24e43ff809b0eee 0x1fec2ad837f0ff6 0x6de2a082fc8297)) (q (w 0x2872178c2f10ffd 0xb7420642f384f6 0xa8439b42fd85c2 0xebc1dd82f0864f) (w 0x12b417e85a885e3 0x6da17ec4150952 0xad43b0854115d6 0x52c24d809b0eee))) (q (q (w 0x2324193409b8ff6 0xe0420e414b8b22 0x11d436d41b78776 0x129c25484f0864f) (w 0x2bb43e143318136 0x1d1426e8800868b 0x253431c85911192 0x1ec415082f10696)) (q (w 0x2bb41cd87d10f86 0x10c4198846f095a 0x115a1b0c55706fe 0x23dc33c85df0a1e) (w 0x153c1fe859b0d6e 0x87457683ec875b 0x1ffc29d81eb0b16 0x129c17082d7095a)))))) (q (q (w 0x7ae198849b061e 0xd1c170c0e114ad 0xb7425384a909ea 0x126416b849b061e) (w 0x15fa1e5c09b0662 0x1d8417882f311ce 0xd8457685410f86 0x27f40e587f108de)) (q (w 0x12343f3852f0e8e 0xd1c070826103ee 0xb7425384a909ea 0x158404d849905ae) (w 0x1f741e588010b66 0x7ac198849b061e 0x397 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4685909879624235917343),(1,1053962173398220933),(2,10470064156),(6,8560262142083443769477),(11,1843241),(13,16711983273),(14,14563328084),(20,65289853509024612403519621),(26,3166850113202627131669033295454382120826470417),(31,66498963782546637051822213),(32,136904567357609),(33,13208332683068834390054),(34,47522051017481406482645614444041871364),(35,389300641935232441916208542080817074249745),(38,1026913079789002789),(39,108203214782563847118823462),(40,1117011466186391709),(46,130857387729065),(48,14093884498192089227295),(49,140202632265900),(61,8117540287063193264261),(62,139102516584605),(74,19275915564526236647572706930163220500),(75,1376296),(76,19608161693956502602547372067530203165),(77,1925297),(78,15532689986502424977493),(80,119859720757403),(83,1098977826827509908),(84,1139516820744831124),(85,812120101089506725772176728081),(86,292188911588520834529724375060),(87,106114818891936),(91,8117549265122437005452),(116,15089819494550180372486),(117,9408979016953410076861),(118,123709823721632),(119,93094261502033005851738132),(124,262470492037476332790507159556),(127,812120101421584155593287475268),(131,114852638899398225093468220),(139,9298185943824139460677),(140,1035932379846680744),(141,871548477895258300936769511453),(143,127005338443912),(148,2596462903820604222816333704167455),(151,125355601207437),(152,3547423),(153,846786653983331405525146026057),(162,1139538264443191472),(165,8376927351593283010995480424947750),(166,864795044384989340),(167,1026937825176912004),(170,139101979844796),(171,626471413061271037147977580700),(172,66801121450496542247518344),(173,1117020266440237220),(174,37480722203628425615786021),(179,1044931881915957381),(182,76473782561669116780339374),(185,139104060407987),(186,21270183501184687682448588200282234940),(196,9408960992659295944872),(200,579414275919322380636620177541),(202,1148555359436939483),(203,119687567288493311217205314),(214,128655813984433),(219,871548477895258300936702566432),(220,871547570167862407739535269919),(221,972888031169323141),(226,120960574890117),(227,15436726471),(229,16712032449),(233,314474553190408551085539557407),(234,103366241058964),(238,15436906723),(249,140203437580460),(260,1053948428361777309),(262,1053946228801650845),(268,9003074083391569952837),(272,139100369068205),(277,9408969986663605567636),(278,13826064583),(280,4259616578594857141790073091914923799635935276),(293,38388006895679902000398401),(305,1081411),(306,67),(307,9335065929974743187652),(308,1148557009039925461),(309,117110136520868),(310,1613956),(311,1630340),(312,1728644),(313,1859716),(318,1148546560793419936),(322,9335025395928628043977),(330,1148557008905412789),(331,954875284611965060),(332,1026932878649892996),(333,1026937276964839556),(338,604186074354943536044875022504),(342,14631469267),(343,972894628238917765),(345,1035932379846656168),(346,11274821685),(352,33551602663459632861003820),(359,15771959392),(361,1679492),(364,1695876),(367,1794180),(368,140200685994129),(369,136901815607429),(370,316950433490394291414177030221),(373,107598678058756989990314020),(375,20605184100368234344513846969725632540),(376,1121525506341838933),(377,881444743842984925567394422825),(382,17114685537),(383,9408979024651333779644),(385,108203214755541699263078479),(386,1013427027099844741),(390,487342838059039030530517150028707184369696),(391,1843368),(403,255046176864326375480163336233),(407,1031423832416747653),(408,1925352),(418,16712032340),(423,8052963399303364421297108674953220),(425,1139547607808778304),(428,32705069114394032561562431790843370025581464289321),(433,125359158239381),(435,990910679573102740),(439,9335115471769868869780),(440,73752887527039391577047177),(442,1540282755513507910),(444,12618036865563303231561),(445,139104060407996),(452,1013431976714739913),(455,16711852233),(465,129661795582611912733114394),(470,314474552969101674194794111049),(475,1121531005711491109),(486,136901345706132),(493,314474552120375782775898505247),(507,2596462901704283057712883156107296),(514,140204511314031),(520,14020097521897922011165),(529,871548476862218111511355981841),(550,1062977070777794724),(552,128655814000800),(553,1071984270166614182),(560,140204444541154),(561,136904768757941),(574,16040476847),(585,4482729470723966991411326340448288),(602,269902968788186869195566759980),(603,1765480330611507246),(607,8781695134059420057773),(609,76171108339870595208839340),(614,9335097462319832473764),(622,12618144956902162473030),(650,126035018231867610875183154),(686,139104932921560),(691,115457138711701986202050622),(704,8560320698775009263749),(705,115457138711705834291388478),(712,3383639),(714,2810185),(717,14093884498193632993367),(720,14093889002892771967038),(721,1139547059999326365),(733,1751936540138848260),(734,972894631594852533),(735,12618036868861905264725),(736,1787965337157812228),(739,314466089676631058707153944607),(740,1032480683002335215376782622780),(741,765085634516693075998571724820),(743,3547445),(744,102762273731957281459183645),(746,140204712542383),(751,103366958043230825345597513),(752,3547421),(754,15827837891681710653510),(756,103366958043227526810714191),(758,107598124629397786098835497),(759,102763306749625409193877524),(761,314470321470415540720478142508),(762,14499618272979467206722),(763,1148557008905445557),(764,136905574113496),(767,16712015912),(769,314471832406338143370275766292),(770,128150748948012475185659933),(772,9408965505607322312882),(773,14794766178158820032578),(776,16644382857),(784,3449161),(785,15237474531176885067814),(786,1071967223843987592),(789,19275915527383199544317861489042161672),(791,1139534415078588564),(792,92368708640808),(793,15301902436),(797,1148555358832672879),(798,3449173),(800,2535551290943898797158613677056029),(802,38388006850642804872568861),(804,70730462455180858096132256),(806,3481957),(808,9261116804849248575636),(810,13422854216),(813,14228160596),(818,3514721),(819,12885983296),(822,1148548759615291564),(823,3449189),(824,7859218307238809895077),(826,12618104422856248696905),(828,3449191),(829,3481959),(831,1139531116745236680),(832,16912515196),(833,3813588059840100953666047759917634908878028804),(834,15436120166),(837,1783486482179801134),(838,15033466976),(839,12080676916),(840,127558852821167),(841,9664757776),(842,4482934971793577690338725817147424),(843,38386973832974677473402909),(844,623995531359193124633513787540),(845,38388006855147505152696351),(846,130857722839121),(847,1148557008905445536),(848,3800484190580992712740),(850,8458230324885248585012813404741700),(851,107598382910851808959569961),(856,1013430876934627488),(857,8449581680390435315848),(864,16712106153),(865,959370086871089300),(867,136354073264332),(876,16711590057),(877,2109625644956638050465994297081897),(880,139102516682933),(881,1148546563343655089),(891,16711950517),(892,1148555359839658206),(895,1081374),(906,174245343444566197243692767160099404218400),(907,8560325196876273451144),(908,1121513419298078901),(909,9335178535360200933549),(910,1013420428419661972),(911,1044962118955507873),(912,972870438983204997),(913,107900356057288093106585673),(914,9372008966515296960686),(916,959366238378991749),(917,140204712640687),(918,1148557009912430780),(919,12147925076),(922,16980582613),(928,130853695758417),(936,16980582631),(937,8302007721203017785480),(948,8486403092793753395252),(959,125906229469332),(960,9371972920119111884869),(963,140204712927439),(964,1081430),(965,126459138990180),(966,881448370657337264749968695332),(967,9408974512256620175567),(968,1098977826223325317),(969,981901280825409620),(970,1139510222869659781),(971,810733703222796349),(973,2596457951153051749317209468690461),(975,1148541614803321039),(976,139103590383803),(977,17046732926),(983,16711999713),(1028,2596457951153457568679633971986452),(1029,106114818891945),(1030,139103925969056),(1031,846776247090651269),(1032,115457138711705835902058558),(1033,12618104422856315822165),(1034,1148546560793501868),(1035,14093889002891698135102),(1036,6896645719727638112269359454502980),(1037,3416421),(1038,1481735960357691462),(1039,3416445),(1040,115154907121677145612091424),(1041,7221164273386064983183097988948036),(1042,1540282755513507891),(1043,8707854093673433104436),(1044,1148557009039884501),(1045,174244179944084812892511682725465024897055),(1046,1148555909729329329),(1047,3383679),(1048,1139539361538744494),(1049,959382182841196677),(1050,16443154556),(1051,108203214782563847118823494),(1052,136903760969800),(1053,14563311688),(1054,14563409992),(1055,1148557009576755388),(1056,990910679573217461),(1057,2810197),(1058,274854729019115366590001463342),(1059,1589822351414583366),(1060,21270224100671354684636769964616515616),(1061,103669669072943054303297556),(1062,19608465930100859682899665421626540052),(1063,8117540287063797440645),(1064,136904768757973),(1065,1148546563343458440),(1066,2941271),(1067,140204511649982),(1068,140204712976577),(1069,136903694819497),(1070,107598678058756989319151652),(1071,3416405),(1072,2892117),(1073,1967626492090101650069814245589012),(1074,73753182891143743537709225),(1075,21270041497080665636292930020198367264),(1076,128655813943456),(1077,1044962122311188649),(1079,16980582616),(1080,19275672131039408277628379748389519372),(1081,945889557894546081319138033751),(1082,103064505213886385210654752),(1083,119303454654494),(1084,1148557009576886460),(1085,16711876809),(1086,140203236540585),(1087,81919253839900),(1088,1053948428160475305),(1089,119309091799092),(1090,106115489931424),(1091,1031427681311695017),(1092,136905640345652),(1093,136905573867689),(1094,9187451436739129737268),(1095,136349441753140),(1096,139103590645948),(1097,1139544861982556339),(1098,16980549716),(1099,140203236565161),(1100,262470492037476332793191841836),(1101,140203773083820),(1102,16980549684),(1103,134703596765236),(1104,106115624304809),(1105,846776247359185044),(1106,4650168178185767948605416452004964240816775205),(1107,139654620700759),(1108,76473561155696537263022254),(1109,134153036538004),(1110,574473094970082794893888102536),(1111,1053947328648847525),(1112,2031748),(1113,2793781),(1114,14563328072),(1115,2924885),(1116,19275915559573569796066474858350149652),(1117,139100368904340),(1118,140203236270255),(1119,566272232668289785576306539889152041304137),(1120,3514709),(1121,810736450055700532),(1122,954851638131720256),(1123,1044941227764777096),(1124,3383655),(1125,38388006895680449608409117),(1126,1139541563179573424),(1127,1148524019664150688),(1128,106114684674208),(1129,6493974569610130817105),(1131,8560158544446727987336),(1132,140200685936800),(1133,1139538263033618601),(1134,7748727258272121534195175791452222),(1135,21270183520993844115684454984462073888),(1136,1071984266475577509),(1137,7047444454062500708488),(1138,139101174366365),(1140,314474553264218049226603929629),(1141,7822320306140880773172),(1142,9003038032051945513128),(1143,9187550532977523703905),(1144,16712007769),(1145,972870438983278725),(1146,9002983985007522218117),(1147,3449175),(1148,102763306749625409194074141),(1149,21269757543345609902387198359876403208),(1150,21269757543346214365297005674597974024),(1151,140204713033950),(1153,1135011022027219100),(1154,21270183535851542254262790756862754836),(1155,1139539361270243502),(1156,76473192193778621430956192),(1157,1896067126075777094),(1158,126035239624324992524320828),(1159,106692426510490925729022012),(1160,21270183535851542438748247541600976928),(1161,564567155771003225575670390932),(1162,140204712902846),(1163,16712007893),(1164,106115489980583),(1165,103367843486943064869191750),(1167,1139539361270186141),(1168,8634035592734449189021),(1169,21270224100671354205007912149505785888),(1170,9335079442970970595496),(1171,1126034062429536443),(1172,3121495),(1173,3514711),(1174,871548477969045276132095819807),(1176,16712007861),(1177,73752887527039391577047172),(1178,16980582569),(1179,128655813771421),(1180,16980582632),(1181,8412616123095850721344),(1183,841837009926003066741935742996),(1184,21270183535851542438757256940415844384),(1186,21270224038765284928116369316135837725),(1187,140204578291884),(1188,1071984268556165296),(1189,76473266007797407371567261),(1190,102762421323925919114084425),(1191,106393183441624262758826016),(1192,3121493),(1194,130857723297873),(1195,8412616116498780954676),(1196,134153036538020),(1197,115461234177122225445879926),(1200,1053948428361834670),(1201,1098981675319574661),(1202,7084401004151520624668),(1203,1071984270167023814),(1204,3481929),(1205,9335178529859219923118),(1206,66497856775238581375606917),(1207,62870636594536924620849285),(1209,2040037),(1210,62871559003799854209179781),(1211,2596462895357311828775237493342240),(1212,14130629332913497563162),(1213,140204713033918),(1214,70125667490469417988456581),(1215,487338849888236706186831970438570788069413),(1217,524949447293595765234907906064),(1218,316941969976567255590391824416),(1219,23112715652472401240278458109689823753218575286304),(1220,16980582629),(1221,105564391260213),(1222,954868685393788981),(1223,16712007881),(1224,1139542110049312935),(1225,139101174407316),(1226,871548476862227120910640980041),(1227,53199193175658590463164552),(1228,123314344747336099095494722),(1229,1121506819476553876),(1230,124523196739434889154707524),(1231,136904768684213),(1232,127006345150639),(1234,16712007905),(1236,107598678076773038438522948),(1237,139101174407332),(1238,316950433490317721422740758557),(1239,13825794191),(1240,136905573990601),(1241,16711950537),(1242,140200686010534),(1243,841837009925958029095454613524),(1244,16711876789),(1245,16712106213),(1246,9408893426020165877905),(1247,140200686092464),(1248,881448370657337264750505599044),(1249,12752167078),(1250,134702322122836),(1251,2150128559605231334346751075393563),(1252,16712106215),(1253,139650863194285),(1254,16711999669),(1255,16443228326),(1256,107901352330105554903859260),(1258,77077654945958849548648596),(1259,103669669090959102281662484),(1260,59155777881102248614636357660047024196),(1261,140202833617065),(1262,102762421305909871135719444),(1263,6896583826352857004366684597256212),(1264,21270183535851542106675325717560139796),(1265,1613989),(1267,2393611563733162676467502080761885),(1268,8560302678878136598664),(1269,16711999704),(1270,103669226351078687398985736),(1271,1148555359436914878),(1272,35062649212482430412857364),(1273,1148545463832068262),(1274,1053948427489247389),(1275,9335065929974206242976),(1276,5111771402567281864138860839272596),(1278,136904970149960),(1279,103065206253218178899132484),(1280,139105000005820),(1281,887308094182588581),(1282,287233222348656069942127796253),(1283,37782732284096247601995805),(1284,1148557009576493229),(1285,119860593524822),(1286,106115489988783),(1287,16040657095),(1288,1148548762568237233),(1289,124807187701924),(1290,140204511650014),(1291,124806717800596),(1292,136354073288905),(1293,73753108942018619788140721),(1294,107598235332395619655786537),(1295,77078356174458872298643624),(1296,115457138711704184554004511),(1298,21270224108098389977810386484313161760),(1299,2576175539736011340464119670374431),(1302,1130537659036631188),(1303,139100369002629),(1304,126034796825896133218549828),(1305,106115489857681),(1306,106691983639995675218427924),(1307,21270000932261458332952081026183856148),(1309,115457138711705835902189662),(1310,140204511314095),(1311,140204712829133),(1312,105565264191552),(1313,107599010100150317097787465),(1314,140199679352998),(1315,1098999269854716114),(1316,104465551450281),(1317,1148544913740734662),(1318,14966915271),(1319,16980025501),(1320,871548476862227118710610722833),(1321,15436865735),(1322,9187451443338951557268),(1323,140200685994144),(1324,972888032578633861),(1325,16711983320),(1326,8560104494653659848837),(1327,16980582625),(1328,9335065929974743072916),(1329,140204712960220),(1330,139105000005852),(1331,16711983329),(1332,17115859209289541455071325853751853129),(1333,16712106209),(1334,130870499888153826834022420),(1335,12618036868861905264713),(1336,15237474527328661594185),(1337,1013406682913554568),(1338,15237542081323005026377),(1339,16980582601),(1340,2596440612436604691930289309106208),(1341,2596388618048038957792641534918673),(1342,9003002020299101733012),(1343,15237542081323072151634),(1344,9408979022453719703742),(1345,4949484888639168088682494141178004),(1346,136354877857879),(1347,139102986404013),(1348,972877036052947077),(1349,31133566520766339901628454),(1350,314471832295657679477908611092),(1351,1148546562739552428),(1353,255046176716743414041964478484),(1354,106115624304815),(1355,1062977070509400240),(1356,19275996696640531701773557191911440404),(1357,16711753897),(1358,102762421346446116274118676),(1359,2596440612436604691931938643697696),(1360,316950433342788808128879845408),(1361,9003002018649834406021),(1362,1044931332160127112),(1363,106390158035979087915786269),(1364,2596440612436530886939045869641757),(1365,1013430876733325493),(1366,8781695141208057831625),(1367,1031427680908943508),(1368,123709689176219),(1369,140202833731774),(1370,70126147096801536703266948),(1371,139101174309021),(1372,8449581680390569533588),(1373,9335178535360133603501),(1374,1148557008569901229),(1375,9335065929974743187604),(1376,127008962560169),(1377,886400735498763035597402202185),(1378,1044928033423761544),(1379,871547570167862409938759852063),(1380,1121499673456427156),(1381,21270224108098994920349051613742800928),(1382,79171347292193),(1383,17114800359),(1384,8818611126460476784800),(1385,9408979022453182972082),(1386,1139516820744904864),(1387,1031445275242733749),(1388,9408852908469007302810),(1389,16711876777),(1390,1148545462221480112),(1391,129757943029936),(1392,1062977069301235887),(1393,9150634525732254580777),(1394,871548476862218111512295505951),(1395,1044962118485704840),(1396,123160269398222),(1397,16712106197),(1398,2040021),(1399,8458081755156015568616188358983740),(1400,8458066897759923964227587458506773),(1401,1148557009174216876),(1402,1148557009576632508),(1403,959377232891216020),(1404,871548476862227118710610714641),(1405,1139540463332106397),(1406,1098994319703179412),(1407,21270183535851542438757254739848855581),(1408,127006345150633),(1409,9335097462319832539309),(1410,140204712976574),(1411,1067469673342738564),(1412,125906229543045),(1413,136905573990569),(1414,631425590996300850455075225772),(1415,1031430430090764457),(1416,8560329705973391876262),(1417,117110136447109),(1419,1008923427472842921),(1421,17046446175),(1422,1148544911525953705),(1423,129757942775889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9452a807107dd 0xcc424d874683d7 0x164426e834485af 0xbc41a242dd8cba) (w 0xff42db82dd0832 0x1ddc1c282fd1002 0x12a427a83230396 0x1f44150809b094e)) (q (w 0xcc424187f113fa 0x26e16b8127059e 0x72e2bd89511299 0x1d4a04dc09b0ff5) (w 0x8415d42cf8066 0x5dc0bd845885af 0x454078813a82ef 0xbc613d885c85bb))) (q (q (w 0xbf614089c106ad 0xcc630586590791 0x13e21a2c9930fd5 0x11421a3c4b9091e) (w 0x26c40643618136 0x259a1e5c0e50793 0x2bca1fcc47b099e 0x26c0f9440f8136)) (q (w 0x107e1e4877283e7 0x26c37a80d9126d 0x111604d85f6886b 0x16b2223c23f1229) (w 0x147c2244451847e 0x3944ea825a88af 0x130408644598136 0x116e04d8814821b)))) (q (q (q (w 0x19220a8c09b02a1 0x26c26144798136 0x12a604d891e894f 0x2582106c09b0419) (w 0x26c10444ab8136 0x12b604d89f48413 0x22ba261c09b10d1 0x26c41844c98136)) (q (w 0x137604d89068997 0x214a14ac09b0529 0x26c00144fd8136 0x143e04d89088007) (w 0x22a22b2c09b1379 0x26c50845698136 0x164e04d896a8afb 0x2a022ccc09b1241))) (q (q (w 0x26c0d645c38136 0x171604d8a1e835b 0x1b8a13ec09b04f9 0x26c34f45cd8136) (w 0x176604d89368baf 0x286a2edc09b151d 0x26c0b645dd8136 0x178e04d888082db)) (q (w 0x2c322f5c09b1295 0x26c0c845f18136 0x26e04d80ea8323 0x1baa075c4ab03a9) (w 0x16b22fbc0d901ca 0x40407545fb83e6 0x2bc255825a81d7 0x121c4f945fd837a))))) (q (q (q (q (w 0x181e0cc82088c03 0x182e11f825f04b6 0x96a306c85f1299 0x210c1bc461388b6) (w 0x185e07284c28c2b 0x1866019849d13d1 0x116a30dc11d0955 0x189e12d8261034a)) (q (w 0x18a646180690bed 0x97a316c1f300c5 0x86c105845b0bc6 0x178c46846278c4e) (w 0x18d6442820b0996 0x22aa31bc4310875 0x23fa324c547052a 0x194e215837b09c2))) (q (q (w 0x17ee32982250bf5 0x148c0df889b0b61 0x194e06d871c8b63 0x1862167c397059d) (w 0x10c421e4619872e 0x1966254837a8caf 0x87c4b281f31491 0x8344514673837a)) (q (w 0x16b2343c24503e6 0xffc37d468983c6 0xa7456087688d3f 0x1b4642f88be8d5f) (w 0x5422fdc56b0bf5 0x2562371c19d0352 0x170a386c54b0206 0x3642ec47278a3a)))) (q (q (q (w 0xc6418d85a88e6f 0xc7c2064745838e 0x19623a3c91512f6 0xdea270c4e109ae) (w 0x6a425e814302ca 0x122c0e34659893a 0x102c21282c5059a 0xd0424e84f6884b)) (q (w 0x10164a384048ec3 0x28343bbc23902a1 0x149c435478584b2 0x1f0e29381e48f63) (w 0x1bea3e8c4070e0d 0x8f43bb47dd880e 0x1fd445d86ee8eef 0x217c21882fc8fcf))) (q (q (w 0x1abc4ab42fd9036 0xa844f683728d5f 0x12e42a1845686e7 0xf2222bca650922) (w 0x1fee37787f181b2 0x1762329c06f0ca5 0x36c2fd47ff81be 0x181c256480187c2)) (q (w 0x203606c8607910a 0x118c1e681390121 0x36c38786fb0732 0x1a660de86988273) (w 0x150423183cd026a 0x15d4124870f0df6 0x10a09cc7070272 0x20561bc846390aa)))))) (q (q (q (q (q (w 0x210e4d988318eaa 0x11a2429c9b30ea9 0x217624484699622 0x21a624f83950ab1) (w 0x1c0435089c90e15 0x1dfc43480f10e12 0x1c3c37d8541079a 0xff402f813890db)) (q (w 0x24d43b24139880e 0x1c4244dc7631103 0x4e4383870f14be 0x22c209cc3fd080e) (w 0x4741068711901e 0x6f4402868703ca 0x1a844e487f6901f 0x79412287ed0f6e))) (q (q (w 0x21a4078820d023a 0x203c2a083cd03b2 0x1a3a451c1bd0efe 0x22a606d839911e6) (w 0x154c41b885506f1 0x1da6158875f0ed2 0x216a42ac2b110ba 0x131442a4395872a)) (q (w 0x16b42d4875d03c6 0x1b0428b85190a7a 0x1d8c1ca87550696 0x215645187670b53) (w 0x1f8a42dc24502d9 0x4740f282451636 0x203c2a081d9041a 0x9d416348a3837a)))) (q (q (q (w 0x230e34f875a915f 0x228e1f988551146 0x79409d816103e5 0x4040ea868911a3) (w 0x1a260de88b10056 0x17c12488050456 0x1a6409a855491ab 0x297c09ac3cd0a82)) (q (w 0x1a66124805f11aa 0x1f7c46ac3ff0e1d 0x4042ed87a291cf 0x239c2a083cd014e) (w 0xfcc02f81bd0d32 0x1d9c2d488c291cf 0xfcc09c88a311ce 0xd2c34d413980be))) (q (q (w 0x28bc34d88029187 0xd2c473c8b10e1e 0x10f444581169203 0x160c2cf87eb0a12) (w 0x83408e81e5045e 0x7643bf85511176 0xf3407881bd0a82 0x1a6c436490780be)) (q (w 0x297c340486d8696 0xf34080886d1213 0xeec375486d80be 0x1f8248ec107078a) (w 0x247449a86f3154e 0x197435c890710da 0x1644495881b103e 0x7640fb88130c8e))))) (q (q (q (q (w 0x17c0de89010a82 0x1bea436c5510272 0x22041a589078d36 0x21b6436891d8ec6) (w 0x4740f282450f45 0xf340ec8101041a 0x247e0de880f0a82 0xce619c82890589)) (q (w 0x71c40a87b3107a 0x234408a81210fe6 0x22c4015810103aa 0x1dfc3f48415037a) (w 0x1b46368894c9243 0x102c20489210d8d 0xd2c2ba8135100a 0x19243d1492180be))) (q (q (w 0x76c08088b1026a 0x17c34c8921106a 0xdda09ac1bd0492 0x207c100857f0a02) (w 0x107432e85910cbe 0x1e54458469981a6 0x1f7c1de86991006 0x1a6602f834b0de2)) (q (w 0x20d60ee82710a55 0x8ac0f981e50242 0xf3405381010f46 0x247c09a86990a82) (w 0x92402f81bd0efe 0x1a66567875e826b 0x1bec0668a790aa6 0x1d9c44483bb0696)))) (q (q (q (w 0x1abc1ba47a38ec6 0x197442f859106ae 0xd2c1dd81b90cbe 0x1e8c44586fb1102) (w 0x1d7c14e886a8d5f 0x2b6a3d1c5bf06ea 0x247e3b188818732 0x1d8c48f86af0eb5)) (q (w 0x4d609c886d026a 0x15040ec82150df9 0x1bdc3834139837a 0x1abe1fe84070e1e) (w 0x1c3a37ec2150e21 0x185c3ef8a79018e 0x200c37e86f1078a 0x17c1a587791326))) (q (q (w 0x167a436c6af0aa2 0x204c117892b0d72 0x1dec08e856103ca 0x154445d8215041a) (w 0x289a45dc1bd03b2 0x1a0400283bd018e 0x199c4c9868d0dfe 0x7dc1e681010dee)) (q (w 0x247e0de854103b2 0x1abc43685411176 0x6bc25646af80be 0x164432e8af90d8a) (w 0x1d6c06c88130df6 0x3644cd87551152 0x181a0d7c7dd0aa2 0x17c0d740df81be))))))) (q (q (q (q (q (q (w 0x1c8434741af8e9e 0x1bea362c39901ca 0xef4390ca79018e 0x1b743ee86c50eb6) (w 0x1abc3b1874f035e 0x6be02f834b0aa2 0x26d4458811d01d5 0x6f402f88050ef2)) (q (w 0x854339877c81d7 0x202c2554673814a 0x76408086670d5f 0x6f40758541079a) (w 0x20343a740eb80be 0x1d7c2a987208fbb 0x14743604721963a 0x1d6c1de869f0e42))) (q (q (w 0x1d3c3ee86dd0d8a 0x6bc07587630ece 0x3ae1a5805f026a 0x28d209ac69b0e1d) (w 0x6be1a58aa7077a 0x1a7e2b0820113c1 0xf0c140803710e1 0x203c03c88b0806f)) (q (w 0xfcc31d42819202 0x1fcc46480ad009e 0x4840f18639150a 0x23441e285ef022a) (w 0xac51781011006 0x1fa40de834b1162 0x404458404f8efe 0x8ac02781d48787)))) (q (q (q (w 0x13e1e186f10492 0x13c31dc0731161 0x3ac48088050502 0xa062448554809f) (w 0x47409086511069 0x13e36c804e8ca3 0x2543db849f1261 0x7cc14087ed0fee)) (q (w 0x29c3bf834b03ca 0x15041e680f1037a 0x15040ec877f0ca2 0x19461e68101037a) (w 0x222c1e289f10ca9 0x1b1600286850d02 0x22ea37ec6fd0ef1 0x76409c8673080e))) (q (q (w 0x1bf40378541037a 0x26d44024139809e 0x12ac2bf811d0ac2 0x752339c1bd03ee) (w 0x230435686730786 0x264c40183c50bde 0xd2c3bc86f10c76 0x290448f86508ce7)) (q (w 0x1ddc52446518ce6 0x6f456480a70956 0x6f435746fd8a82 0x267c24486c48d5f) (w 0x1abc171808510de 0x19cc2a086510dfa 0x13e075804f0272 0x5940b0849b0279))))) (q (q (q (q (w 0x78c0f682290273 0x2b2171c7630a76 0x210c3ad83fd0776 0x1d6a328c5530696) (w 0x228c05683bb072a 0x154c40a87550ca2 0x273c08a81210ebe 0x14f4444875d05c6)) (q (w 0x19ce12487630696 0x1b162cb82491395 0x1b1437ec9350451 0x7ca362c1ed0492) (w 0x78c36287670272 0x1d8a362c04f0ec6 0x704124804f0dfa 0x1c863b487548dfb))) (q (q (w 0x1d8c0f281390df9 0x1d9237ec6c5009e 0x1bf408e84a9120e 0x1d7237ec04f0696) (w 0x125424f84c50e42 0x8a42aa840f0912 0xd2c0f281c10272 0x21a44ab41398ec6)) (q (w 0x1d6c1ae82298036 0x191c1dd872190be 0x1d942a985bf015a 0x47409084a90ebe) (w 0x1bf445187670272 0x3ac1a586730d8a 0x19ce124804f0ec6 0x16ac3a284e7058d)))) (q (q (q (w 0x1d543b3849f0286 0x4c00888150ca2 0x484347875f0012 0xb8c0f2875d022a) (w 0x145c28e853d1112 0x2342171c7630696 0x77c0f981650106 0x20c43ae40838272)) (q (w 0x1d7c2aa8495093e 0x1d9c04181150242 0xd2c33982e30dfa 0x924027876301d6) (w 0x4e636087628107 0x255a171c04f1239 0x217c3ad835d072a 0x16fc05686470776))) (q (q (w 0x222429e834b0aa6 0x19740dc875a89cf 0x1e8c2d3859110aa 0x139c3af848908ce) (w 0x146444489cf0df6 0x1d92233c7670ec6 0x8a43ad83bb107e 0x191c1d7885f06ba)) (q (w 0xd2c2a985bf015a 0x1d9c23386990453 0x1d8c07582e31146 0x8a2233c083009e) (w 0x2474451876709ce 0x3ac23381210ebe 0x119e041804f0ec6 0xfcc1ff85a90eb5)))))) (q (q (q (q (q (w 0x21ac036826e8b4f 0x169c273875f0912 0x16a63b185190df6 0x1d8c11485a70df5) (w 0x1d9c2d482810ebe 0x13c3b180eb05c6 0x1b02041c4670106 0xd2c34f82299112)) (q (w 0x156c45f888285c7 0x142424d8acf0ebe 0x2304356857f0a02 0x1e5c1e285ef10be) (w 0xb8c3b3834b1112 0x191a233c7630dba 0x27c41bc83bd0e42 0x1d8c284c7550696))) (q (q (w 0x1d8c36e888b0ebe 0x3ac027808308ce 0x1b741718767159e 0x13c3b180eb0106) (w 0x9644ad84f08107 0x15fc0fb81b10936 0x202441786ad095e 0x17bc2b086391182)) (q (w 0xb8e3a78889078a 0x4e2233c3bd0159 0x1d8c1a5855105c6 0xfcc273875e8273) (w 0x145c28e85ad163a 0x14243af42e3847e 0xb8c2aa8489093e 0x1f7436e81390ece)))) (q (q (q (w 0x13c3b180830e9e 0x28bc458404f81d6 0x1c3c32280839006 0x1b1a075c6530de2) (w 0x102c21284090512 0xcc38e88b10d12 0x3ac402863b0456 0x22c2075c6530492)) (q (w 0x1de409cc0e514b2 0x3ae3ef87b301d6 0xdfc07585411615 0x1d52075c3830702) (w 0x3ac3b1875b072a 0x13e02783810706 0x40c4d588e70ef1 0x125c52e88b081d7))) (q (q (w 0x2012171c11d0efe 0x137408e80eb148a 0x6f440187e90e1a 0xef40698a7881d7) (w 0x3ac29686c089cf 0x3ae1a585310a6a 0x1ecc38682e309b9 0x1eaa171c8030fd2)) (q (w 0xb8c2ac888d092a 0x14b4075837f0706 0x14c444d85350a62 0x7c15c404f809e) (w 0x3ae06a8422803f 0x29e215cc49d1549 0x2052171c3ff019a 0x47c3f986a105ba))))) (q (q (q (q (w 0x1374308819d0696 0x136427a411f8f66 0x13742c4819d05bb 0x1d844c881408847) (w 0x47c0ce8033093a 0x18544a6411f89ba 0x124422545098696 0x13340a845a78972)) (q (w 0x16a60728ad4899b 0xa6c18c82d50825 0x18641678341084e 0x17be14e837c8b7f) (w 0x18642df83dd0535 0x221c50984cc8537 0x4fc0a1817f09ba 0x40c019849702ff))) (q (q (w 0x1bc10681d4899b 0x208c45b88188b7f 0x21844a646158a6a 0x19ce1de8aa70ca3) (w 0x4fa0bfc10302fd 0x14d454c4689822a 0xadc26289548d1f 0x157234fc2a11586)) (q (w 0x4c583455d8936 0x1a22009c44f0896 0xd2c350881501e2 0x1b164ff83568d13) (w 0x1bf629a89d906ad 0x1de2390c4bd0e59 0x36c40786070b6a 0x181e1e286f100de)))) (q (q (q (w 0x20a3b0c63b0c91 0xd2c36846078c0e 0x1d1416746d18862 0x2a143f986d10f66) (w 0x285c0ed87e910fa 0xf0c3bf880f0456 0x9242da88050c76 0x185c3bc4769837a)) (q (w 0x1f7c30380830ed2 0x108a303c04f0db2 0x8ac3a24423866a 0x201416784fd0c76) (w 0x194c01982490b6a 0x1d84266829a8457 0x1de41158803145e 0x26e43ef87b30272))) (q (q (w 0xd54303837f0706 0x1abc0ea4139809e 0x16e43bc863b0786 0x13c09c86d90106) (w 0x22fc2bc8a308107 0x14c41a584310da2 0x12bc362413984f6 0x232413d84310d3e)) (q (w 0x253431f89690c72 0xd0423c422b8696 0xf0e30c82cf01ca 0x191c42f811f1031) (w 0xd2c38784071026 0xac139411f8a6a 0x40c248817f0b4e 0x102420586c682ff)))))))) (q (q (q (q (q (q (q (w 0x14d413d8818899b 0x2abc50980128af3 0x15e43f481030922 0x15e610b83550f66) (w 0x1fac08b801f0d11 0xde432589690542 0x217200fc34b0f6a 0x8ac3af86078242)) (q (w 0x14f436e875d078a 0x14c436080df0a32 0xdfc1ca87550936 0x1d6c3a7876315b6) (w 0x37e2a885b30b6a 0x1b043af85530271 0xe0c00d875d159e 0x37c3b383950eaa))) (q (q (w 0x1b4444141398ec6 0x156c3af875d0aa6 0x126c56789730d82 0x4e43ad83810776) (w 0x13c3b280df0ece 0x1d8a027c0830ec6 0x13e041804f126a 0x1a84323885f1149)) (q (w 0xe0c29c834b06f2 0x10f206fc43104f6 0x206c28a835d0392 0x13a09cc53910be) (w 0xd2c09a41c981be 0xa3c5738716826b 0xcc24b88b1020a 0x145627e8a84887b)))) (q (q (q (w 0x45409080430fe5 0x185e34d87068b6b 0x334280c5011281 0x24a4409463b85c6) (w 0x194e1dd83fd020e 0x2b1a31dc3ff0c75 0xffc415468987fe 0x7fc29c86528d3f)) (q (w 0x1b161a58a688ca7 0x1b66456829d0c05 0x65c07f85951025 0x1ac07485c11332) (w 0x177a074c3b900ca 0x65e1a5827b1096 0x2b9a1dcc1050275 0x4d440144818902))) (q (q (w 0x10e62bb8438826b 0x10c413d80df0a12 0xde4323881b0a72 0x101422e45958696) (w 0x45408e81e30352 0x1244082813f0286 0x192c33d85950fd2 0x2a143f982a106f2)) (q (w 0xac027834b09fa 0x1e3c0e344059162 0x10f427e849d059e 0x200c202883d0f66) (w 0xac09a88050fbe 0x186209ac7791162 0x10161a082cf08f2 0x14e41a5863b0e1d))))) (q (q (q (q (w 0xeec2dc804f03fe 0x4d63bc81351006 0x1bc403483c51519 0x1c3c20385390bb2) (w 0x117607288d9100a 0x26b42e0c80d0de1 0x21d231dc5b30ac2 0x1bc436985d1065a)) (q (w 0x1da606080d901c2 0x201438783ff11b2 0x11743ef83bb0c76 0x20f41e1445d8696) (w 0x17021e1c7b30fbe 0x1bc231dc70f1196 0x13f406c8a8513ce 0x1c3c1ff853911b2))) (q (q (w 0xf0c1dd863b100a 0x117622e87b30066 0x13a31dc18b04bd 0x4d609a880308ba) (w 0x15ec20c84c50e81 0x16cc2b083fd0b36 0xfc416d81c688bb 0xdf41f9842705f6)) (q (w 0x18e427e8591150a 0xf14322835f100a 0xa7413a86f100d2 0xb3c30c834101b6) (w 0x14e41a58355080a 0x1c3c40180330fbe 0xe041bf804f0ef2 0xf0c09a83830f66)))) (q (q (q (w 0x4d609a83810706 0x165217dca750c71 0x1d063ba835f8aa6 0x181a3bfc8810269) (w 0x1f6a140c2810a32 0x13c2b086530392 0x1fdc1dd822a8393 0x13c29c81c90fc6)) (q (w 0x15442a987f68393 0x197c34441c98392 0x1c2c2dc83bb15de 0x10e409c46538fb6) (w 0x8ac21888bf1036 0xa040e486530aa6 0x14e41a582b104f6 0x1b0424d804f03fe))) (q (q (w 0xb8c38041c9826a 0x10e63d685530457 0xeec2dc834b0502 0x156c0e4883d1536) (w 0x1a7a0e4c1350936 0x1e2c329c7090542 0x2a6c3d582810fca 0x7243ec85b90776)) (q (w 0x72609a801b0696 0x2a6c3b582810e81 0x1dfc02781c90ee6 0x13220e4c1350036) (w 0x126c00f46898486 0x6c54d82810fea 0x1f6a00fc1c9026a 0x20f456d41c99102)))))) (q (q (q (q (q (w 0x165414081c88e83 0x20f22cac7410562 0x1224140855b0562 0x7262ca85530392) (w 0x13a2cacadb0269 0x23620e4c1350392 0x156c3fb87418112 0xa0424d81b108ba)) (q (w 0x364104826088bb 0x2304356845c8eff 0x18e4417885f0cbe 0x14e41dd82b1129a) (w 0x4d400f804f0696 0xd7c027445d8392 0x1cdc372435f88ba 0x1d043db445d9196))) (q (q (w 0x156c54d870108ba 0xd7c02781c90936 0x5020e4c135003e 0xafe090886b057e) (w 0xd7e00d88810fb1 0x217c47c880d0dd9 0x1f941ff85df0c8e 0x2a6c3d582810e12)) (q (w 0x13c1af834b0036 0x7260e48135003e 0xa8434b880d0de5 0x2a6c3da82810fea) (w 0x7c02788810fc2 0x1b021afc1c9026a 0x203437983bd0da2 0x1ed414087f50aa6)))) (q (q (q (w 0x11764ed87e11536 0x1faa305c0d90c15 0xd7c403801b08ba 0x7e09a801f0392) (w 0x3e615482a701f1 0x7e00f837f0b29 0x1684183817d0461 0x24ac09886b9017e)) (q (w 0xb8c40982e70c9e 0xfdc1fe834b0b8e 0x7ec2a88233019a 0x4d638780bf8002) (w 0x9d4426417d8f32 0x286445741c9853a 0x7ee1d783d506ae 0x2014118c4070e1d))) (q (q (w 0x36c1f083f30bf6 0x7c02780690de2 0x13f440242a98fbe 0x1c3c45884070056) (w 0x18e42c883790fe6 0xd2c3d9827b06ba 0x20140f1806285cf 0x236c00a8407027e)) (q (w 0xd0430c88b10e1e 0xfcc1738033093a 0x22e428881d085cf 0x14e417343078a72) (w 0xaa43ef801f009e 0xf3c1ee86c68553 0xf3c18a86c685cf 0x20f44fb8429085a))))) (q (q (q (q (w 0xc1a18ac7df0f66 0xaa21afc35d1166 0x73417542a991aa 0x32405e83a10662) (w 0x174c011870f0466 0xaf4151829f0b76 0x206c4b4894d056e 0x191c325813110be)) (q (w 0x229c40288130c9e 0x15d429c81270696 0x1ac03282a90f32 0x20f413d842b0646) (w 0x36c00f83e10852 0x1f7c02780690de2 0x1a4378801f1002 0x17aa011c7df009e))) (q (q (w 0x1a8421f87f3095e 0x1a43788539039a 0x9ec40986471036 0x59c271846a817b) (w 0x121c2f588b1149a 0x1c7405e87b2839b 0x7c1f0805f114e 0x13c03486f101b6)) (q (w 0xfc45840bd8fbe 0x102436380db07c2 0x1bc401180bd0816 0x7c027805f00d2) (w 0x1eca011c7df0552 0xd7413a827b0c32 0x229c409864710be 0x2f602785390696)))) (q (q (q (w 0xc5404c8a151509 0x31411788ff0ad6 0x245438788010de2 0x1f7c01180bd003e) (w 0x133c54242a38552 0x11c2f388f71026 0xa8c07186d3006e 0x7cc0fe80c502a6)) (q (w 0x23fc48a86f1045e 0x13c29c834b1002 0x2f400f870f0f32 0xde3ef82a90046) (w 0x1f7c3d9883d13ed 0x5cc30888d08547 0x1a3c07884af06f6 0x204c2da85031172))) (q (q (w 0xd7431c85911192 0x2b9a0b9c34b04f6 0x3c454282eb8916 0x173c2c883071026) (w 0xd2c1ae86430c72 0x9d421243078a72 0x36c37881fd060e 0x1ecc41e82a30066)) (q (w 0x102436383dd02e6 0x13c29c80370816 0x1f7c01180bd003e 0x2adc37840238552) (w 0xf0a05ec069006f 0x217c05e835d04f6 0x189c45388130c8e 0xd2c011877901ca))))))) (q (q (q (q (q (q (w 0xaa400f804f0a72 0x1e1c36340238fbe 0x54205ec3cf07ba 0xc1e1bd82a3897a) (w 0x201402785b702f9 0x131407c883682fb 0x196427e840f0fe6 0xe7c3a340f98f32)) (q (w 0x7ec32c80f903e6 0x192c42f867b05fa 0x14e41a588130c8e 0x1bc40358065003e) (w 0x1fcc24e804f00d2 0x1d14542806589fa 0x144015839d09fa 0x15ac20a83551162))) (q (q (w 0x1a4378817d003e 0x6415b4051809e 0x253419680e9057a 0x19200cc34b04f6) (w 0x643d984fd0e8a 0x191c325885f12d2 0x15ac20a87991026 0x35c369817d003e)) (q (w 0x21c02780690de2 0x5f4043851500a2 0x1384163401980a2 0x13f432c8745081e) (w 0x9d4019856b093a 0x217c0b9835d0f66 0x204c0568647075e 0x13f2028c5390696)))) (q (q (q (w 0x2a14032c8b10056 0x7c0be804f00a2 0xa7430040518032 0x164454283750242) (w 0x17441de8639015a 0xd2c00c80510de2 0x660be804f0a72 0x191c42f85d1006d)) (q (w 0xde1a588a71026 0x122c58e829d0f61 0x16443d98a8506ea 0xef431c8769015a) (w 0x189c37880690ba2 0x643bc80370c16 0x7c02785390696 0x21e200cc0230552))) (q (q (w 0x77c0f184c111a2 0x101c402891503e6 0x22c4387802b020a 0x8e3f483f30a86) (w 0xd6c13a83af08ad 0xde323885f06ba 0x8e00f80190045 0x150c532851f0b4d)) (q (w 0x1a437883e100a3 0xebc028406b8fbe 0x1204542806b015a 0x14e4458802b020a) (w 0x643f4804f0046 0x124c448406b803e 0x1c3c066800103ee 0x13c1a585510b6e))))) (q (q (q (q (w 0x1ac00c87e9003e 0xac1dc40e98046 0x103c08e88b10306 0x1d1a07cc2250952) (w 0x163c26083d503e6 0x15ac2a180f910f2 0x225c542881281f3 0x1bc42e886390b22)) (q (w 0xd2c074880501f2 0x643f4801f009e 0x8e011806b082a 0x84425486e315c1) (w 0x1e843718ade81d3 0x1b1c24884b901d2 0x512074c3e907aa 0x106c19184910362))) (q (q (w 0x1c3c42f83ff0cbe 0x1bc406085d1077a 0x3e61a5880d0c6a 0x1fa403580230ef2) (w 0x6600f804f0032 0x8e0d884bd0f09 0x7a035c8bd0995 0x1f6a00fc019126a)) (q (w 0xe64216414594be 0x217c40d86fc82e7 0xde406f86470abe 0x10c413d85530696) (w 0x4e42af86fc81bf 0x163a09cc85f1036 0x9ec09c417d8952 0xe6c43d41398862)))) (q (q (q (w 0x7ee25786a683bf 0x25629c80f50129 0x1fea108c6510831 0x1a429d85550906) (w 0xe6c24187ac8553 0xaf629d855510de 0x18e2163c32d0155 0xd2c13d835d14fe)) (q (w 0xaf41fe85510a72 0x120c24687e4857b 0x14ec2aa82bd062b 0xaf42418144857b) (w 0x51629d85550552 0x21bc1cd87f10dc9 0x177c09c86468553 0x1a429d834b0552))) (q (q (w 0x1bb406c841e857b 0xaf4198c555091a 0x5142a8853b07fa 0x8641b942bd80d2) (w 0x1304010840715f6 0x1ddc36684c90e0e 0x1f6412d8a330472 0x1bac06f821d11ca)) (q (w 0x21bc52f883d0e7e 0xd2c03482bd0c52 0x24d42a881c30a76 0x119c1544219828a) (w 0x8e61fe85510a72 0xa840cb86970661 0x14e429d83fd0472 0x21ba0cbc219028a)))))) (q (q (q (q (q (w 0x12343ec4239907a 0x297c39f8555012a 0x51410c81970472 0x51649a853b0696) (w 0x191c09c848d0ee5 0x154429d834b0bbe 0x120c3ba413987fa 0x155c1cd876b0272)) (q (w 0x51452f87710aaa 0x2af422d41398a76 0x65e272857c828b 0xe6c3db86e511ca) (w 0x86629d886f0aaa 0x37c154c9890fd9 0x1a410c84830fee 0x1a9a15ec53b0aaa))) (q (q (w 0x12bc1d783318e46 0xd7613d8879107e 0x132c22d84db0b55 0x15ac10d821d0dde) (w 0xe7e567874286e7 0x14ec1cf835d0629 0xdce29d855506e6 0x239206fc53b01bd)) (q (w 0xe86376839f89d6 0x24521dcc0d90c25 0xee41f6845b074a 0x2bd441f83a1157a) (w 0x297c29d855510f2 0x8744c486ec8743 0xaf41b980df0742 0x1a410c834b06aa)))) (q (q (q (w 0xe9437c40df926a 0x21e457a883f07da 0x170a15ec56b0a76 0xe8610d837388b6) (w 0x297c1cd87b7057a 0x14ec1aa886f0aaa 0xaa2052c219014a 0x1d3424187f7012a)) (q (w 0x14ec2aa80a50696 0x9ec07a835e812b 0xe7c15e40a58a72 0x297c29d855510f2) (w 0x86c29d83728433 0x37c04a83550432 0xcc204ac139126a 0x37e3b587731276))) (q (q (w 0x15ac2d5831f1229 0xebc4c480de8553 0x14ec43c858f095e 0x24d43998a770ad6) (w 0x7cc39540df8696 0x37c112c2250952 0x21e206fc0690dbe 0x18fc0fb864d03f6)) (q (w 0x1dcc49d89df014a 0x37c53b89890ed6 0x4e404a87330efa 0x25649a853b0696) (w 0x29643789931105 0x220c04789890a1d 0x25449a886f014a 0x37e13d8614814b))))) (q (q (q (q (w 0x4e624183150ebe 0x206c4b4867b06b1 0x14d421886470c96 0x1d6c3ae89571236) (w 0xa84158834b0e62 0x7ec06f834483f7 0x15542ba834b0272 0x224a09cca5f0a76)) (q (w 0x14ec0ea8ac90882 0x4e64c48138857b 0x1d9c06f82bd0fd9 0x14ec2aa834b0272) (w 0x4e6241875e81bf 0x1d9c4c482bd83f6 0x155452f80df042e 0x255c36d40df8a76))) (q (q (w 0x1d9a18ac2b10eba 0x15544c4850f057a 0x21bc52f808f0a76 0x25449a80a501be) (w 0xe841aa8218814b 0x1d3a052c53b014a 0x25405280df86a6 0x79448c82b2812b)) (q (w 0x86611f85c2814b 0x24e215ec4bd08b5 0x1d6a04ac09508de 0xaf443c433190a6) (w 0x134427b4345960a 0x1b1c50c81ad06a7 0x280c55d856d0ade 0x12e4224844b050e)))) (q (q (q (w 0xd6623f84330a86 0x5521afc3a50d8d 0x5450182970436 0x12e423d84490896) (w 0x119a1b9c4330a86 0x14d43f886f100d2 0x20121cfc55111aa 0x2543f9839f10b2)) (q (w 0x143c04089928743 0x25400c83a10ec6 0xef437843a1886e 0x1f7a1dcc76901b2) (w 0x1d241d083cf802e 0xd621d0c0950032 0x1fa43d980190386 0xf5604a87f30742))) (q (q (w 0x2a606c806f0151 0x60411087a102a1 0x88610b825b04c2 0x150c224828702ad) (w 0x85c05481578972 0x1ecc23f83d50ec6 0xe843f4843306aa 0xa1e20a80950fe6)) (q (w 0xd5415881c306e5 0x6f458488b086e7 0xa1c1b983d58ec6 0x1fcc1d087e90032) (w 0x643a483cf012a 0x4342274287812a 0x2541cf410d8892 0x1fa407c8358873f))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc0e187f3073e 0x150c08640f9812a 0x1f7c1e1830e821b 0x3e604a80f906b3) (w 0x133c58282bd09e1 0xe7e40282bd8b9a 0x1fcc143846f01f2 0x11dc3f440f9812a)) (q (w 0xee431a874906e6 0x1f7a1b9c34b07fa 0xe7c04a83730796 0x1fcc143846f01f2) (w 0x88428740f9812a 0x23c04686d88443 0x14d41b9c99300be 0x1bc41de83550fd2))) (q (q (w 0x10cc0ab439f8152 0x55c1cf822082af 0xd5410b80a9082a 0x6c446b878482af) (w 0xd6410b81570066 0x20120abc46f0f66 0x113a0abc157088a 0xa1a110c28f0216)) (q (w 0x3e43b187f302ae 0x55414b4157812a 0x12e422584490216 0x11bc23b87e90866) (w 0xcb420d41558562 0x217c070865f0da6 0xef40638579110a 0x16a43ef870f1636)))) (q (q (q (w 0x2a437881550e92 0xac410b834b06aa 0x22743b18157057a 0x11bc04a87f301f2) (w 0x278c22440a9850e 0x150c500851f0896 0x1fe405440f98972 0xef454640a9812a)) (q (w 0xff43f886f100d2 0x1f7a0aac53506b2 0x249407283af06e6 0xd540aa87630a1e) (w 0x1fa429a87f90032 0x2920abc7b301f2 0xa1e402823f0e4e 0x1fe400c845502ae))) (q (q (w 0x11540aa828682af 0x123c3f487f90032 0xb120aac7b302ae 0x180c2b6829d1432) (w 0x23c04683630b26 0x20144c98a0d00be 0x39422283af0fbe 0x23b42878925035a)) (q (w 0x14d40aa889d0ec6 0x1ecc0ab848f0fd2 0x1fa2046c7f90032 0x556237847301f2) (w 0x197c20d8023163d 0xffc1a585d110be 0xef413080c10e1e 0x55e0d888e50de2))))) (q (q (q (q (w 0x55c3b188d70eed 0xcc1e181b104b2 0x11bc0aa87490f66 0x23604a80a9011a) (w 0x1b4c387832b0069 0xf2406080e10836 0x217c15385e10cbe 0xef42e886970c86)) (q (w 0x9941a5835907fa 0xd60b887f900d2 0xfcc07284670fbd 0xd440284470bae) (w 0x132c0fb80a90aa6 0x14e410e86f100d2 0x25404682170ec6 0x1f7c1fe83b8806b))) (q (q (w 0x2361b0834b01ca 0xbcc1ae881b117d 0x11d42a9834b0862 0x1c3c1ff83b882ab) (w 0x55e1a580e50fbe 0x55412d81450fd1 0x2360ab808d100a 0x55c04688850e91)) (q (w 0x23604a80350152 0x9ec49283af0db5 0x51623a8127086e 0x9640eb81090eed) (w 0x1e8450081ad0a46 0x1fa2084c1450fd2 0x1d24027847102fe 0x23444e87630212)))) (q (q (q (w 0x23604a80350152 0x1a5c084c30f0fbd 0x20120a2c1270542 0x1d8c0ab81450bae) (w 0x1fa40c688cc828b 0x178c237847104be 0x55c0a287490032 0x85c26586f10ec6)) (q (w 0x2a4046820b043a 0xd604a87f9006a 0x3e2046c77703c9 0xd041a340a9891e) (w 0x5161d581f481f3 0x79204dc23f0135 0x55637181ef03da 0xd601a80950ef1))) (q (q (w 0x1d8a04ac33306a5 0x1a44183415783ce 0x5c62c7851f0ade 0x63624184850f65) (w 0x75e25e816109e1 0xd2143c4d11559 0x29dc3aa428f83ce 0x11cc31b4297851e)) (q (w 0xaf626c84ee854f 0x7cc26a835f0b59 0x163c25e84bb081e 0x103a183c56b10f2) (w 0xa5c0ab432b89be 0x2f45314157806a 0x55e0ab8096817b 0x209c14bc4bd0655)))))) (q (q (q (q (q (w 0x7ec18a8767075e 0x11bc241828f0ebe 0x14ec0ab85750aaa 0xc3c3ad4157882a) (w 0x14ec4dd8157051e 0x79c3a44157812e 0x55e01a81570ec6 0x7ee2c5851f0549)) (q (w 0x89a099c5530265 0x1b44b6428f83da 0xc5629d8af4854b 0x2872195c1bd1611) (w 0x152c110434788e6 0xa1e24282868443 0x2b0a127c24f0bb9 0x11dc17943538aa6))) (q (q (w 0x46e2dc811a85e7 0x142207fc38501fd 0xe5c20243598706 0xd7e06685c686bb) (w 0x52a1b9c53115dd 0xe040d7414b8aa6 0xe7e1c086c4835f 0x2b2a15fc48b057d)) (q (w 0x11c44bf43a18b66 0x11e06180468773 0xd4a061c3970535 0x150c0bf429b88e2) (w 0xc9e13d832682ff 0x27720c8c0e10321 0x29dc3db435384f6 0x7cc260872c8787)))) (q (q (q (w 0x175415985c5052a 0x4ac31143cb837a 0xd4c549862b0c72 0x1fb43c0812b8a6a) (w 0x11d415082b10696 0x1fdc3a683c31312 0xf0e3a881570796 0x1b940d7c535035d)) (q (w 0xd45278a770f56 0xf0c0ab82391312 0x1f940d786ee8473 0x4540a541af8fb6) (w 0x1bb42db89448297 0x4aa1e7c34b0fb2 0x6bc15083cf04f6 0xd2c498846f149e))) (q (q (w 0xc3c3a88989006a 0x55c1e18239012e 0xdec2b782a28257 0x136427b41af8b1e) (w 0x24d409542398666 0x7e238801e8257 0xe041c181df0f51 0x1572151c12b061e)) (q (w 0x4ae151812b06fe 0x2fa074c0e914c5 0x20142db87f90f32 0x1c3c01a87630fbe) (w 0x72430c40bf8256 0xd4a0e4c34b059e 0xa8e453834b05f6 0x2fc15181c90f65))))) (q (q (q (q (w 0x229c0ab87630a72 0x4ac3878805080e 0x1745078ac085f7 0x1fcc01b813280bb) (w 0xd2c0e487b300ba 0x55c20388a70a72 0x1c3c40282fb0fd2 0xde05f812b0ec6)) (q (w 0x189432c84d50b45 0x5440a28746817f 0x175405f81f30bb6 0x15ac11283070a3a) (w 0x2fc23386f0817f 0x14e401984fd150a 0x1c3c3ef83ff0ec6 0x51601b81570256))) (q (q (w 0x48450a8a4d13e5 0x5143d984710fe6 0x15ac3fc801908de 0xbee0ab812b006e) (w 0xebc3d989d70bbd 0x225c53181450fe6 0xdc29c81570696 0x1f7c1ff82fb0fd2)) (q (w 0x51609587630e1e 0xcc16784fd038d 0x1a240ad42fb8f0e 0x48458288b102ce) (w 0xbec3d984710fe6 0x2f623780bd0fd2 0x55c00c8037028a 0x1bc201bc12b0ff2)))) (q (q (q (w 0x5161a58a4f09ce 0x16dc1fe88a7006e 0x1f7c01a812b100a 0xd4e187815b8256) (w 0x1c3c20381c9061d 0x4ac45388050a6a 0x147c58141c982b6 0x13743d08a0102a2)) (q (w 0x12e424784ef0306 0xd040e487e901f2 0x3e60ad80370256 0x4ac40282310545) (w 0x3e609580f90f66 0x1c34028842305cd 0x3e43f483530206 0x3e60ad812b006e))) (q (q (w 0x1d820adc2230e21 0xde07c80370256 0x3e604883630589 0x4ac01b83810211) (w 0x4241ae87de8213 0xdc1c183810f66 0x161c29541838256 0x2ac4156842703ea)) (q (w 0x54416d83190ade 0x7740e381e103c6 0x54175813f0572 0xd0430c80c311b6) (w 0x60c019849d0ea6 0xe043ef837f06aa 0xdc1c187b30212 0x10f2061c4370256))))))) (q (q (q (q (q (q (w 0xe0c3d9810906fe 0x4ac06187e9006e 0x1ecc17d81088187 0xe043ef83830186) (w 0x1fb201bc12b006e 0x30e3db87f70d42 0x1b943f386a10dd9 0xddc2c8865d154e)) (q (w 0x1d444c480c30aa2 0xf34078834b0aea 0x17c5278b1b006a 0x8cc04c87d88187) (w 0x1544062832b080e 0x1f8c375868d0e0e 0x55c52780c30f52 0x2660ef8037006a))) (q (q (w 0x30e1c083830f51 0x55a04cc1df0132 0xff40a241098702 0x4241c080350b6e) (w 0x2643ef8805114e 0x151c10788ec8133 0x55c4b985c48213 0x55c3b080990702)) (q (w 0x1f7a095c0990702 0x2640ab812b0b8a 0x26609587df12e6 0x2641bf89b10185) (w 0xc3c09587df0a76 0x1b9403487548133 0x51649a80988257 0x1bc404c8033017d)))) (q (q (q (w 0x2fe0a2803700d2 0x4d640285b70269 0x1fe401a8799017e 0x5143b187b30fbe) (w 0x1b8c08e8140817f 0x151c455820f09ba 0xdc02f81578066 0x1fe404c801908de)) (q (w 0x2fe05f81450f66 0x1f7c3cc87f90269 0x11c403287f2826b 0xd409a80e90fd2) (w 0x6401b80690de2 0x51405f87f90132 0x56c33986f080cb 0xd41a5817f0fd2))) (q (q (w 0x1d8c05f87df0132 0x201201ac14500ca 0x1943b180350c92 0xd60a2803700be) (w 0x7340b384ed0855 0x36c2f581211162 0x54458406587c2 0x11c43f4845700a2)) (q (w 0xf8423780650fe6 0x6406d871d0f66 0xd403486f10ff2 0x51401b805f0132) (w 0x1eca028c1450ec6 0x229c08f406582ae 0xd4032827b100a 0x1fe400c805f08de))))) (q (q (q (q (w 0xdc04c817f0fd2 0x6405e814500a2 0x51401a87f90132 0x20c2378064806b) (w 0x36c37880690ec6 0xe0c3ef87b30e3a 0x2640a280350702 0x13e201ac03700be)) (q (w 0x75c1834037929e 0x2c1426781f31272 0x19611f82a880a3 0xd9a041c0dd0959) (w 0x12140b840118022 0x15ac38d88288133 0x5a408940bd8a8a 0x1b1a05fc13d02ce))) (q (q (w 0x542074c3d107c6 0xa14363411f8302 0x13e209ac5210ada 0x21aa0a2c1b10046) (w 0x11b20abc27304de 0xa74262822f0f86 0xddc1ba8873102e 0x6b20adc591105e)) (q (w 0x1ac1a241678416 0x60e1d2879282ff 0x5f62a283e702f9 0x1a2a0e4c29304d9) (w 0xdd4439834f0616 0x5ec40b41cd8aa2 0x15440e6887306ee 0x75e2a888dc839b)))) (q (q (q (w 0x7362c8882f0399 0x78629d838b0bf1 0x83e16882d50819 0x88e201834d06ed) (w 0x19fc19e800302ad 0xf641ae842f0d62 0x1c7a0abc487071a 0x4840ab817102aa)) (q (w 0x5561ec8545090e 0xc138826d04cd 0x10bc358867f067a 0x55e1c683d901da) (w 0xf220aac155061d 0x5c624381b10e3e 0x99a0aac1550fbd 0xe4c2fc42318532))) (q (q (w 0x1f140aac54502aa 0x5543dd8a5f006a 0x344584155806a 0xf440748a190556) (w 0x63a006c5450132 0x25426981230092 0x3412882550996 0x6341e4877901c2)) (q (w 0x16dc2fc87b30ef2 0x361c2837f0a8a 0x20142a2818d00a1 0x15142fc800d070a) (w 0x44c0a1400d86fe 0x3a453181c5017a 0x146019849d15ba 0x6cc0ce817d01cd)))))) (q (q (q (q (q (w 0x22c2028c56b00a2 0x14457b809580ea 0x16dc40282b500a3 0x1ecc0e184150492) (w 0x8644024099870a 0x99e3bc854502fb 0x286211cc23901d1 0x8c0a2858d0ada)) (q (w 0xcc0a0811d0996 0x15143a4849d0362 0x86c0fd41458ef2 0x151411c84b90152) (w 0x2a410581ad0996 0x71445841fb891e 0x162412a82dc8473 0x2840fa42558996))) (q (q (w 0x94c2b781c10143 0x11a142c3c9035a 0x206c1a382a705da 0x169435d86b50262) (w 0x163427a855f098a 0x8bc3bb8153097a 0x286412a828504b2 0x1c3c11c83d101d2)) (q (w 0x36407086f10da6 0x1fa429b80f50792 0x99c0a2812703f6 0x105c2a280990ef2) (w 0x1ecc3fc81c304ca 0x3454287f3070a 0xdfc2a28556801b 0x51c087400d801a)))) (q (q (q (w 0x148c29485931066 0x2a40ea81d90212 0x2662a28b17042e 0x2014054c7610ec5) (w 0x223c04c87790b6e 0x105401a87630f66 0x36576800d070a 0x1ac04cc06505fd)) (q (w 0xf441a8836480d7 0x151410c42678a8a 0xa8e18984f48527 0x7cc47f81a9097a) (w 0x19fc363874709aa 0x23fa028ca3f00a2 0x58407484d50546 0x15ac0f9816d097a))) (q (q (w 0xad2151c545060e 0x1de40e1841500a2 0x91415140518526 0x162434e841a8527) (w 0xa8442342ad875e 0x13643d982ad0573 0x1fcc1fe80e9028a 0x4ec00a8366828b)) (q (w 0x21c04088b1028a 0x9240938635023a 0x31c10581ad0996 0x516387821d0de2) (w 0x11bc0c7814b0f65 0x13c418b83330cba 0x162426c8255055a 0x82c0d684cb01d2))))) (q (q (q (q (w 0xcb440e82ba8297 0x1ecc15084750042 0x1b4c0a5823904ab 0x5143a483c901c2) (w 0x86c3788777018e 0x1c3c3f983fd043a 0x1adc33c829a828b 0x12442d287b30fd2)) (q (w 0x13d446d84c5093a 0x106c15c87b28297 0x1ddc0a583230666 0xebc074855f045e) (w 0xdec2c680c104b2 0x15140d880230c6a 0x1484523402387fa 0x52e2a283e70b1e))) (q (q (w 0x68414283d10ad1 0xa0c1a3421d8a8a 0x4c440d8047008a 0x13142d286bb0d6a) (w 0x7ec50c87e909ea 0x1d243fc87990386 0x157c3a483fd04aa 0x12f41bd858d07a2)) (q (w 0x964117877702a6 0xf2407086d3043a 0x514011814b0de2 0x201445385450e1e) (w 0x14400680238fe6 0x12418e846c828b 0x7940c780e10a4e 0x86c3bb81230792)))) (q (q (q (w 0x132c269820b035a 0xb1c13f80448093 0x19a433081310c42 0x11bc23d841b0fd2) (w 0x13d427887b30646 0x3a428f84d1050e 0x12f41bd858d075e 0x964117877702a6)) (q (w 0x1fe41fe80c70a8a 0xf4405041538f32 0x94c2b4856f0382 0x1b4c0a981a1035a) (w 0x5c43a483c901c2 0x1514387814b0de2 0x514024c049100a 0x792006c051001a))) (q (q (w 0x16dc3bc40a18a52 0x1440068145900a 0x1b3c19687ac801b 0x54e04483c880a3) (w 0x7bc569400d801a 0x298c05e81dd02a2 0xa8c3a383d106a2 0x70c2a28225029a)) (q (w 0x5c41498b0482e3 0x5c620a8545060e 0x15ac2a2816d1229 0x340b88144831f) (w 0x5120b8c0a9001b 0x343b181710dc2 0x26c390845a801b 0x12f40b084f482e3)))))))) (q (q (q (q (q (q (w 0x2a2a0d0c8ff0626 0x320fdc1e5022a 0x72422b400d8e6a 0x87607281568393) (w 0x82c26581ad05b9 0x13540d0840e8417 0x3600687de8343 0x132c0d74253861e)) (q (w 0x95619982ca835f 0x109a141c21d0019 0x27c56c4285867a 0x714137409f86a2) (w 0x1ca414c4287859e 0x2aac03b8a610a52 0xb3a149c3d9071a 0x8c214cc3890632))) (q (q (w 0x8c61ec85451546 0x2c405f84e90855 0x27a058c1f1044e 0x16bc0c280b100fa) (w 0x63c0f8819d09ae 0x1b1c1a8840915b2 0x28fc134883f017a 0x1b1a04fc3d90a8a)) (q (w 0xe3433f8413050a 0x94c006809f07b2 0x341ec82870506 0x179433e409f84a6) (w 0x1fcc15081e50b6a 0x2c205fc4650163 0x12f414780bf090e 0xd24292858b0b1e)))) (q (q (q (w 0x36c11885210a52 0xf642a2838d02ae 0xc7c18c87b30fd2 0x1e1c45382d107e6) (w 0x2c41c684268163 0xa0c04f833507b2 0x94c1498253001a 0xa64006809f05a2)) (q (w 0x341ec8253013e 0x94c00683d90392 0x99c047836c801b 0x3204fc3510a8a) (w 0xc540c1400d8e6a 0x26c48a82a9107e 0x2c63e2889502e2 0x9fc1a684c70d05))) (q (q (w 0xd1c2ef829b04f2 0x187440d85911192 0x843ab82bb0c3e 0x23c3648993065a) (w 0xa842ab83c901c2 0x15441fe87510f7e 0x1f043c180b10f92 0x11dc3e28895070a)) (q (w 0x1e943de87bb0e76 0x1d5a058c035001a 0x1f243e283cb131a 0x1eec058876d0b6e) (w 0x1f143a8800d006a 0x1f143608035001a 0xc3c0068035112a 0xd400687c48163))))) (q (q (q (q (w 0x2fc49a80b0817f 0xd400687c51312 0x2c453b87c48163 0xf22006c00d006a) (w 0x33457240b181c2 0xe4401882cc817f 0xa2c1c883648063 0x6161c88ab88307)) (q (w 0xd9a0c7c8170265 0x20bc0c741c984da 0xa6c3f7418f8b22 0x5e425b41f1894a) (w 0x7c414d80430bea 0xbe417a84488087 0x164441781d682f3 0x101c285813283af))) (q (q (w 0x7c641785911442 0xa113c0751569 0x270a118c3330676 0xe143d942538242) (w 0x54c01142698fbe 0x1de413485450432 0x8e48b87df0ec6 0x8c15a89170ec5)) (q (w 0x8c57584a08047 0x1d22011c30f0a8a 0x4b4126421995da 0x29c4117860f1516) (w 0x6f44b181f703f6 0x1d8440283fd029e 0x1bc4370877901a6 0x343ef87e904d2)))) (q (q (q (w 0x8c10c807d0a8a 0x2bb43f9402395da 0x2bb43d940238046 0x122011c30f0046) (w 0xad43bc806b02a6 0x152024c0230ec6 0x79436981810316 0xd7c0918323065a)) (q (w 0x2c0ec870f09ba 0x9ac03b814f025e 0x1de43b08805037a 0x8c02486e10a8a) (w 0x12613487df0f66 0x1ae19688e30da5 0x12601187510091 0x8e02481e10045))) (q (q (w 0x4ea024c30f0091 0x4042df819b132e 0x1f601780d70072 0x1a4423284bf02a1) (w 0x16ac28f85710ae6 0x4b611f84cf0b9a 0xd920cdc2970e59 0x10820f0c367044e)) (q (w 0x2204187421981aa 0x2a1a13cc7d3044f 0x1ddc12e421b8436 0x9fe01a875884bb) (w 0xd444a42838eae 0x9ec4d442858fa6 0xa3e18d84f4850f 0xa4e50580350f25)))))) (q (q (q (q (q (w 0xa5e00685b31005 0xd9c1b583a707dd 0x2244c142998a9a 0x6040c5832306e2) (w 0xd7c397886f15f2 0x7c40fd865d048e 0x1eec3e48b1b070a 0x3452f83cb0212)) (q (w 0x15040de82490f7e 0x238c10641098f7a 0x76c5648371025e 0x1b24373887f01ae) (w 0x29c432e8af90236 0x70c1c283ff03f6 0x16e43de8541037a 0x60437b87ba8303))) (q (q (w 0x4263df81090f8e 0x7dc100887f03b1 0x21405341818386 0x91e0de81e503e6) (w 0x1cbc05381f30cd9 0x48e0de812308be 0x4240fd823f0ed9 0x1efc24d848d0f7a)) (q (w 0xffc12385550246 0x1eec2a081bd0e06 0x20ec1bf87b90dee 0x242c35b41239372) (w 0x91e15083fd00c2 0x1f1c4c489350211 0x1eec261876d048e 0x20ec1bf87b90dee)))) (q (q (q (w 0x26e409180890f92 0x4264e687030f7e 0x2091cacf0f91 0x141c536424783fa) (w 0x251c0f786088537 0x97c12d816102a2 0x20f7c23f117a 0x17643b682a383fe)) (q (w 0x22438188cb0dce 0x1ebc3dd89eb06fe 0x1d5c09187510f8e 0xbbc43341238212) (w 0x159c40b83250652 0x8cc030835f0b6e 0xdd449586b9019a 0x8940cd42ad87fe))) (q (q (w 0xc34021419b9272 0x1f1c2dc8a431542 0x1ef423884310336 0x197415687c912e6) (w 0x192c2c8881b0cf6 0xffc06683750c8e 0xe6441d87bb0542 0x1c0c3e0878306fe)) (q (w 0x48c3df87b90aa6 0x2b6c4c6419b8dce 0x4243ab819b044b 0x924112419b8492) (w 0x46a112c1090eae 0x1eec15083ff108e 0x8941bf83991076 0x1c0c3dc81230f7e))))) (w 0x24d44c6419b8336 0x1d5c124819b0f8e 0x19b8212 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4685909879624235917343),(1,119860593524869),(2,10470064156),(6,16979599447),(8,8117540287062857785477),(9,604184865318429938479321612437),(11,1843241),(12,74959636293042663672438869),(13,16711983273),(14,14563328084),(15,418455773613162511719916544073),(17,76473745596111829108850775),(20,65289853509024612403519621),(24,8560248631284561641617),(26,16979255381),(27,7139992558308122056795707526545440),(31,66498963782546637051822213),(32,136904567357609),(33,487322567291501352247799435107966036549698),(34,47522051017481406482645614444041871364),(35,47522051017484428944849675546907615249),(36,9335079439123485098071),(38,1026913079789002789),(39,761165517469425716),(40,8486403073003550941265),(46,127008962576553),(48,14093884498192089227295),(49,140202632265900),(50,140204712779969),(53,5030510527697029477226264367079497),(61,8117540287063193264261),(62,815244451823886469),(65,106114684526737),(70,106114818867366),(74,16644743317),(75,1376296),(76,9408979024651333673148),(77,140204712665277),(78,15532689986502424977493),(79,9335043413625873662113),(80,14161526950),(82,8486371573100698812584),(83,1098977826827509908),(84,140204713115700),(85,812120101089506725772176728081),(86,292188911588520834529724375060),(87,106114818891936),(88,16980123793),(91,8117549265122437005452),(94,1148557007966085293),(95,871548476862218111512295776287),(97,1008916273667170389),(111,1139547607807819828),(116,1139547059999383758),(117,871548476862218111511356252177),(118,123709823721632),(119,93094261502033005851738132),(124,564567459035597412695129981064),(127,99135754568063921825587268),(131,114852638899398225093468220),(132,136903426220116),(134,626467786025566774630070681732),(139,9298185943824139460677),(140,1035932379846680744),(141,106390084249006641569603613),(143,105015844151468),(145,136904701542484),(148,2596462903820604222816333704167455),(149,7379508363184359145493),(150,140203303690433),(151,125355601207437),(152,3547423),(153,103366958029716727928602697),(154,76473819473161766634635465),(156,1121524412400320564),(162,1144050657679908961),(165,1139529467276263581),(166,864795044384989340),(167,1026937825176912004),(168,12483674284),(169,16980320449),(170,139103723847767),(171,139103322153120),(172,66801121450496542247518344),(173,8377207144781434183289228743082071),(174,37480722203628425615786021),(179,139101174472881),(182,9335178535359059845294),(184,1148557009912078527),(185,1121520017173250208),(186,21270183501184687682448588200282234940),(187,108203214755541699262930991),(188,9003056068993060839629),(190,1139547061542723710),(191,1148557009576845505),(192,73751153519556521301123133),(193,9003042553245503996105),(194,1031441426750709908),(196,9408960992659295944872),(198,15638257736),(199,8376952117345392167870998744997950),(200,7121280977100065587333),(202,1148555359436939483),(203,140203370487985),(205,136903425425473),(208,140204712779965),(214,12953534641),(215,1139544860908855470),(219,871548477895258300936702566432),(220,871547570167862407739535269919),(221,972888031169323141),(226,120960574890117),(227,15436726471),(228,990910679572709508),(229,174245343525695838983103707213150439489609),(230,68623991745293150407744318061729562628),(233,314474553190408551085539557407),(234,103366241058964),(235,124826313813702167562477630),(238,15436906723),(239,2040009),(240,4949482416688356713115265617264808),(245,41875732791398606323322789417916661956),(247,1148546013587841184),(248,8376952117345392140848850285371423),(249,17114325164),(253,470471015927901549889426481225),(260,106115557081245),(261,9335115465172194959549),(262,103915996954781),(263,15034212557),(264,21269696696117403557895721817414959177),(268,871548476862227118711080755217),(269,139102986444973),(270,139103322153153),(272,8560320698774204096645),(273,12618144968447303024727),(275,2040033),(276,136900540071988),(277,33233296335235333353482115552878592065),(278,13826064583),(280,119860794826885),(284,136354207539401),(291,4685909879623765975069),(293,38388006895679902000398401),(295,1098984424769757361),(297,127006345175209),(298,8560262141533687955592),(302,869298093988085920),(305,1081411),(306,67),(307,1139531116745236676),(308,1117015866312695895),(309,117110136520868),(310,1613956),(311,1630340),(312,1728644),(313,1859716),(316,1843286),(318,140200686035104),(319,139100301205556),(320,136904701444265),(321,139102449467444),(322,16980574453),(323,881448370804924730888380129353),(327,1062963875161890992),(329,1139530566720929996),(330,140204712632501),(331,1116963634611494999),(332,5111721882547674288205326105936020),(333,130870610820823696716103700),(337,4686035998006323879967),(338,8117414157133615865989),(339,107598678076772488547999780),(340,140204712779966),(343,972894628238917765),(345,1035932379846656168),(346,11274821685),(350,1062977069368598703),(351,8523413694880100516009),(352,33551602663459632861003820),(355,812120101421584147895967621137),(361,1679492),(363,812120101089506725772310945809),(364,1695876),(367,1794180),(368,140200685994129),(369,2596440612436530886939045869920287),(370,316950433490394291414177030221),(376,881448370657337257603008897060),(377,107598198429891477224464425),(382,8458052038247732569181269674049613),(385,108203214755541699263078479),(386,1013427027099844741),(391,1843368),(403,31133566511758590756855849),(405,15369412741),(407,1031423832416747653),(408,1121495269704794164),(412,68010047270111171421732997),(419,13134545706772720951337),(428,3800484193329906098249),(431,38386973837479377283588127),(432,12953551008),(435,990910679573102740),(439,9335115471769868869780),(440,73752887527039391577047177),(441,1032480683002357733374919475260),(442,1540282755513507910),(444,12618036865563303231561),(455,16711852233),(458,136904298799273),(463,255046177048825345263880806473),(464,2576175540340953888138649257287712),(465,129661795582611912733114394),(470,314474552969101674194794111049),(475,1121531005711491109),(476,59489605696771159777096836939048624165),(484,16980123808),(486,136901345706132),(490,16644874292),(493,314474552120375782775898505247),(508,140203236565190),(519,140204713033900),(520,14020097521897922011165),(538,139650929770524),(540,38219361677679031582849521729004961857),(550,1062977070777794724),(552,140204511576257),(553,1071984270166614182),(556,9408852893623519715476),(557,140200686117036),(560,140204444541154),(561,12654930360857547841574),(564,1044962122311205030),(572,8302007725051375820960),(574,16040476847),(585,4482729470723966991411326340448288),(595,9298230997419579277484),(597,106115557138606),(598,106114684551325),(602,269902968788186869195566759980),(609,12953493664),(612,105015844151461),(613,139101174472878),(614,1148554259522642124),(622,139100905971886),(640,21270183528423902203044975291021099040),(690,1148524020469334161),(704,8560320698775009263749),(705,115457138711705834291388478),(712,3383639),(716,959366238379032733),(717,14093884498193632993367),(728,9408839381174900383916),(734,972894631594852533),(735,99517480599709),(736,136352395239452),(738,9408979025202096021672),(740,1032480683002335215376782622780),(741,765085634516693075998571724820),(742,140203236270257),(743,3547445),(744,102762273731957281459183645),(748,12953321629),(749,140202632167596),(751,103366958043230825345597513),(753,106115355779241),(756,103366958043227526810714191),(758,107598124629397786098835497),(759,12618469227620675018834),(760,77078319204407881946759340),(761,314470321470415540720478142508),(763,106113677393948),(766,106115624247456),(767,16712015912),(768,1148544911861424294),(769,314471832406338143370275766292),(770,128150748948012475185659933),(771,1121523315976503465),(774,126034243351507530727178313),(779,554635525606741540007070810177),(781,869298644079419559),(790,17114579116),(791,1139534415078588564),(792,92368708640808),(793,15301902436),(797,869291496851112079),(798,3449173),(800,2535551290943898797158613677056029),(802,38388006850642804872568861),(806,3481957),(808,106691430237673463931879497),(809,2542459196812556832262378081064722884360478785),(810,13422854216),(811,107598678058758090038738980),(813,14228160596),(818,3514721),(819,12885983296),(823,3449189),(824,7859218307238809895077),(826,12618104422856248696905),(829,3481959),(831,1139531116745236680),(832,16912515196),(834,15436120166),(835,9408699764637844086932),(838,15033466976),(840,127558852821167),(841,9664757776),(842,4482934971793577690338725817147424),(844,1148554806257565748),(845,38388006855147505152696351),(847,21270041497080061025804663766722813983),(848,3800484190580992712740),(850,8458230324885248585012813404741700),(855,106115557138601),(857,8449581680390435315848),(864,16712106153),(865,959370086871089300),(867,136354073264332),(891,16711950517),(895,1081374),(902,125906699329705),(906,174245343444566197243692767160099404218400),(907,8560325196876273451144),(908,1121513419298078901),(914,9372008966515296960686),(918,1148557009912430780),(919,12147925076),(922,16980582613),(923,1581213),(936,16980582631),(955,12953575596),(959,106114684666013),(964,1081430),(966,881448370657337264749968695332),(968,1098977826223325317),(970,1139510222869659781),(973,2596457951153051749317209468690461),(975,1148541614803321039),(983,16711999713),(1000,1008876141962584151),(1023,15101075613),(1029,106114818891945),(1030,12953395357),(1032,115457138711705835902058558),(1033,12618104422856315822165),(1034,31133566493744192046047270),(1037,3416421),(1039,3416445),(1040,115154907121677145612091424),(1042,1540282755513507891),(1046,1148555909729329329),(1047,3383679),(1049,959382182841196677),(1051,108203214782563847118823494),(1052,136903760969800),(1053,14563311688),(1054,14563409992),(1056,990910679573217461),(1058,274854729019115366590001463342),(1059,1589822351414583366),(1060,21270224100671354684636769964616515616),(1061,103669669072943054303297556),(1063,8117540287063797440645),(1064,136904768757973),(1067,140204511649982),(1069,9408979025752925896895),(1070,9187519004479516385446),(1071,3416405),(1073,1967626492090101650069814245589012),(1074,73753182891143743537709225),(1075,21270041497080665636292930020198367264),(1079,16980582616),(1081,945889557894546081319138033751),(1083,119303454654494),(1086,140203236540585),(1087,81919253839900),(1088,16711950505),(1092,136905640345652),(1095,136349441753140),(1098,16980549716),(1100,262470492037476332793191841836),(1102,16980549684),(1103,134703596765236),(1104,106115624304809),(1107,139654620700759),(1109,134153036538004),(1112,2031748),(1114,14563328072),(1118,140203236270255),(1120,3514709),(1121,38388006855147505354022943),(1122,954851638131720256),(1123,1044941227764777096),(1124,3383655),(1125,38388006895680449608409117),(1127,1148524019664150688),(1128,77075994671426125643939976),(1129,6493974569610130817105),(1130,136345952182359),(1132,140200685936800),(1135,21270183520993844115684454984462073888),(1136,1071984266475577509),(1137,7047444454062500708488),(1138,139101174366365),(1140,314474553264218049226603929629),(1141,7822320306140880773172),(1143,9187550532977523703905),(1144,16712007769),(1145,972870438983278725),(1146,9002983985007522218117),(1147,3449175),(1148,102763306749625409194074141),(1149,21269757543345609902387198359876403208),(1150,21269757543346214365297005674597974024),(1153,1135011022027219100),(1154,21270183535851542254262790756862754836),(1156,136904298233980),(1158,126035239624324992524320828),(1159,106692426510490925729022012),(1160,21270183535851542438748247541600976928),(1161,564567155771003225575670390932),(1163,16712007893),(1169,21270224100671354205007912149505785888),(1171,1126034062429536443),(1174,871548477969045276132095819807),(1176,16712007861),(1177,73752887527039391577047172),(1178,16980582569),(1183,841837009926003066741935742996),(1184,21270183535851542438757256940415844384),(1188,1071984268556165296),(1190,102762421323925919114084425),(1201,1098981675319574661),(1204,3481929),(1207,62870636594536924620849285),(1209,2040037),(1210,62871559003799854209179781),(1211,2596462895357311828775237493342240),(1212,14130629332913497563162),(1213,140204713033918),(1214,70125667490469417988456581),(1218,316941969976567255590391824416),(1219,23112715652472401240278458109689823753218575286304),(1220,16980582629),(1221,105564391260213),(1223,16712007881),(1225,139101174407316),(1226,871548476862227120910640980041),(1227,53199193175658590463164552),(1230,124523196739434889154707524),(1231,136904768684213),(1232,127006345150639),(1234,16712007905),(1238,316950433490317721422740758557),(1239,13825794191),(1242,140200686010534),(1243,841837009925958029095454613524),(1244,16711876789),(1247,140200686092464),(1250,134702322122836),(1251,2150128559605231334346751075393563),(1252,16712106215),(1254,16711999669),(1256,107901352330105554903859260),(1265,1613989),(1267,2393611563733162676467502080761885),(1268,8560302678878136598664),(1269,16711999704),(1271,1148555359436914878),(1272,35062649212482430412857364),(1276,5111771402567281864138860839272596),(1282,287233222348656069942127796253),(1283,37782732284096247601995805),(1284,1148557009576493229),(1286,106115489988783),(1292,136354073288905),(1298,21270224108098389977810386484313161760),(1302,1130537659036631188),(1305,106115489857681),(1307,21270000932261458332952081026183856148),(1309,115457138711705835902189662),(1310,140204511314095),(1311,140204712829133),(1317,1148544913740734662),(1319,16980025501),(1320,871548476862227118710610722833),(1321,15436865735),(1323,140200685994144),(1324,972888032578633861),(1325,16711983320),(1326,8560104494653659848837),(1329,140204712960220),(1330,139105000005852),(1331,16711983329),(1333,16712106209),(1335,12618036868861905264713),(1336,15237474527328661594185),(1337,1013406682913554568),(1340,2596440612436604691930289309106208),(1341,2596388618048038957792641534918673),(1342,9003002020299101733012),(1345,4949484888639168088682494141178004),(1346,136354877857879),(1348,972877036052947077),(1354,106115624304815),(1355,1062977070509400240),(1357,16711753897),(1358,102762421346446116274118676),(1359,2596440612436604691931938643697696),(1364,2596440612436530886939045869641757),(1369,140202833731774),(1375,9335065929974743187604),(1378,1044928033423761544),(1380,1121499673456427156),(1382,79171347292193),(1383,17114800359),(1384,8818611126460476784800),(1387,1031445275242733749),(1389,16711876777),(1390,1148545462221480112),(1391,129757943029936),(1393,9150634525732254580777),(1396,123160269398222),(1398,2040021),(1400,8458066897759923964227587458506773),(1404,871548476862227118710610714641),(1406,1098994319703179412),(1407,21270183535851542438757254739848855581),(1408,127006345150633),(1410,140204712976574),(1415,1031430430090764457),(1417,117110136447109),(1419,1008923427472842921),(1421,17046446175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec2d983850f35 0x1d5c2038561044e 0x1e9438187b90212 0x1db439b86e703be) (w 0x7040d642258336 0x2364159825f055b 0xae611f83611206 0xffc1c2851d03f5)) (q (w 0xae404488c50aae 0x1f244b9823f0f7a 0x1efc0848575044a 0x1e9438187b90246) (w 0x66c3b6873703be 0x1f1c0a9886e8213 0x66c084c76d0212 0xd3420181328247))) (q (q (w 0x66e24d88c682a7 0x2942112c3091131 0x20b412d40d181a2 0x72a15cc5af04be) (w 0xe4c0f541cb8a62 0x14c440141eb8a7e 0x153453e42bb806a 0xb7603a836a859f)) (q (w 0x1e22173c0770d85 0x144c48242eb804a 0x14c42e581d10a1a 0xbbe1c080be85db) (w 0x217c40d82f106ad 0x2bb43e442f18a6a 0x57c0b4872485eb 0xbd4402415f828e)))) (q (q (q (w 0xbee541836a85eb 0x14a008c0150021 0xbfe06e805b062e 0x26120cfc19f0411) (w 0x28a183c3fb064a 0xa3416e43098752 0xb4416d83ee85bb 0x16cc1fe8a24861b)) (q (w 0xc5603086fa8627 0xc663ae83270ebd 0xfe16a83df007d 0x12643af83270ea9) (w 0xb5602787310906 0x56212ac2ab04a9 0x9fc3b24159838e 0x1d5c1c7875484ff))) (q (q (w 0x26243b2427f84fe 0xaac49a80228557 0x1d94141827f0562 0x11c43aa40238eb2) (w 0x14fc3ab8395009e 0x1d7c187853d0eba 0x126c187427f8eb2 0xa0c13f85548507)) (q (w 0x9fe158830f0502 0x167431e850506ad 0x17242bf86b50d52 0x98412f81f7045e) (w 0x197c01b42838ac2 0xd5c0e5885f095e 0xde13d85b30ac2 0x1d62155c04f0eb1))))) (q (q (q (q (w 0x8c1dd8401073e 0xdc28283a08637 0x23bc26282830182 0x9ec1dd831b0ebe) (w 0x14f429f875d0eae 0x10042aa85190a5a 0x6c42ad837f0df6 0x9fc3ad85b30936)) (q (w 0x1d5a01bc7630046 0x11c4360853f0556 0x6c3ae8acf0ebe 0xde3b180370ece) (w 0x1d5c1dd83270eb1 0x2b3c3ae875f15da 0x9fc3ad802312e6 0x141432842838e62))) (q (q (w 0xeec2d983a1083a 0x31c2ec86dc8557 0x1bec20082ab0182 0x14fc3ae875711d6) (w 0x1d6c15880230a7a 0x1314141876704fe 0x1d641d681388557 0x1314011827f0eb6)) (q (w 0x1d9c155855508de 0x146447741398506 0xe7a155c4830aaa 0x2bb43ab431b8776) (w 0x25cc3ae831b063b 0xa0c3b383fd0046 0x4e4155875f0eb2 0x1d8c01b827f0eb6)))) (q (q (q (w 0x4e60ef8754806f 0x28da01bc763006e 0x9fe1dd85310696 0x962141c90f0831) (w 0x233c3bf42ab855a 0x11c434c42ad81b2 0xc6e00d804f0eba 0xc664b98acf0631)) (q (w 0x67c51943358e62 0x30453c419f895a 0x8b611683f88677 0x57219ec02d04e1) (w 0x206c3c6828705fa 0x9e013896e82bb 0xbf607081b500b5 0xfe06d806d007d))) (q (q (w 0x4ec0f68161023d 0x10e22a804280db 0x2b1208fc0d315fd 0x146442e4161805e) (w 0x7b6244839b0aaa 0x42c1108013065d 0x6f421988b10a96 0x160413640139262)) (q (w 0x24c44584221889e 0x10cc2a582210216 0x1c1a009c47b0026 0x1f4a085c6cd0192) (w 0xb62110c7c5006a 0x5ec51d432f80ea 0x14ec14243458b06 0x6460a48190850b)))))) (q (q (q (q (q (w 0x27a152c0d70549 0x15240c1409f87a2 0x58624d81608307 0x1e32143c535050d) (w 0x1294160434f8a6a 0x9fe1c0827e8583 0xbc214fc29f060d 0x16e408f42f184f6)) (q (w 0x7862a481e0823f 0x6520adc55102b5 0xb441f841958ae2 0xd4e03981d4860f) (w 0xde20f4c1e90581 0x24221aec34b1096 0x1bcc1cc80db11e6 0x14fc3e3888900d2))) (q (q (w 0xd743ea43618e96 0x45c3da852d06fe 0x156c29f87c70a7a 0xd843a583950936) (w 0x14641ca860686c3 0xd863a583610fea 0xd861b086c10e95 0x7bc05781251369)) (q (w 0xe941838412815f 0x5ce1cc8173085e 0x27a2183c01706c1 0x178c09e436188f2) (w 0x11a2081c103161e 0x200a09ec121057e 0x25cc3f542bf860e 0x77c3da436388ee)))) (q (q (q (w 0xd8e3a5880306c6 0x144407080ef1465 0xb1c2f680690daa 0x25a43268889076e) (w 0x190c31f89c90b9e 0xef4193894d0fea 0x1cdc3da81170de6 0x1f841c0834b03be)) (q (w 0x14d41b1874b057e 0x1dec40189730fd6 0xf3407886a081df 0xc9c1de86f300de) (w 0x1fac24c87f50f6a 0x1f844b989311392 0x8c444874b057e 0x1d2c07781e71006))) (q (q (w 0x191c07f815c81df 0x177c23883b10c3a 0x1fd4218839f14e2 0x6c14087eb022e) (w 0x1f841c0834b0f3a 0x1ed440180ef057e 0x14e415f87e107fa 0x1fd207fc80303be)) (q (w 0x25cc56787eb003e 0x77c3da80ff100e 0xafc3f083810ffa 0x200c114880301de) (w 0x2bb4401401f81de 0x3fe24281c681df 0x3be00f80ef0f8d 0x1f5208bc2310589))))) (q (q (q (q (w 0x7c3ea40ef81de 0x145c516415d8f8e 0x8c628d8afc8453 0x13fc27d83fd06ed) (w 0x97c09b80ae857f 0x8fc2ab85550112 0x123c07c40af936a 0x8423b88fa81f3)) (q (w 0x1f3445a832d04f6 0x24209bc37f01aa 0x157c2bf436380e2 0xa46148836686cb) (w 0x1d7a1b6c49b10a1 0xcc43ae828108e2 0x1d5c027801b072a 0x1d64187841506da))) (q (q (w 0x33420089228037 0xb6c1f542818466 0x2b6c19a42db85a2 0x1d6c01183bb0eb2) (w 0x272198c7670036 0xc543ab86b70702 0x154401b874f0a7e 0x1d6400d875b07fa)) (q (w 0x11bc16a409d8046 0x8c18e83bb0ab2 0x1d7400d875b0eb2 0x274198875685ab) (w 0x296c09c82d50a7e 0xffc42380be813b 0x1d6418c8754817f 0x2741c987570776)))) (q (q (q (w 0x4e600d875b0046 0x15842a882810df5 0xdfc01b874f0b72 0x6c3ad80230776) (w 0x2743ac83930eae 0x4e418d87308037 0x1d643ab801b0ece 0xe6c3aa809d0726)) (q (w 0xcb416b401b813a 0x1064174857a8047 0x6c3b14037877e 0x27622687cc8037) (w 0x163209cc32b0f11 0x9f400d420b8416 0xb56255801a84fb 0xa4210bc2170035))) (q (q (w 0x6f4135429187ae 0xba60ef87b685af 0x62218ac1df0e01 0xffc3804189847e) (w 0xc6e04484c28633 0xe6c39b88390256 0x164418c88128257 0xdfc095835b0c72)) (q (w 0xeec298839b0696 0x20f445a8035003e 0x2b3c3d6412b9072 0x4ac2a8855305d2) (w 0x232a095c39b116a 0x5c3d443198702 0x227c3d383150632 0x155c17486e50f6a))))))) (q (q (q (q (q (q (w 0x48c0c4873710de 0x156c24d873915da 0x6a095c1df0256 0xeec1ad41898986) (w 0x25ec568872c85d3 0x26e3eb81710136 0x25da0b8c165137d 0xeec1a585b307fa)) (q (w 0x29e42858922862b 0x186c081431d87fa 0x29615580a48207 0xb44f480ff0671) (w 0xa2614482d1072e 0x4b2052c8a10149 0x128425341ef83de 0x40e081870c8557))) (q (q (w 0x1b9a168c2371131 0x1f82198c3bb0782 0x79c3b84307860e 0x193430243358e7e) (w 0xd6e12289a08673 0x1ad21b6c23d1341 0xe1c108437785e2 0xdee18480b48423)) (q (w 0x1f2c1c4c34b0c81 0x14fc3dd87370dd6 0x1d444e4837f060e 0x49c19a89eb0256) (w 0x1ea219ac9730fb2 0xe2e19a873f1536 0x245c091834b0c2d 0x181c28c855906fe)))) (q (q (q (w 0x120c3e5838b0562 0x2b3c3f18935060e 0x4f21c5c3350e7e 0x1b044f581b10a32) (w 0xcd439f838b0ee2 0x273400d413d8906 0x2434323413d827a 0xd861a08360866b)) (q (w 0xe2e298852f0f79 0x84209ec7af0279 0x6a108c34b07fa 0x2384253439583ce) (w 0x4840f6855a8743 0x79c3b541ed8906 0xddc2cd43a58e72 0x1dcc3b7847701ea))) (q (q (w 0xe9415a877d0e66 0x1ad21bbc3bb06fe 0x166c1a586ed0c1a 0x15842d983bb135a) (w 0x1c1446586e8874b 0xe243a643a5874a 0xe943f684350fae 0xe6c1bb812b0e6e)) (q (w 0x25cc2ad837f0246 0x11840f689310036 0x4f428c88ef098a 0x14ec29f815d0906) (w 0x5ec160413d9392 0xd140f4857e82bb 0x20bc35685830b36 0x253425986391182))))) (q (q (q (q (w 0x8441a583250396 0x158429783fd0aa2 0xba20bdc3870776 0x7c298834b0702) (w 0x8c41b441cb806a 0xa0a0f4c53f0726 0x6a0f6c3b30ac6 0x267c1ca42119372)) (q (w 0xb06564801a8507 0xdca174c5610501 0xc961dd86a503ee 0x2bf21bbc00304e1) (w 0x1fe427807f0022 0xe263b782010dd1 0xe561fa83b5153d 0xd5a1d2c12b0ed5))) (q (q (w 0xd5e1a583810776 0xe9e01a89b7003d 0x1ea1d4c28d0e2d 0x85400d407b87ce) (w 0xeb64b1801a842b 0xdae28b852106d5 0x59e12f816704b5 0x7861c8828b03c1)) (q (w 0xba2037c06f0035 0x29c31642e98a9e 0x24ca1d8c541037a 0xd9c29485590886) (w 0x7a60f4807f1082 0xed600d853f0726 0xa420f4c53f03d1 0x6a148c38d00ea)))) (q (q (q (w 0x3ec00d421f843e 0x76e0ed801a81f7 0x6a0ecc1d90035 0x84c00d4207840e) (w 0x1de03b801a8427 0x6a0eac1d50035 0x1cc00d407980f2 0xede2a0801a80e7)) (q (w 0x6a1e1c54d0035 0x6f400d41018202 0x6fe0df801a837b 0x44a088c1c30221) (w 0x83400d41138386 0xf2e1e6801a841b 0x6a1e6c9310035 0x16f400d43cf933e))) (q (q (w 0x29e053801a87af 0x6a1eec4dd0035 0x23d400d4295852a 0xf860e1890287bf) (w 0x6a1f4c7950035 0xdc400d43eb8d4a 0xfb64e2801a86e3 0x6a1f8c9930035)) (q (w 0x166400d43f79156 0x10162e2801a8807 0x6a204c9130035 0x2b5c00d440b94b2) (w 0x93e127801a881b 0x6a209c72f0035 0x9ac00d441794ba 0x1066419801a84d7)))))) (q (q (q (q (q (w 0x6a20fcb170035 0x2c4c00d44239512 0x53e0a7801a884b 0x532195c32b0035) (w 0x293c00d414d8386 0x10a622c801a884f 0x6a215c5b10035 0x1a1c00d442d8d5e)) (q (w 0x10d62df801a885f 0x6a086c1c30219 0x94c00d42e785ce 0x1f603e801a84a7) (w 0x6a0c0c1810035 0xa6400d443d8dee 0x10fe38c801a8533 0x6a220c9330035))) (q (q (w 0x4c00d42cf859e 0x8a6114801a8027 0x6a118c2310035 0x1e4400d435386a6) (w 0x4e609c801a8887 0x6a16bc2d70035 0x17f400d41038206 0xc6e18d801a888b)) (q (w 0x6a192c3250035 0x70c0f0407f80fe 0x7861d8801a8387 0x1efa00dc1e90035) (w 0xb2a0f4c7c5027a 0x3941a080ed01f2 0x3e6072818881db 0x7a60f480350f9d)))) (q (q (q (w 0x1fa2129c42f04a5 0xec6401852f07aa 0x16cc1e088210821 0x13fc285811e885f) (w 0x7e01a801e888f 0x18c201ac05f03b5 0xa5c0bd4449805e 0x4b402e88050fd2)) (q (w 0x11bc00f82b10fe6 0x1763fc83830032 0x217c08188f90b81 0x4cc1cf86470fd2) (w 0x11bc00f83bb0696 0x1743fc83830032 0x82451986d28033 0xc5437880c10196))) (q (q (w 0x1a4409688050632 0x7c219847b0026 0x3040f7405d8fe6 0x1fcc0bd81b7100a) (w 0xd2c4a6885f0cbe 0x40e00f83bb0706 0x22f432082d504b1 0x20c40286f1047e)) (q (w 0x6d43f98103052e 0x18fc4b482c70da6 0x7c1dd834b129a 0x1d241c1847704f6) (w 0xe0c02e87e90032 0x1cdc378405d87fe 0x24fc1ea80690107 0x4cc3f4864710be))))) (q (q (q (q (w 0x643a4805d064e 0x7c1a583ff0776 0x1f7a00cc2bb0706 0x2b202ec0190ffe) (w 0xaec1e28069114e 0x4cc3f981ef003e 0x23e431c859101ca 0x643ef834b0706)) (q (w 0x17600f805d0de2 0x201411f82b908a1 0x39402e83f3080e 0x3940c480190fbe) (w 0x24b200cc0190fbe 0x2ea02ec0c70b66 0x643e9410386f6 0x1f4c45a8ada8033))) (q (q (w 0x6de56d87d282f7 0xbb2104c9350fa9 0x1f540a185b901e2 0x1a449a849b0366) (w 0x26ba15cc3bd03fa 0x3c0138053066e 0x6cc0b081430f12 0xae437480d70936)) (q (w 0x6dc1bf801d005e 0x1f4c13c87cb0ede 0x253413a809c804f 0x12bc32f885f0b92) (w 0x244446f80eb0a16 0x35429c85b903fe 0x1f3424a8105065a 0x142c32f885f129a)))) (q (q (q (w 0x7fc1dd891101d6 0xcb406a85390b72 0x741bf87890412 0x1b2c3b787d3036e) (w 0x9e43e5817b004e 0x2760398788804f 0xedc04e84430f11 0xfda013c7d3004e)) (q (w 0x2761db842d013a 0x195a075c6c10fa5 0x11c407886050c9a 0x1f3c095819b04f6) (w 0x58601387d3027a 0xac0b0880d0dd1 0x1ee43ea87cd0f12 0x14b429f82850a7a))) (q (q (w 0x1f4c013809d01d6 0x1f4c044886e804f 0x944215409d8faa 0xfac0ed83f30426) (w 0x3c420d805f076e 0xbc43318a9d05e6 0x187c4b4885f1036 0xcb41c3827b0156)) (q (w 0x25cc09587cd08ea 0xcc4060813d0f9e 0x38457686cb0f72 0x1cf413c87cb01b2) (w 0x842055c7d3004e 0x1f4c055898b0112 0x4aa055c09d004e 0x1ba4365842f065a)))))))) (q (q (q (q (q (q (q (w 0xad43b780d901c2 0x27406080270fa6 0x1f2c0558b1b0fae 0xc6c10840eb84f2) (w 0xdfc0dc801c82c3 0x204435c86650422 0x2c6c0b0876f0466 0x16cc09e87cf0a9e)) (q (w 0x9e43e580ab0fae 0x1c143e980eb013a 0x2ae01382b4813b 0x2a7401ac0f10069) (w 0x3ae1c3885f05e2 0x3ac32f8b1b0839 0xedc06983bd037a 0x11d457687b9070e))) (q (q (w 0x1f3409e87cf0e7a 0x9e43e585b7004e 0x77c3d389890fae 0x109a0bdc7d30156) (w 0x5ec374419b8156 0x262420287d50336 0x1f4c05580270faa 0x1ee400e801a82f7)) (q (w 0xebc1e083bb10fe 0x1f4c01382790f96 0x1f4c57687b88037 0x6de17487048337) (w 0x6e63e980ab0421 0x19342d586ab06c9 0x83432b84d711c6 0xb04078812f03ee)))) (q (q (q (w 0x1b2c17581bd03b6 0x25cc3e6813704f6 0x6c2dc83b7013a 0x1f3c013873d08ea) (w 0x1f2c0dc87d3027a 0x5ec0cd853104f2 0x6da09bc0ab00de 0x16e41c380ab0036)) (q (w 0x1f2c3e9813d0f9e 0x66c09b87d704f2 0x2ac0de413782f6 0xfcc04281e0836f) (w 0xdfc075865f0236 0x2bb410887cd0f72 0x2ac00d83b712e6 0x1f3c013873d08ea))) (q (q (w 0x1ba40bd87d3027a 0x6dc13c87cb026e 0x2a7401a834e81d7 0x741ef814e806b) (w 0x18f433780350f72 0x10c429781070d52 0x27413c87cb0f9a 0x11d4055801b076e)) (q (w 0x4f43e780270e7a 0xe2405581390fa6 0x6dc09b817b0492 0x1e2200dc0eb0fae) (w 0x6c3d388b50816 0x98200dc0ab013a 0xedc04e825b049e 0x7600d876f0fa6))))) (q (q (q (q (w 0xb5404e823d0889 0x7600d876f003a 0x134179827b0671 0x26c4b987d50f9a) (w 0xd639e813d0f9e 0x16cc17689730099 0x13603483bd040a 0xd402683c90fa9)) (q (w 0x740cd812b070e 0x27401382790f96 0x763e9801b0ede 0x1ba400d87370edd) (w 0x1c40c2401d803a 0xcf41c886b2804f 0x13624781c2806b 0x26e17b833306ed))) (q (q (w 0x1360268351006a 0xb2417c831106ed 0xa2c2a4849710ca 0xcf41a885250722) (w 0x1032026c04d006a 0xd4401a804d0136 0x13613782c2806b 0xb241f780330219)) (q (w 0xd0413782df04e6 0xb74247804d05ee 0xd41eb80270306 0x9e14585490722) (w 0x16aa01ac35106ed 0xaf41ee404d83e6 0x16441fe88728137 0x15ac42d409d905e)))) (q (q (q (w 0x3ae19682188157 0x41e13b8329056d 0x1f4a086c645003d 0x76208dc7b314de) (w 0x1b1a09bc89d042e 0x4e61ec8a3f0f3e 0x1dc008c0110391 0x118c1be414f85ae)) (q (w 0x2843f981150542 0x5b43f480491602 0x161425c85290692 0x18bc1b78abf029a) (w 0x229c0ab80db050a 0x19fc09c8805080e 0xf6410e814f0e1e 0x8841bf82b104d2))) (q (q (w 0x792024c221012a 0x11c4143406d80da 0x1f4c46187c4812b 0x167a09cc37f071a) (w 0x50c04b414d92f2 0x146429381d8829f 0x5b60d8809682af 0x13220bdc08f04f9)) (q (w 0x60e130825b037e 0x3ba0c2c4230da5 0x8a451e419b87e2 0x6de1ab801e8363) (w 0xe041a583bb0675 0x6e640283fd114e 0x6fe28b852303b1 0x26fa022c1310089)))))) (q (q (q (q (q (w 0xc7c36341c3835a 0x18c2d5820f0756 0x70c0a4823b03ea 0x6f421481bf0582) (w 0x106020809680c7 0x70e0ea800b1161 0xfda0c1c1830581 0x70c048839d0786)) (q (w 0x6e20c1c1d50306 0x1f7c40287c50b66 0x4dc17380ef0373 0x740318183037a) (w 0x15842d98922826f 0x4de0b081368307 0xeec1a585b314f1 0xd0c4ba88b08387))) (q (q (w 0x32c37886d3036a 0x1f1458d81c3018e 0x1f7c38788050372 0x7445381bd05ce) (w 0x18e031813703be 0xb9c3ef83810f89 0x77c031801d037a 0x18e07c819b026e)) (q (w 0xd9c1b486710461 0xed419841378786 0xd64095419b875e 0x1f7c346832b0fb2) (w 0xb541e2836d0fb6 0x85400e86eb0f76 0x6f4031821701de 0x1342b88a188387)))) (q (q (q (w 0x22423e8015058a 0x6e42ed81b114a6 0xc9c3d9802d0312 0x740b087f30fd2) (w 0x85c07781c30662 0xdb41098777042a 0x25c0de806305aa 0x11041db88b08313)) (q (w 0xf520c4c1bd0312 0x1f120c4c18902c2 0x202c0c441b18246 0x6f403182d50362) (w 0x1c3c1ff83748313 0x2be0de801d015e 0x66e1e0819b0de1 0xf5408a88150fd1))) (q (q (w 0x142c2b08805136a 0x18c10b80ef003a 0x1743874115837a 0x164433280af05ea) (w 0x4542bf86a30d5a 0xf0c1aa81f70de2 0x3bc0c4841f0336 0xe140318215042e)) (q (w 0x562057c01d0542 0x19c414c8371061a 0x1ecc41d8027026e 0xf0c1aa8215042e) (w 0xdb410982d7083e 0x6f4031818905aa 0x85c1d8411582c2 0xaaa09bc06302c2))))) (q (q (q (q (w 0x20140d684d707aa 0x7409b80af052e 0x107c1038213042e 0xb541b681610fe6) (w 0xac40de80630312 0x3e40b087df022a 0x18c03988b080c7 0xac408ac12b015f)) (q (w 0x5662098062826f 0x180a0b0c17b0aad 0x62600f85310662 0x18e42c887d10265) (w 0x17c0c486eb074e 0xd2c031807700de 0x564061801f0a62 0x4ac15080f9026e))) (q (q (w 0x5843f14189803a 0x5861db80f900c6 0xedc031808f0aad 0x4cc1ff871304fa) (w 0x5840e586390b22 0xd2c031805f0312 0x7409b81590186 0x4ca047c12b01f2)) (q (w 0x72c31c859111aa 0x30c1a5806300be 0x3e400e813702b2 0x23c3ef8115011e) (w 0x174385408f81f2 0x217c32f8383078a 0x17c09b87ad074e 0x7a407787bf0a62)))) (q (q (q (w 0x18c03786ef00ee 0x23c07c87db003a 0x84202ec0af027a 0x4f402e87f702f6) (w 0x176031808f015e 0x218c46c80e100a1 0x25c38583ff018e 0x25cc3f2827b0c82)) (q (w 0xd2c1e282b1027a 0x14602e80690706 0x299c3f286410bfd 0x144031c7db134a) (w 0xe0c1a5813d00ba 0x23e0cb89a480a3 0x4f402887370ddd 0x1cdc37640518256))) (q (q (w 0xeec502897306b2 0x4ac028805d0a72 0x144503805c815f 0x220404b40518256) (w 0x3e639b86ea8187 0x17dc07c808f14ad 0x2672028c0af00a2 0x101c376827b14e2)) (q (w 0x5cc36b853d0646 0x1bd4150838314d6 0xd5409e86ef0dca 0x15d439b89a508de) (w 0x17dc07c81df00a2 0xe7c4b986ec811f 0x1bbc37286f507fa 0xeec0288737027a))))))) (q (q (q (q (q (q (w 0x1f62047c1df011e 0x14e44f840af92e6 0x4ac1c1806300ba 0x174034834b027a) (w 0xa1a031c08f078a 0x1fb423880430962 0x4ac099897307ea 0x18fc32688c904ca)) (q (w 0x1ab420887f70bd2 0x1644028813d1182 0x17404785d10c72 0x14603183810696) (w 0x12a031c401085d 0x6ac0c8805b062e 0x12e01280e1028e 0x72028c0510039))) (q (q (w 0x48c028805b803e 0x4fc04b405195da 0x8b42e68948811f 0x3e623d83f9099e) (w 0x45607481350b1d 0x1b2095c13d0f9d 0xeb400483dd023a 0x4040de889d07d2)) (q (w 0x79408e820c8013 0x94029406d837a 0x7940c386ff0072 0x8340f9806d0232) (w 0x1c3c1db82c1014e 0x6f436b86bf00de 0x30406980cd01aa 0x87c01e810280a7)))) (q (q (q (w 0x13c37440d58292 0x13c38241038dce 0x11bc08180c50e06 0x3ec0a1826b086a) (w 0xbc0de8147034e 0x1c0c1e2835881f7 0x1094077870910ee 0x1bfc004832b0846)) (q (w 0x304062870b0e0a 0xf2c378400980a6 0x29ca03ec07d0202 0x1a3416c81b3135e) (w 0x1cc03e402f805e 0x7cc0f28009005e 0x2602981bd01f6 0x23440f1806d0de1))) (q (q (w 0x40401583530796 0x1bfa017c1bd00e6 0xbe01786930192 0xbc06780c50d7d) (w 0xe6438740098012 0x1c1c35f86ff0846 0x14c06080cf018a 0x1b61878706805f)) (q (w 0xc3a03ec1851161 0x265c15940fb8012 0x940f9811903ca 0x1a34037803901aa) (w 0x6f407d86eb0d9a 0x24017806d0192 0x132004c0c100a6 0x2d40df80a30292))))) (q (q (q (q (w 0xd6c21a820d025e 0x65400981bd00de 0xbe00480c1099e 0x146413784170885) (w 0x48443e8601090e 0x1bc2017c009005e 0xbc004813d018a 0xbe004813d0e1e)) (q (w 0x2d44f782430611 0x102416d812f15d2 0x8342018435037e 0x109c037835b04a6) (w 0x2400980c1037a 0x33436b4009805e 0x314375401381a6 0x2401780130e0e))) (q (q (w 0x1406286fe8013 0x314387401380e6 0x1afa017c3990de2 0x1b5c37f80cf004a) (w 0x1401286bc809b 0x24402680c50192 0x1601780130182 0x30438780c900f9)) (q (w 0x2012009c08b087a 0x2441cc870f0272 0x109c03780ef0026 0x1600480c1000a) (w 0xe4c34d834b0f75 0x1f7c3f18427060e 0x2406280cd0dd6 0x1c22004c37f000a)))) (q (q (q (w 0x48c07887010d42 0xf2c1cd832b0e16 0x1c3c37f813d0726 0x2600d80850012) (w 0x4e34680cd0dfd 0x108a00dcacd0215 0x304009801b0012 0x1cd43634005800a)) (q (w 0x1a0416982df05b2 0xb6416982df0526 0x127404b40098d02 0x6e125801e8027) (w 0xb72017c3c300fd 0x90454a404d8722 0x1b606e819e80a7 0xa7a037c27f003d))) (q (q (w 0x15441a2407d870a 0x2160de808c80ff 0x41a045c319003d 0x281c00f408d870e) (w 0x28e0ff81808123 0xa0205ac38306b9 0x129442240c58b6e 0x33e25184b48193)) (q (w 0xc7206ac315003d 0x162404d40dd8aa2 0x2542bb8af08137 0x13c218855306b2) (w 0x19ec4b483b9012e 0x206c32b80b50c96 0xd2c1c183790c8e 0x9ec00f853108e2)))))) (q (q (q (q (q (w 0x2560d28096809f 0x25a05ac1a9012d 0x66404b40fb81fa 0x40e24f809681fb) (w 0x25a083c491012d 0x122c04b410b890e 0x4be0d980968233 0x25a099c19d012d)) (q (w 0xac04b40338066 0x40608080968057 0x25a08ec11d012d 0x41404b41218242) (w 0x4d609d8096820b 0x49204bc141012d 0x49c0874125824e 0x4460938110821f))) (q (q (w 0xb9a052c23f0149 0x73c54e4127837a 0xeec42f82f106e6 0x17fc2ad413784f6) (w 0x23402141399162 0x19dc1fd83f5011b 0x11c409b839f0c3e 0x25cc2aa8633076e)) (q (w 0x1e2432a82a10036 0xeec09c837f0736 0x1a340f585b90cb6 0x9b413185ff0186) (w 0x199c34280090aea 0xb7c169827100a2 0x18ca09bc8b1027a 0x196c1dd832712e6)))) (q (q (q (w 0xe4c3c4868d0caa 0x1a1400483990736 0x4e609b88b1027a 0x4dc02881e70ccd) (w 0x4e445883cf1162 0x10f41dd868c8273 0x10fc32d8789064e 0x9c4342826d0012)) (q (w 0x12343198137027a 0x22c409c84990caa 0x144333813703ce 0x3ec3bb40099162) (w 0x1dd209bc08f03ca 0x54209cc13d00a2 0xea2099c0b50266 0x4c165413b8722))) (q (q (w 0xac182413f8066 0x50e090815a8283 0x14842b8808113f1 0x4940f241478a2e) (w 0x5262ff8916824b 0x44a0acc10105ad 0x70409b415b82e2 0x25407e811302a2)) (q (w 0x4640908097011e 0x4661578008812b 0x1ce039810103a9 0x1f6409e804f0fb5) (w 0x5243dd40418082 0x2ba020c7a90082 0x1ea409e87db009e 0x77c02083930f76))))) (q (q (q (q (w 0x14414187708083 0x40624c839b0082 0x1f6c576804f0f75 0x2bc08087a9027a) (w 0x4060158008815f 0x4de090810b012d 0x51a01dc03b0095 0xbec09a404b8112)) (q (w 0x2be05787de82c3 0x20dc51d81770449 0x153c21885f30b3a 0x3dc21d41718ac2) (w 0x12cc4e885330966 0xa3a07bc5330406 0x5b447241738622 0xb5408e808482ef))) (q (q (w 0x2bc3e540858426 0x14e1f0805282f7 0x220c0c10b0259 0x70409240038006) (w 0x49612f816d035a 0x53a0a0c1410011 0x234a0b1c16302d2 0x6ec00440398072)) (q (w 0x3b20b4c39701b6 0xcc1cb80e506c2 0x4cc09b40e58026 0x114c0f282430202) (w 0x3b6267810b0242 0x4da099c3d10005 0x36412b4185825e 0x13640bc8002830f)))) (q (q (q (w 0x5e627c84f10a3e 0x6263b883bb0ef5 0x12e40bc41918eda 0xeec3df417994ca) (w 0x40c2ad41958fea 0x3f607e8a0c8207 0x2994083856d02f1 0x3a20bcc1af02da)) (q (w 0x5e408384b915be 0xa0bcc54502da 0x18a0cbc3e507a6 0x3a410d4063818e) (w 0x66e2dc88028333 0x1b1a0cec2970399 0x58c54b419f8ae2 0x6963168013016a))) (q (q (w 0x1620d3c2a51161 0xc8c22480e10c76 0x2be421081af0da6 0x75c06e865d075e) (w 0x31c46a816d001a 0x1ecc38781770de2 0x25a02cc41504d2 0x21c04080a102c2)) (q (w 0x964265811d0112 0x5b402c822f02ce 0x57c08940598ef2 0x4c0a781370276) (w 0x1f4c2cb80590066 0x8843bc817902da 0x19ec194804280b3 0xa841ca864b130a))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc134811b00fa 0x20620a87d30f32 0x53c09d81990225 0x204019801315ba) (w 0x20140bf87f3150a 0x1fa437880c700b2 0x5e40bb88d50e1e 0x1f4c006877902da)) (q (w 0x19c0e840598442 0x73415f882501e6 0x197415085cf0b22 0xcb457c89850cd2) (w 0x30406c86d30de2 0x9a41e480b10e1e 0x3420a87990f66 0x45a033c7d307fa))) (q (q (w 0xa341a483510bde 0x16444588391009a 0xdac105404d8aa2 0xb144588075038e) (w 0x9d4257809f1432 0x1343358347054e 0x3d429b83910fa6 0xf2411080270fd2)) (q (w 0x1361e480870fe6 0xe4411c825501d1 0x13404382b1031a 0xff4033804d8792) (w 0x1640be82210fa6 0x1f4c401801f112a 0x265406440678ef2 0xdd4111807f0616)))) (q (q (q (w 0x20bc04e86650236 0x104435186ad0b22 0x9a43d987990782 0xa5c1fe88a7082a) (w 0x53a03ac7d3100a 0x42c26780f90742 0x5ac22d408782da 0x3842b282fd04be)) (q (w 0x106c191832d0da6 0x1fcc08d85910cba 0x9a43d9816d010e 0x1d408084150fa6) (w 0xffc2ba83c1018e 0x1b4a043c7d30e1e 0x164432e8af900da 0x46c09b87f280db))) (q (q (w 0x9a43d9816d00da 0xa5c38783ff082a 0x5b4156406d8fa6 0x27403f80c8812f) (w 0x19741df82a1105e 0x7b4488807d130a 0xffc19680cb15f2 0x1124036407f8ac2)) (q (w 0x201414b807f0da6 0x1c3c04386f1012e 0x1f4c3cc87b304d2 0x204a036c533082a) (w 0xe041dd807f866a 0xc3419781c8810f 0xb3404a81c7051a 0x1f141918027027e))))) (q (q (q (q (w 0x232c045806306fe 0xcc2ba84150de2 0x22e3e988050026 0x1f1204ac39106c5) (w 0x22c06c8095010e 0x201445382970ac2 0x1b4019870f07fe 0x1c52043c7d30a66)) (q (w 0x58c278408b8a02 0x2560b684cf0be2 0x9c04a813b02b5 0x4c0b68033029e) (w 0x190c14d80ac812b 0xd2c1c085d100d2 0x1bc41e080950f8a 0x1c3c1ff8087012e))) (q (q (w 0xcc009814f01e2 0x1de43e9816d00da 0x1a603385330aea 0x229c1fe856100fd) (w 0x1b61dd8381100a 0xb8203ac0750105 0x2be4369807f836a 0x1ecc08d85910cba)) (q (w 0x1f4c1ff841504d2 0xf04063808a810f 0x1fcc2e682ad0de2 0x9a42998075010e) (w 0x1f4c38783ff082a 0x1fc01186d280eb 0x11d408d864b12d2 0x1f4c13487b30542)))) (q (q (q (w 0x12c42b4023882a 0x6411f81ef0f8a 0x8c3f985cd055a 0xffc03a8297100a) (w 0x1f4c3d985750e1e 0x23543e94023882a 0x3640dd88b08097 0x232c41d80758de2)) (q (w 0x14cc3e9880500da 0xf04041406d8562 0x1fc36980cb0116 0x14cc3e9870f00da) (w 0x8e2036c04b0046 0x16ac2d684d515d2 0x1f1441d8125028e 0x14e029823f0562))) (q (q (w 0x105437883c113ce 0xa5c40285330aea 0x12c3e98a8500da 0x4b2025c7370046) (w 0x2014025807f831a 0xac43e9806d052e 0xd341d1404b8046 0x20bc1818171138e)) (q (w 0x1ab411b82351192 0x104447482e50d46 0x3dc1ff83c100c6 0x11cc03a85610862) (w 0x9c3f487f90f32 0xdfc1c087c50e1e 0x1f4c4028297114e 0x22c4016897c804f)))))) (q (q (q (q (q (w 0x1d438780630646 0x201401387f3031a 0xdfc1c087c50562 0x9e3e980230096) (w 0x9c03f873700a5 0x8c158804b0702 0x1f4c033857500d2 0x23f2011c779082a)) (q (w 0x261a013c2a108ea 0x8bc3bb81af097a 0xf2412c80fd0182 0xff4401801f112a) (w 0xb63bc816d052e 0x2be4369803b1161 0x160c38786b90cca 0x1bc40c3822f0eee))) (q (q (w 0x1de40b6802d040a 0x9a43d9802303ee 0xa5c1fe88a7082a 0x1972016c7d3100a) (w 0xcb40688027033a 0x1b4c00386f10042 0x2c445880c101b2 0x1de43cc88030792)) (q (w 0xff420a82690f66 0x97201dc805052e 0x53201ec1b5007a 0x32c1fe807d05a2) (w 0x24c387803d0da6 0x1f1403880b90176 0xebc1dd83b3077e 0xa5c3d987f90f32)))) (q (q (q (w 0x532025c0d90ac2 0x21241fe807d02ba 0x8419680cb004e 0x2ec049803d0da6) (w 0x643e280710172 0x105413487b30e1e 0x3642b0829707fa 0x80c10286f10096)) (q (w 0x229c016803b03f2 0x1de401181f7100a 0x5740c140538fa6 0xcb406580271092) (w 0x18e2b083fd0042 0x11ec06781530fe5 0x5bc2798111086e 0x199401b857b095e))) (q (q (w 0x1adc35c881f11ee 0x9419085830d6a 0xbfc02b822f0eee 0x6d401e833704ae) (w 0x65c18080630da6 0x14c38780190f8a 0x80c37880d90096 0x14cc2b0820503f2)) (q (w 0xff414b802d0076 0x1de43cc8805114e 0x9a43d9802303ee 0x882012c4150fa6) (w 0x7dc3bc88030132 0x20a012c0250046 0x1de4012802d840a 0x225402c40258046))))) (q (q (q (q (w 0xde3e9801f1006 0x225440283fd0099 0x943e9801f006e 0x1943bc88030442) (w 0x88444a883b022a 0x1de43e98803003e 0x94158802303ee 0x8e3bc8023005a)) (q (w 0x201401182470e1d 0x3ac0d386d2804b 0x200c0fb865d07ce 0x1c3c151800103e2) (w 0x514150801b0f8a 0x20141fe80230492 0x10543e982690f66 0x1b4a016c0250de2))) (q (q (w 0x22c4075802b030a 0xb43f981430cba 0xff40118249028a 0x1f4c13487b3100a) (w 0xcb4013402d882a 0x79c01640218042 0x1ec0e440278046 0x1f1441d83e700e2)) (q (w 0x91c06a88030de2 0x1f4c38780cd0546 0x9c15888050046 0x200c0fb814a804f) (w 0x1bc438782a30002 0xdfc1c087c5004a 0x8c3e98805004e 0x96006819a8003)))) (q (q (q (w 0x34c1e0844710cd 0x298c04087e8804f 0x2824207402d8b2e 0xb407481a109aa) (w 0x1f140138803112a 0x1fcc54282a10122 0x9a43d9800101da 0x1c3c1ff80d3082a)) (q (w 0xb63e98023004a 0x2f40ee892702a1 0x3a401a84d714c6 0x15ac58282a912f6) (w 0x79c0164035947e 0x9453d402d8046 0xa84011841504d2 0x1ecc00080ed0fe6))) (q (q (w 0xde3e9870f07fe 0x4bc45880391309 0xdc36980d70892 0x1fcc38782a107fe) (w 0x8c012800101da 0x10543e982690f66 0x8c0f3802d0de2 0xb4066870e805b)) (q (w 0x4ec458402d8046 0x401980ed0026 0x684074402d805a 0xd40f980ab1412) (w 0xc201bc355112a 0xa34014830d01fe 0xa61a18391038a 0xb601181e70059))))))) (q (q (q (q (q (q (w 0x3b454282e30e1d 0xe041a580250002 0xb43e2801f0776 0x8c0f380230fa6) (w 0x1f1400c870e8003 0x6600087df0282 0x46c00380450c9d 0x183c12681931162)) (q (w 0x8cc20387f3031e 0xdc024880502aa 0x1f4c3fc8799001a 0x38c36980c10e1e) (w 0x46406d86f103fa 0x1de400087df071a 0x11a003c7b30032 0x1aec1e381930262))) (q (q (w 0x18420381d307b6 0x67c2d6400d8466 0x3ec09a81e31566 0x2014266862d016a) (w 0x14cc4588291001a 0x1bc40fe80071006 0x30407180db0da6 0x1f4c3fc87990232)) (q (w 0xe343d980190ef2 0x40400087df0e1e 0x133405a862c800f 0x41c082803f029e) (w 0x13c04887e90de2 0x1a6c40280ed0fe6 0x43ef88b10e1e 0x7c1a580190ef2)))) (q (q (q (w 0x1ecc00387c50706 0x71a003c1010fa6 0x4840f188051566 0x543e2808f021a) (w 0x3943bc88b1051a 0x27a409f86f10e1e 0xd04019801302d2 0x1f7c3e98007072e)) (q (w 0x43ef80170002 0x1e02887728003 0xa006c39b0205 0x5240004003867e) (w 0x422009c0010246 0x4c0f3800115da 0x661c783a48027 0xfec46489690119))) (q (q (w 0xe7c31c863f07ea 0x1c1508471129a 0xeec1a582650272 0x25cc0034023803e) (w 0xff401140078002 0x4e40038437073e 0x7400f83bb0002 0x25cc00040078026)) (q (w 0x197c177870a8047 0x1f9413d8373005b 0x41dd813d0046 0x7c00381ff0b72) (w 0x1c22011c01d0026 0xa8434f800112e6 0x1c2dc80230aa6 0x4c1a5801f0776))))) (q (q (q (q (w 0x19dc0214031803a 0xdcc1fa83fb0962 0xc413d839f02ea 0x7fc01182a10036) (w 0xd2c13280070b72 0x4c00e801f0776 0x1c061817a800f 0x1c0bd80170002)) (q (w 0x1c0ef83a4800f 0x3421c401b8002 0xeec003834b027a 0x2bc00d801f0b72) (w 0x79c000801d0026 0x1e00082270036 0x422006c01702f5 0x4e1c283810032))) (q (q (w 0x7400380c30082 0x4c00040198002 0x640068007003a 0x17fc4788006801b) (w 0x600681e70002 0x4ca003c11d03c9 0x40ed400d87c6 0x6600081d88027)) (q (w 0xf0a00dc001076d 0x40de40238002 0xce000888e8063 0xf2a01bc0010419) (w 0x41e640398002 0xf600083d68077 0xf7201fc001014d 0x414a40418002)))) (q (q (q (w 0x11600083de8087 0x1062023c00107d9 0x406f40498002 0x136000832a8097) (w 0x2a2028c001084d 0x410840538002 0x16600082ce80af 0xf3a031c00105ad)) (q (w 0x419240658002 0x1a6000807680cf 0x1e2017c001005d 0x404d406d8002) (w 0x176000805c80e3 0x1203ac00102ad 0x409340058002 0x1ce000807280ef))) (q (q (w 0x56203cc0010109 0x1b400440018002 0x1ee11387b280db 0x2203ec12b0fa5) (w 0xcdc001404d809a 0xcdc038400380aa 0x7dc036801880ab 0xc42b0801b1282)) (q (w 0x9ec23880668033 0x1b9c37286ef0cbe 0x1341c5811f083a 0xee2ff803a80db) (w 0x1f14000c0010011 0x29e2038c01d003e 0x1f141a583bb0702 0xa5c1fe85510002)))))) (q (q (q (q (q (w 0x740388779000a 0x16c0a4812280e3 0xa84013407f80e2 0x1343f286ed0f56) (w 0x2060a48070804f 0x1400c806d004d 0x4f41fe8551131e 0xeec1c585b30ac2)) (q (w 0x6602681230702 0x15641cf839b0749 0xeec00c87730272 0x13400d83fd0246) (w 0x20400e85ff0033 0x5ca013c07100fe 0x342c480e70346 0xd9c0228267022e))) (q (q (w 0x144018837f04d2 0x2c00a80770082 0x1a540e2405180c6 0x1a5401e40498092) (w 0x62c0fd403d86ce 0x68c01880590006 0xc02a800c8007 0x11540108ae30da6)) (q (w 0x1ecc03b80410fd2 0x1ac1af4003809a 0x1fcc4d0870f0112 0x1243d9803d0006) (w 0x54007800b00a2 0x18c01f8041021e 0xcc018800500ee 0xff42a880ef0ef2)))) (q (q (q (w 0x7c0238297004e 0x7c3e2804d003a 0x2cc0174003803a 0xfc087800b8376) (w 0x8c018807700c6 0x3602683550066 0xf0410081d30e1d 0x1fa4297800d0de2)) (q (w 0x13400e837f04d2 0x16404480b6801b 0x5400783af06ce 0xfc051810f0626) (w 0x1bc4018800500c6 0x1fa42978033023e 0x158400e83fd001a 0x1de4026802306aa))) (q (q (w 0x1c3a006c003004e 0x1f141dd8381018a 0x1de42b0801d0aa2 0x43a001c003001a) (w 0x1cd4077400d807e 0xe3c001400f8006 0x1c041d78128802b 0xc403180a30022)) (q (w 0xe143d580690a5e 0x16cc1aa801b06fe 0x278c01e4011809a 0xe4c034800500c6) (w 0xff42a880150022 0x3c2d98003003a 0xd24249802e8023 0xe401f82fb021e))))) (q (q (q (q (w 0x13403280310036 0x540608044802b 0x1dac1c280310012 0x15441c98069071e) (w 0x442d9801b07fa 0xc013801d001e 0x3e02d81228013 0xc52008c3810245)) (q (w 0x3c0088123000a 0x3e0048003003a 0xe7c1d284990031 0x1db40c887750ef6) (w 0x2400787730096 0x741fe8003027a 0xe0bd805d009a 0x1743bc400984f2))) (q (q (w 0x23dc33a807a801f 0x18437886b702d2 0xc3878407021a 0x7c02e87790aa2) (w 0x3400940098012 0x5c000400d809a 0x243e240118006 0xc00b803b0022)) (q (w 0xc412280068007 0x69414484cc800f 0x5ec001802b100a 0x43e283810013) (w 0x2aa2008c7d31162 0x2a1400880090b72 0x1bc41e2870f0696 0x1c4588073006e)))) (q (q (q (w 0x43e287d3003e 0x1e0018455100a 0x1fa4003804f0f65 0x13400087c50fa6) (w 0x201407687f28003 0x601d80030002 0x292003c0031009 0x1c3bc818100f2)) (q (w 0xbd2000c03b0002 0x77c3d240038006 0x20ec02b40098f8a 0x2e1c8800a8023) (w 0x114005802901cd 0x7cc41d87b3006a 0x1a403b800d007e 0x24018802300ba))) (q (q (w 0x5c00880010006 0xdc37840098002 0x22c3f983c106b6 0x741c283ff03f6) (w 0x7cc07785b90a5e 0x7dc021817b0fd2 0x1dc57681650e1e 0x134002803100c6)) (q (w 0x3a001c0030012 0x5c0d8800315da 0x261aa80038002 0x7dc54280751495) (w 0x2fc0458a79053a 0xd2c1c087e90a6a 0x1bc02f801f0776 0x1c3c026800307fe)))))))) (q (q (q (w 0x1f4c3d98779000a 0x1f4c01280070fbe 0x1c3a002c7df0ef2 0xeec42f865f05de) (w 0x14d43e9801f036e 0x143f4827b0ef2 0x1602680030fbe 0x142dc805301dd)) (q (w 0x5c00387790fbe 0x1e0ef80058002 0xd2c1c086530f55 0x2e001804d0aa6) (w 0xeec00583270455 0xe041a585530b72 0x1c02d801d02f6 0xb2005c0010006))) (q (q (w 0xe0413d847700ce 0x1eb43f281950b72 0x1c00587db00fa 0x1402d8575027a) (w 0x13400080090006 0xc9c0ef876a800f 0x1dcc02d85750312 0x1dbc002813d0eea)) (w 0x1340008003000e 0x2e8001002e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h60 h75 h76 h81 h91 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4161,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1516,Z2392,Z3564⟩,⟨(R u76 (R u75 Z592 75) 76),Z1729,Z2677,Z3797⟩,⟨Z923,Z1958,(R u57 Z2919 57),(R Z3969 u79 79)⟩,⟨(R u85 Z1157 85),Z2224,Z3183,Z4080⟩⟩,⟨⟨Z160,Z1544,Z2460,Z3654⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1773,Z2697,Z3868⟩,⟨(R u91 Z971 91),(R u101 Z2000 101),(R u121 Z2940 121),(R Z3997 u107 107)⟩,⟨(R u120 Z1217 120),(R u37 Z2285 37),Z3235,Z4101⟩⟩,⟨⟨(R Z298 u69 69),Z1588,Z2580,Z3713⟩,⟨Z777,Z1855,Z2797,Z3898⟩,⟨(R Z1040 u92 92),(R u120 Z2054 120),(R u121 Z2976 121),Z4026⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2345,Z3322,Z4118⟩⟩,⟨⟨Z465,(R (R Z1658 u92 92) u128 128),Z2630,Z3760⟩,⟨(R u76 Z820 76),(R u101 Z1901 101),(R u120 Z2888 120),Z3947⟩,⟨(R u85 Z1104 85),Z2143,(R u57 Z3106 57),Z4045⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2371,Z3458,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1529,Z2411,Z3570⟩,⟨(R u76 (R u75 Z598 75) 76),Z1751,Z2682,Z3820⟩,⟨Z927,(R u37 Z1969 37),(R u57 Z2923 57),(R Z3973 u79 79)⟩,⟨(R u85 Z1168 85),Z2260,Z3204,(R Z4084 u107 107)⟩⟩,⟨⟨Z180,Z1548,(R Z2484 u128 128),Z3663⟩,⟨Z680,Z1785,(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨(R u28 Z991 28),Z2022,(R u121 Z2944 121),Z4006⟩,⟨(R u120 Z1221 120),(R u101 Z2311 101),(R (R Z3258 u123 123) u128 128),Z4105⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z1606,Z2588,Z3719⟩,⟨Z785,Z1868,Z2824,Z3907⟩,⟨(R u85 Z1062 85),Z2064,(R u121 Z2980 121),(R Z4031 u60 60)⟩,⟨Z1296,Z2353,Z3331,Z4123⟩⟩,⟨⟨Z478,(R u37 (R u1 Z1677 1) 37),(R Z2644 u123 123),Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R u120 Z2897 120),(R Z3951 u107 107)⟩,⟨(R u85 Z1109 85),Z2166,(R u57 Z3118 57),Z4066⟩,⟨(R u21 Z1449 21),Z2375,Z3467,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1536,(R (R Z2433 u79 79) u107 107),Z3615⟩,⟨(R (R u76 Z617 76) u92 92),Z1756,(R u120 Z2686 120),Z3825⟩,⟨(R Z933 u81 81),(R u101 Z1985 101),(R u57 Z2927 57),(R Z3979 u79 79)⟩,⟨Z1182,(R u76 Z2264 76),(R Z3208 u128 128),Z4088⟩⟩,⟨⟨(R u76 Z185 76),Z1557,(R u57 Z2490 57),Z3670⟩,⟨Z700,Z1818,Z2770,Z3880⟩,⟨(R u28 Z1003 28),(R Z2034 u56 56),(R u57 Z2952 57),Z4017⟩,⟨(R u120 Z1226 120),Z2330,(R Z3263 u123 123),Z4109⟩⟩,⟨⟨Z379,Z1635,Z2592,Z3733⟩,⟨Z792,(R u101 Z1889 101),(R u120 Z2838 120),Z3913⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 Z2096 121),(R u57 Z3011 57),Z4036⟩,⟨Z1313,Z2361,Z3341,(R Z4128 u107 107)⟩⟩,⟨⟨(R u76 Z498 76),(R u101 (R u65 Z1703 65) 101),Z2650,Z3780⟩,⟨Z883,(R u37 Z1914 37),(R (R u120 Z2907 120) u128 128),(R Z3958 u60 60)⟩,⟨Z1129,Z2175,(R u121 Z3143 121),Z4070⟩,⟨(R u85 Z1481 85),Z2380,Z3519,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1540,Z2456,Z3619⟩,⟨Z622,Z1761,(R u120 Z2690 120),Z3840⟩,⟨Z946,(R u101 Z1995 101),(R u121 Z2932 121),Z3987⟩,⟨Z1213,(R u76 Z2268 76),Z3219,(R Z4097 u60 60)⟩⟩,⟨⟨Z284,(R u91 Z1580 91),Z2562,Z3707⟩,⟨Z720,Z1842,(R u120 Z2790 120),Z3885⟩,⟨Z1031,Z2048,(R u57 Z2956 57),Z4022⟩,⟨(R u57 Z1242 57),Z2340,Z3280,(R Z4114 u107 107)⟩⟩,⟨⟨Z404,(R (R Z1654 u92 92) u128 128),Z2616,Z3746⟩,⟨(R u76 Z815 76),(R u101 Z1894 101),(R u120 Z2842 120),Z3941⟩,⟨(R u21 Z1080 21),Z2139,(R (R Z3102 u92 92) u123 123),(R Z4040 u107 107)⟩,⟨(R Z1337 u92 92),Z2367,Z3445,Z4133⟩⟩,⟨⟨Z502,Z1724,(R (R Z2673 u56 56) u60 60),Z3787⟩,⟨Z903,(R u101 Z1934 101),(R (R u120 Z2911 120) u128 128),(R Z3963 u79 79)⟩,⟨(R u21 Z1142 21),(R Z2194 u11 11),Z3172,(R Z4076 u60 60)⟩,⟨Z1507,Z2386,Z3525,(R Z4156 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4165 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1518,Z2394,Z3566⟩,⟨(R u76 (R u75 Z593 75) 76),Z1731,(R u120 Z2678 120),Z3810⟩,⟨Z924,(R u37 Z1959 37),(R u57 Z2920 57),(R Z3970 u79 79)⟩,⟨(R u85 Z1159 85),Z2225,Z3184,Z4081⟩⟩,⟨⟨(R Z162 u12 12),Z1545,Z2461,Z3656⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1774,(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨(R u91 Z980 91),Z2011,(R u121 Z2941 121),Z3999⟩,⟨(R u120 Z1218 120),Z2299,Z3236,Z4102⟩⟩,⟨⟨Z305,(R u91 Z1592 91),Z2583,Z3715⟩,⟨Z779,Z1865,Z2804,Z3900⟩,⟨(R Z1041 u92 92),(R u120 Z2056 120),(R u121 Z2977 121),Z4027⟩,⟨Z1288,Z2347,Z3325,Z4119⟩⟩,⟨⟨Z466,Z1659,Z2639,Z3761⟩,⟨(R u76 Z821 76),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120),Z3948⟩,⟨(R u85 Z1106 85),Z2161,(R u57 Z3111 57),(R Z4047 u60 60)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2372,Z3460,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1530,Z2416,Z3591⟩,⟨(R u76 (R u75 Z600 75) 76),Z1752,Z2683,Z3821⟩,⟨Z929,(R u37 Z1970 37),(R u57 Z2924 57),(R Z3974 u79 79)⟩,⟨(R u85 Z1169 85),Z2261,(R Z3205 u128 128),Z4085⟩⟩,⟨⟨(R u76 Z181 76),Z1550,(R Z2485 u128 128),Z3665⟩,⟨Z694,Z1797,(R u101 (R u85 Z2745 85) 101),Z3877⟩,⟨Z992,Z2026,(R (R u121 Z2945 121) u123 123),(R Z4011 u60 60)⟩,⟨Z1222,(R u101 Z2317 101),(R (R Z3259 u123 123) u128 128),Z4106⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1609,Z2589,Z3721⟩,⟨Z786,Z1869,(R Z2829 u56 56),(R Z3908 u107 107)⟩,⟨(R u85 Z1064 85),(R u57 Z2067 57),(R u121 Z2981 121),Z4032⟩,⟨(R u28 Z1300 28),Z2354,Z3333,(R Z4124 u107 107)⟩⟩,⟨⟨Z479,(R u37 (R u1 Z1678 1) 37),(R Z2645 u123 123),Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),(R u120 Z2898 120),Z3952⟩,⟨(R u85 Z1110 85),Z2167,(R u121 Z3132 121),Z4067⟩,⟨Z1470,Z2376,Z3505,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1537,(R (R Z2434 u79 79) u107 107),Z3616⟩,⟨Z618,Z1758,Z2687,Z3830⟩,⟨(R Z934 u81 81),(R u101 Z1986 101),(R u57 Z2928 57),(R Z3980 u79 79)⟩,⟨Z1196,(R u76 Z2265 76),Z3209,Z4089⟩⟩,⟨⟨(R u76 Z187 76),Z1563,(R u121 Z2516 121),Z3672⟩,⟨Z713,Z1819,Z2771,Z3881⟩,⟨Z1012,(R u120 Z2043 120),(R u57 Z2953 57),Z4019⟩,⟨(R u120 Z1227 120),Z2332,Z3267,(R Z4111 u60 60)⟩⟩,⟨⟨Z400,Z1640,Z2593,Z3737⟩,⟨Z793,(R u101 Z1890 101),(R u120 Z2839 120),(R Z3915 u60 60)⟩,⟨Z1076,(R (R Z2112 u73 73) u107 107),(R u57 Z3013 57),Z4037⟩,⟨Z1332,Z2362,Z3351,(R (R Z4130 u60 60) u107 107)⟩⟩,⟨⟨(R u76 Z499 76),(R u101 (R u65 Z1704 65) 101),Z2651,Z3782⟩,⟨Z897,Z1931,(R u120 Z2908 120),Z3959⟩,⟨(R u21 Z1130 21),Z2191,(R u121 Z3144 121),Z4071⟩,⟨(R u85 Z1482 85),Z2382,Z3521,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1541,Z2457,Z3620⟩,⟨Z630,Z1763,(R u120 Z2691 120),Z3854⟩,⟨(R Z957 u27 27),(R u101 Z1996 101),(R u121 Z2933 121),Z3990⟩,⟨Z1214,(R u76 Z2269 76),Z3232,(R Z4098 u60 60)⟩⟩,⟨⟨Z285,Z1583,Z2563,Z3708⟩,⟨Z723,Z1843,(R u120 Z2793 120),Z3886⟩,⟨(R Z1036 u92 92),(R u120 Z2049 120),(R u121 Z2973 121),Z4023⟩,⟨(R u57 Z1245 57),Z2341,Z3317,Z4115⟩⟩,⟨⟨Z405,(R (R Z1655 u92 92) u128 128),Z2618,Z3756⟩,⟨(R u76 Z816 76),(R u101 Z1895 101),Z2850,Z3943⟩,⟨(R u21 Z1082 21),Z2140,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4041⟩,⟨(R Z1338 u92 92),Z2368,Z3446,Z4134⟩⟩,⟨⟨Z503,Z1726,(R u120 Z2674 120),Z3789⟩,⟨Z920,(R u101 Z1936 101),(R u57 Z2914 57),(R Z3964 u79 79)⟩,⟨(R u21 Z1144 21),(R Z2195 u11 11),Z3179,Z4077⟩,⟨Z1511,Z2387,Z3546,(R Z4157 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R Z4166 u60 60),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,Z1519,Z2400,Z3568⟩,⟨(R u76 (R u75 Z595 75) 76),Z1749,(R u120 Z2679 120),Z3811⟩,⟨Z925,(R u37 Z1961 37),(R u57 Z2921 57),(R (R Z3971 u79 79) u107 107)⟩,⟨(R u85 Z1166 85),Z2228,Z3193,Z4082⟩⟩,⟨⟨(R u76 Z178 76),Z1546,Z2470,Z3658⟩,⟨Z671,Z1775,(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨(R (R Z985 u67 67) u81 81),Z2016,(R u121 Z2942 121),Z4001⟩,⟨Z1219,(R u101 Z2304 101),Z3237,Z4103⟩⟩,⟨⟨Z308,(R u91 Z1597 91),Z2586,Z3716⟩,⟨Z780,Z1866,Z2806,Z3901⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2057 120),(R u121 Z2978 121),Z4028⟩,⟨(R u28 Z1290 28),Z2348,Z3327,(R Z4121 u60 60)⟩⟩,⟨⟨Z469,(R u37 (R u1 Z1666 1) 37),(R Z2641 u123 123),Z3762⟩,⟨(R u76 Z822 76),(R u37 Z1906 37),(R u120 Z2892 120),Z3949⟩,⟨(R u85 Z1107 85),Z2164,(R u57 Z3112 57),Z4048⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2373,Z3462,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1532,(R (R Z2430 u79 79) u107 107),Z3613⟩,⟨(R u76 Z602 76),Z1753,(R u120 Z2684 120),Z3822⟩,⟨(R Z930 u81 81),(R u37 Z1972 37),(R u57 Z2925 57),(R Z3976 u79 79)⟩,⟨(R u85 Z1170 85),(R u76 Z2262 76),(R Z3206 u128 128),Z4086⟩⟩,⟨⟨(R u76 Z182 76),Z1551,(R Z2486 u128 128),Z3666⟩,⟨Z695,(R (R Z1813 u67 67) u107 107),(R u101 (R u85 Z2746 85) 101),Z3878⟩,⟨(R u28 Z994 28),Z2029,Z2946,Z4013⟩,⟨(R u120 Z1223 120),Z2325,(R (R Z3260 u123 123) u128 128),Z4107⟩⟩,⟨⟨Z363,Z1630,Z2590,Z3722⟩,⟨Z787,Z1870,(R Z2830 u56 56),Z3909⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),(R u121 Z2982 121),Z4033⟩,⟨(R u28 Z1302 28),Z2356,Z3337,(R Z4125 u107 107)⟩⟩,⟨⟨(R u76 Z496 76),(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R u120 Z2901 120),Z3953⟩,⟨(R u85 Z1111 85),Z2168,(R u121 Z3137 121),Z4068⟩,⟨(R u85 Z1475 85),Z2377,Z3508,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1538,Z2435,Z3617⟩,⟨Z619,Z1759,Z2688,Z3833⟩,⟨Z936,(R u101 Z1987 101),(R u57 Z2929 57),Z3981⟩,⟨Z1199,Z2266,(R Z3210 u128 128),Z4090⟩⟩,⟨⟨Z261,Z1569,(R Z2537 u81 81),Z3689⟩,⟨Z718,Z1830,(R Z2776 u56 56),Z3882⟩,⟨Z1019,(R u120 Z2045 120),(R u57 Z2954 57),Z4020⟩,⟨(R u120 Z1228 120),Z2333,Z3268,Z4112⟩⟩,⟨⟨Z402,Z1646,Z2594,Z3739⟩,⟨Z797,(R u101 Z1891 101),(R u120 Z2840 120),Z3916⟩,⟨(R u21 Z1077 21),Z2117,(R (R (R Z3100 u92 92) u123 123) u128 128),Z4038⟩,⟨(R Z1335 u92 92),Z2365,Z3392,(R Z4131 u107 107)⟩⟩,⟨⟨(R u76 Z500 76),Z1712,Z2657,Z3784⟩,⟨Z898,(R u101 Z1932 101),(R (R u120 Z2909 120) u128 128),Z3960⟩,⟨(R u21 Z1133 21),(R Z2192 u11 11),Z3158,Z4072⟩,⟨Z1496,Z2383,Z3522,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1542,Z2458,Z3652⟩,⟨(R Z643 u5 5),Z1765,(R u120 Z2692 120),Z3861⟩,⟨(R u91 Z967 91),(R u101 Z1997 101),(R u121 Z2934 121),Z3993⟩,⟨(R u120 Z1215 120),(R Z2270 u107 107),Z3233,Z4099⟩⟩,⟨⟨Z287,(R u91 Z1584 91),Z2565,Z3710⟩,⟨(R Z747 u11 11),Z1844,(R u120 Z2794 120),Z3896⟩,⟨(R Z1037 u92 92),(R u120 Z2051 120),(R u121 Z2974 121),(R Z4024 u107 107)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2342,Z3318,Z4116⟩⟩,⟨⟨(R u1 Z411 1),(R Z1656 u128 128),Z2619,Z3758⟩,⟨Z817,(R u101 Z1896 101),Z2858,Z3944⟩,⟨(R u21 Z1083 21),Z2141,(R (R Z3104 u92 92) u128 128),Z4042⟩,⟨(R Z1340 u92 92),Z2369,Z3449,Z4136⟩⟩,⟨⟨Z504,Z1727,Z2675,Z3791⟩,⟨Z921,(R u101 Z1937 101),(R u57 Z2915 57),(R Z3966 u79 79)⟩,⟨(R u21 Z1145 21),(R Z2196 u11 11),Z3180,Z4078⟩,⟨Z1512,Z2388,Z3547,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,Z1527,Z2401,Z3569⟩,⟨(R u76 (R u75 Z596 75) 76),Z1750,(R u120 Z2680 120),Z3816⟩,⟨Z926,(R u37 Z1962 37),(R u57 Z2922 57),(R Z3972 u79 79)⟩,⟨(R u85 Z1167 85),Z2234,Z3203,(R Z4083 u107 107)⟩⟩,⟨⟨Z179,Z1547,(R Z2482 u128 128),Z3661⟩,⟨Z678,Z1782,(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨Z989,Z2020,(R u121 Z2943 121),Z4003⟩,⟨Z1220,(R u101 Z2307 101),Z3257,(R Z4104 u107 107)⟩⟩,⟨⟨Z309,(R Z1603 u79 79),Z2587,Z3718⟩,⟨Z781,Z1867,Z2823,Z3905⟩,⟨(R u85 Z1060 85),Z2059,(R u121 Z2979 121),Z4029⟩,⟨(R u28 Z1291 28),Z2349,Z3328,Z4122⟩⟩,⟨⟨Z476,(R u37 (R u1 Z1672 1) 37),(R Z2642 u123 123),Z3763⟩,⟨(R Z827 u79 79),(R u37 Z1907 37),(R u120 Z2895 120),Z3950⟩,⟨(R u85 Z1108 85),Z2165,(R u57 Z3117 57),Z4049⟩,⟨(R u28 Z1405 28),Z2374,Z3463,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1533,(R (R Z2431 u79 79) u107 107),Z3614⟩,⟨(R u76 Z604 76),Z1754,(R u120 Z2685 120),Z3823⟩,⟨(R Z932 u81 81),(R u37 Z1974 37),(R u57 Z2926 57),(R (R Z3978 u60 60) u79 79)⟩,⟨Z1180,Z2263,(R Z3207 u128 128),Z4087⟩⟩,⟨⟨(R u76 Z184 76),Z1553,(R Z2487 u128 128),Z3668⟩,⟨Z697,(R (R Z1817 u67 67) u107 107),Z2753,Z3879⟩,⟨(R u28 Z997 28),(R Z2032 u56 56),(R u57 Z2951 57),Z4015⟩,⟨Z1225,Z2329,(R (R Z3262 u123 123) u128 128),Z4108⟩⟩,⟨⟨Z378,Z1634,Z2591,Z3724⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),(R u120 Z2837 120),Z3911⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),(R u57 Z3010 57),Z4035⟩,⟨Z1305,Z2358,Z3339,(R Z4126 u107 107)⟩⟩,⟨⟨(R u76 Z497 76),(R u101 (R u65 Z1698 65) 101),Z2647,Z3778⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),(R (R u120 Z2906 120) u128 128),Z3954⟩,⟨Z1128,Z2169,(R u121 Z3138 121),(R Z4069 u107 107)⟩,⟨(R u85 Z1478 85),Z2379,Z3510,Z4148⟩⟩⟩,⟨⟨⟨Z87,Z1539,Z2441,Z3618⟩,⟨Z621,Z1760,Z2689,Z3835⟩,⟨Z943,(R u101 Z1988 101),(R u121 Z2931 121),Z3983⟩,⟨(R Z1205 u56 56),(R u76 Z2267 76),Z3211,Z4094⟩⟩,⟨⟨Z262,Z1573,Z2541,Z3690⟩,⟨Z719,Z1839,(R Z2777 u56 56),Z3883⟩,⟨Z1022,(R u120 Z2047 120),(R u57 Z2955 57),Z4021⟩,⟨Z1229,Z2339,Z3274,Z4113⟩⟩,⟨⟨Z403,(R Z1653 u92 92),Z2615,Z3742⟩,⟨(R u76 Z814 76),(R u101 Z1892 101),(R u120 Z2841 120),(R Z3940 u79 79)⟩,⟨(R u21 Z1079 21),Z2138,(R (R (R Z3101 u92 92) u123 123) u128 128),Z4039⟩,⟨(R Z1336 u92 92),Z2366,Z3395,(R Z4132 u107 107)⟩⟩,⟨⟨(R u76 Z501 76),Z1723,Z2663,Z3786⟩,⟨Z901,(R u101 Z1933 101),(R (R u120 Z2910 120) u128 128),(R Z3961 u79 79)⟩,⟨(R u21 Z1140 21),(R Z2193 u11 11),Z3166,Z4074⟩,⟨Z1500,Z2385,Z3524,Z4153⟩⟩⟩,⟨⟨⟨Z141,Z1543,Z2459,Z3653⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1770,Z2693,Z3866⟩,⟨Z969,(R u101 Z1998 101),(R u121 Z2939 121),Z3995⟩,⟨Z1216,Z2276,Z3234,Z4100⟩⟩,⟨⟨Z291,(R u91 Z1586 91),Z2567,Z3712⟩,⟨(R Z749 u11 11),Z1853,(R u120 Z2795 120),(R Z3897 u79 79)⟩,⟨(R Z1039 u92 92),(R u120 Z2053 120),(R u121 Z2975 121),Z4025⟩,⟨(R u121 Z1268 121),Z2343,Z3321,Z4117⟩⟩,⟨⟨Z459,(R (R Z1657 u92 92) u128 128),Z2627,Z3759⟩,⟨Z819,(R u101 Z1898 101),(R u120 Z2886 120),Z3946⟩,⟨(R u85 Z1103 85),Z2142,Z3105,Z4043⟩,⟨(R u91 (R u75 Z1379 75) 91),Z2370,Z3454,(R Z4138 u60 60)⟩⟩,⟨⟨Z505,Z1728,Z2676,Z3792⟩,⟨Z922,(R u101 Z1939 101),(R u57 Z2917 57),(R Z3968 u79 79)⟩,⟨(R u85 Z1156 85),Z2223,Z3181,Z4079⟩,⟨Z1513,Z2389,Z3563,Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
