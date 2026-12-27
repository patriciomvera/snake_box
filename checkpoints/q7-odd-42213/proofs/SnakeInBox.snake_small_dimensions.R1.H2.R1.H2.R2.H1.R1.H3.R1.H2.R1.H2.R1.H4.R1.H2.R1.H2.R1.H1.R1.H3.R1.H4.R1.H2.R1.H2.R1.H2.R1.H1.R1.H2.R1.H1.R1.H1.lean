import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2677558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 57349) (lf 57349)) (node (lf 85837127663781805736230924) (lf 12080930868) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8254890043) (lf 136903762026697)) (node (node (lf 79790579942186610048679940) (lf 3522869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 15772074038) (lf 125905692598437) (lf 125905692598437)) (lf 581699) (lf 122610245099679)) (node (node (lf 936845489248239752) (lf 3490145) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 10994736881380318609442) (lf 126459138850916) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 12101532530700077006856) (lf 13282128667113555558440)) (node (node (lf 100615582834835) (lf 109960827043856) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 16040714383) (lf 1876181))) (node (node (node (lf 1409359877) (lf 3277083) (lf 1409359877) (lf 1409359877)) (node (lf 86441664369572614550798350) (lf 15302156388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570810925) (lf 8255135771)) (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540137479) (lf 13423370312) (lf 56628540137479) (lf 56628540137479)) (lf 117111747322053) (lf 123709958062288)) (node (node (lf 15944596496389) (lf 3457383) (lf 15944596496389) (lf 15944596496389)) (lf 3020201997) (lf 12175328519692063703106) (lf 16712016041)) (node (node (lf 7896026202252887867526) (lf 13087473688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 29140480991253) (lf 14027432081) (lf 68727732019261))) (node (node (node (lf 1105927) (lf 3326241) (lf 1105927) (lf 1105927)) (node (lf 35736342749201) (lf 117659019165736) (lf 35736342749201) (lf 35736342749201)) (lf 4362592311) (lf 68725718556749)) (node (node (lf 918828892453707908) (lf 3539273) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1384489) (lf 1015875) (lf 1384489) (lf 1384489)) (lf 56630687948871) (lf 1062977070777794724)) (node (node (lf 99516339626131) (lf 3539315) (lf 99516339626131) (lf 99516339626131)) (lf 1433647) (lf 6241755205) (lf 15906676909)) (node (node (lf 84122707067016) (lf 105563585773596) (lf 84122707067016) (lf 84122707067016)) (lf 11437260579666835947542) (lf 1531274456545771540) (lf 1024065))) (node (node (node (lf 11208417415) (lf 3522857) (lf 11208417415) (lf 11208417415)) (node (lf 811043) (lf 125356405981236) (lf 811043) (lf 811043)) (lf 864796144299327662) (lf 53332690001999)) (node (node (lf 44531361898505) (lf 3359063) (lf 44531361898505) (lf 44531361898505)) (node (lf 89464347826477860678565896) (lf 15772319828) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8486466157489704943750) (lf 130857454854342)) (node (node (lf 17044108140551) (lf 3359103) (lf 17044108140551) (lf 17044108140551)) (lf 12819226767) (lf 5436465223) (lf 130857723298000)) (node (node (lf 102814874558611) (lf 100066161770526) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 999917878962077846) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 1106053) (lf 1106053)) (node (lf 990878240020267148) (lf 12886237248) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819341499) (lf 123709622395033)) (node (node (lf 110510650499207) (lf 3473719) (lf 110510650499207) (lf 110510650499207)) (node (lf 99517413499013) (lf 13087801408) (lf 99517413499013) (lf 99517413499013)) (lf 1630403) (lf 1843297)) (node (node (lf 3422740499) (lf 3228003) (lf 3422740499) (lf 3422740499)) (node (lf 1925293) (lf 15301836900) (lf 1925293) (lf 1925293)) (lf 114912455598217) (lf 16712016103)) (node (node (lf 118208171548823) (lf 15771762704) (lf 118208171548823) (lf 118208171548823)) (lf 106114751733905) (lf 53331750412305) (lf 8121032761))) (node (node (node (lf 2483200005) (lf 3391773) (lf 2483200005) (lf 2483200005)) (node (lf 122608365592731) (lf 1925283) (lf 122608365592731) (lf 122608365592731)) (lf 106115557187765) (lf 14967070875)) (node (node (lf 1155085) (lf 3260741) (lf 1155085) (lf 1155085)) (node (lf 100617059377319) (lf 14362894422) (lf 100617059377319) (lf 100617059377319)) (lf 117111478853765) (lf 1876069)) (node (node (lf 46730922074117) (lf 3211625) (lf 46730922074117) (lf 46730922074117)) (lf 7315234829) (lf 1925325) (lf 1925227)) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (lf 11363464596172608782372) (lf 15101206673) (lf 68726792364093))) (node (node (node (lf 4764803079) (lf 3309861) (lf 4764803079) (lf 4764803079)) (node (lf 53328528777241) (lf 11275165736) (lf 53328528777241) (lf 53328528777241)) (lf 4228341791) (lf 105181121531399715726917660)) (node (node (lf 43432789811215) (lf 3260747) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339370061863) (lf 123158724870216) (lf 31339370061863) (lf 31339370061863)) (lf 98531217785703672605851654) (lf 57731273252903)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (lf 4228243495) (lf 7315496973) (lf 7449927759)) (node (node (lf 118757524668552) (lf 116558702215196) (lf 118757524668552) (lf 118757524668552)) (lf 105015642742935) (lf 121510330671253) (lf 8389599329))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 29140078370853) (lf 136351522422836) (lf 29140078370853) (lf 29140078370853)) (lf 35738221944865) (lf 6510338079)) (node (node (lf 44533509529617) (lf 3490135) (lf 44533509529617) (lf 44533509529617)) (node (lf 128104984289417) (lf 125358687682646) (lf 128104984289417) (lf 128104984289417)) (lf 40136939708425) (lf 130857387475110)) (node (node (lf 47830433718279) (lf 3473791) (lf 47830433718279) (lf 47830433718279)) (lf 1450033) (lf 7449731143) (lf 130857454665904)) (node (node (lf 981886983952629915) (lf 116558836432926) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542169) (lf 123709622509781) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 34636831121431) (lf 13423108168) (lf 34636831121431) (lf 34636831121431)) (lf 1548349) (lf 8265118743802991411352)) (node (node (lf 84122371432581) (lf 3359035) (lf 84122371432581) (lf 84122371432581)) (node (lf 8412526040113556504708) (lf 123158187999296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042054213) (lf 123710025212121)) (node (node (lf 84672462880915) (lf 3391845) (lf 84672462880915) (lf 84672462880915)) (node (lf 1532067) (lf 15436054630) (lf 1532067) (lf 1532067)) (lf 8560226109437932765320) (lf 136904835915945)) (node (node (lf 100615985488019) (lf 86871619387416) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 14027448521) (lf 1024123))) (node (node (node (lf 10000343173) (lf 3359007) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459918) (lf 1335420) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115557138589) (lf 68725718605909)) (node (node (lf 9887797121270329483268) (lf 3227975) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005875314855) (lf 15302418532) (lf 127005875314855) (lf 127005875314855)) (lf 8412634141899923931268) (lf 55531981545509)) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (lf 15906250925) (lf 1794243) (lf 1007723)) (node (node (lf 10330320810210796666888) (lf 15771828248) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464596172608667668) (lf 5704933395) (lf 909407))) (node (node (node (lf 79187223900077411688054791) (lf 3227943) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 53328528744465) (lf 100067638165556) (lf 53328528744465) (lf 53328528744465)) (lf 96111964126363120197550110) (lf 121510733455517)) (node (node (lf 96217938927759) (lf 3293521) (lf 96217938927759) (lf 96217938927759)) (node (lf 31338833158153) (lf 15772221512) (lf 31338833158153) (lf 31338833158153)) (lf 127008023060679) (lf 61029808136231)) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (lf 7449468943) (lf 14832738501) (lf 16040911055)) (node (node (lf 50029859676187) (lf 126454307012636) (lf 50029859676187) (lf 50029859676187)) (lf 12282282134) (lf 1540282755446358086) (lf 3187075))) (node (node (node (lf 40134925950983) (lf 3178801) (lf 40134925950983) (lf 40134925950983)) (node (lf 55528894308389) (lf 13087719478) (lf 55528894308389) (lf 55528894308389)) (lf 106115624304816) (lf 52232641437727)) (node (node (lf 82209907429036952849072136) (lf 3440987) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1044928033423917192) (lf 136353804124246) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 44535120437257) (lf 57731273498665)) (node (node (lf 47832446984211) (lf 85771570872336) (lf 47832446984211) (lf 47832446984211)) (lf 26941055115281) (lf 14966989007) (lf 1007667)) (node (node (lf 51129237069845) (lf 126454441230366) (lf 51129237069845) (lf 51129237069845)) (lf 35737953443865) (lf 136904298930391) (lf 3326217)))) (node (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 52228882915351) (lf 14362632278) (lf 52228882915351) (lf 52228882915351)) (lf 35738221977645) (lf 8255152219)) (node (node (lf 110512261111941) (lf 3309885) (lf 110512261111941) (lf 110512261111941)) (node (lf 30239321546759) (lf 15772155968) (lf 30239321546759) (lf 30239321546759)) (lf 55531042021381) (lf 1013431976714764496)) (node (node (lf 46730922074131) (lf 3539301) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 1925244) (lf 3288703013) (lf 3288703013)) (lf 647245) (lf 15638241449)) (node (node (lf 118209782210711) (lf 98966247473176) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 123709085556937) (lf 1007675))) (node (node (node (lf 11074117765) (lf 3522847) (lf 11074117765) (lf 11074117765)) (node (lf 53328528793629) (lf 11274838056) (lf 53328528793629) (lf 53328528793629)) (lf 1564735) (lf 68725987057749)) (node (node (lf 112710479126669) (lf 3408201) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875298439) (lf 1597547) (lf 127005875298439) (lf 127005875298439)) (lf 47834058006599) (lf 13134550210374361710628)) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12684992653) (lf 5436448837) (lf 68726792429645)) (node (node (lf 10330428900450345582600) (lf 10940022812) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1499191) (lf 1744981) (lf 7449862207))) (node (node (node (lf 13355786375) (lf 3408169) (lf 13355786375) (lf 13355786375)) (node (lf 87046201075363972785569808) (lf 109963242962996) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 106115691372703) (lf 995415378645057692)) (node (node (lf 927828394321764486) (lf 3424597) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 89464347826477860678582308) (lf 123159530176596) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127008023044231) (lf 13208364209916567142438)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 14832738445) (lf 16040960233)) (node (node (lf 10404369013426501148690) (lf 10469998620) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339772813337) (lf 12617996332616565440534) (lf 3260675))) (node (node (node (lf 22541666230281) (lf 3391797) (lf 22541666230281) (lf 22541666230281)) (node (lf 88255274378863047984037892) (lf 123157516910646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953567408) (lf 123710025195679)) (node (node (lf 936828446616682632) (lf 3342685) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 483373) (lf 15033262176) (lf 483373) (lf 483373)) (lf 12101424440460528091144) (lf 66527500738633)) (node (node (lf 84022336846697872777953286) (lf 98965710602256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702697) (lf 16040714439) (lf 1666398938913718322)) (node (node (lf 85837127537679366701088780) (lf 10604216350) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 94300641436780481776779288) (lf 136903762043033) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3358995) (lf 548869) (lf 548869)) (node (lf 103914386186389) (lf 12214255651) (lf 103914386186389) (lf 103914386186389)) (lf 4228341787) (lf 119311307448473)) (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517145063557) (lf 136351656640566) (lf 99517145063557) (lf 99517145063557)) (lf 680003) (lf 122609976598687)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 1433773) (lf 15301697636) (lf 1433773) (lf 1433773)) (lf 128107668906183) (lf 15638257893)) (node (node (lf 118207768879251) (lf 116557896908816) (lf 118207768879251) (lf 118207768879251)) (lf 11879686313) (lf 1712209) (lf 1876149))) (node (node (node (lf 2483101701) (lf 3293467) (lf 2483101701) (lf 2483101701)) (node (lf 86441664369572614550765582) (lf 15435874339) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570810909) (lf 104576584825608357357961242)) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88858040197222780681601030) (lf 14227767363) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125907840344261) (lf 123709823844560)) (node (node (lf 29139004497941) (lf 3506535) (lf 29139004497941) (lf 29139004497941)) (lf 7315234853) (lf 1695949) (lf 15638012073)) (node (node (lf 7896026205551489900678) (lf 109961363914776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33538930286629) (lf 15101206729) (lf 8389501021))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1006706695) (lf 1006706695)) (node (lf 53328528793617) (lf 123156577386536) (lf 53328528793617) (lf 53328528793617)) (lf 4362592287) (lf 51132995575837)) (node (node (lf 1171471) (lf 3162443) (lf 1171471) (lf 1171471)) (node (lf 31338833174565) (lf 1597564) (lf 31338833174565) (lf 31338833174565)) (lf 47834057990151) (lf 1892455)) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 3288719399) (lf 7315497029) (lf 15906480301)) (node (node (lf 972861642219094152) (lf 10469531676) (lf 972861642219094152) (lf 972861642219094152)) (lf 11437233557518980268054) (lf 1531270608053633044) (lf 991329))) (node (node (node (lf 13355901063) (lf 3162411) (lf 13355901063) (lf 13355901063)) (node (lf 1351843) (lf 126455917625396) (lf 1351843) (lf 1351843)) (lf 864796144299262110) (lf 6510338135)) (node (node (lf 44531361882121) (lf 3408215) (lf 44531361882121) (lf 44531361882121)) (node (lf 128104984289447) (lf 136353669906516) (lf 128104984289447) (lf 128104984289447)) (lf 1646665) (lf 130857454854310)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 6376005711) (lf 130857723297968)) (node (node (lf 120409073885339) (lf 105563719991326) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 122060287959190) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 1335363) (lf 990895282651873428) (lf 990895282651873428)) (lf 12685107355) (lf 136904298930329)) (node (node (lf 92919001325703) (lf 3506487) (lf 92919001325703) (lf 92919001325703)) (node (lf 125906229436549) (lf 109964048269376) (lf 125906229436549) (lf 125906229436549)) (lf 1613893) (lf 53332690051105)) (node (node (lf 82814444134824463330082835) (lf 3309923) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433763) (lf 15435915366) (lf 1433763) (lf 1433763)) (lf 119311039013001) (lf 15638257865)) (node (node (lf 100615582834823) (lf 136349106503696) (lf 100615582834823) (lf 100615582834823)) (lf 12953460905) (lf 53331750363153) (lf 206716307046456))) (node (node (node (lf 4630683653) (lf 3440925) (lf 4630683653) (lf 4630683653)) (node (lf 855771350710796430) (lf 16643981347) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115557187741) (lf 122060556427418)) (node (node (lf 15944059559941) (lf 3293509) (lf 15944059559941) (lf 15944059559941)) (node (lf 96218610196615) (lf 15033172035) (lf 96218610196615) (lf 96218610196615)) (lf 125907571875973) (lf 57731139264549)) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (lf 11879686309) (lf 1695939) (lf 893035)) (node (node (lf 18143619768329) (lf 125354526933016) (lf 18143619768329) (lf 18143619768329)) (lf 11363464596172608782356) (lf 8265082710607389065360) (lf 14020088513050138345532))) (node (node (node (lf 2617434119) (lf 3326245) (lf 2617434119) (lf 2617434119)) (node (lf 53328528777233) (lf 15771959336) (lf 53328528777233) (lf 53328528777233)) (lf 4228309039) (lf 105181121517887267174711324)) (node (node (lf 43433863536647) (lf 3293515) (lf 43433863536647) (lf 43433863536647)) (node (lf 31338833174537) (lf 125357748158536) (lf 31338833174537) (lf 31338833174537)) (lf 98531217821735768159698950) (lf 61029808365639)) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (lf 3154436111) (lf 14027432133) (lf 7449927727)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 990910679573102740) (lf 8389599297))) (node (node (node (lf 40133315338247) (lf 3309867) (lf 40133315338247) (lf 40133315338247)) (node (lf 24741763391493) (lf 12080611380) (lf 24741763391493) (lf 24741763391493)) (lf 4362477601) (lf 6376087639)) (node (node (lf 82209907356971112272592904) (lf 3539287) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 792726454291169416) (lf 126458199326806) (lf 792726454291169416) (lf 792726454291169416)) (lf 57729796874311) (lf 1908841)) (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 5302181903) (lf 129757943038128)) (node (node (lf 981886983952621714) (lf 117658348077086) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339638497305) (lf 136903762043093) (lf 3457287)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 52229017165847) (lf 14227767331) (lf 52229017165847) (lf 52229017165847)) (lf 35738222026805) (lf 9150562459341049888920)) (node (node (lf 110510650499205) (lf 3178813) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368103) (lf 125357211287616) (lf 1368103) (lf 1368103)) (lf 46734143692805) (lf 123710025212113)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (node (lf 1925307) (lf 16643981419) (lf 1925307) (lf 1925307)) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 118208171532435) (lf 10200834072) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 15101206735) (lf 8389615707))) (node (node (node (lf 11074084997) (lf 3408159) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552427150) (lf 98967321215016) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115557073053) (lf 51133398294557)) (node (node (lf 9887797121271134789636) (lf 3293511) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 127004935774343) (lf 15435874371) (lf 127004935774343) (lf 127004935774343)) (lf 8412670170696942895236) (lf 57731139018789)) (node (node (lf 46732801122309) (lf 3285391) (lf 46732801122309) (lf 46732801122309)) (lf 12684992677) (lf 1925339) (lf 1941739)) (node (node (lf 10330428900450345598996) (lf 136349643374616) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103915996881045) (lf 6107619411) (lf 909375))) (node (node (node (lf 9597689991) (lf 3309863) (lf 9597689991) (lf 9597689991)) (node (lf 53330676293657) (lf 105565196386356) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 123709890928845)) (node (node (lf 113810124972175) (lf 3342673) (lf 113810124972175) (lf 113810124972175)) (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (lf 118210990497927) (lf 13208364209916567371846)) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (lf 91277957943850287122137102) (lf 15906480325) (lf 16040911023)) (node (node (lf 10404368998033204142098) (lf 10469859356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 1540282755446358038) (lf 3195139))) (node (node (node (lf 22541666164741) (lf 3277107) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528088969221) (lf 109963377180726) (lf 55528088969221) (lf 55528088969221)) (lf 106115624304816) (lf 6376054815)) (node (node (lf 82209907429036952849055752) (lf 3178845) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1044931881915957384) (lf 14362312790) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 57729259970569) (lf 66527500755017)) (node (node (lf 47830836371463) (lf 86871082516496) (lf 47830836371463) (lf 47830836371463)) (lf 35737416572945) (lf 16040730831) (lf 811091)) (node (node (lf 51129237069837) (lf 10604077086) (lf 51129237069837) (lf 51129237069837)) (lf 66524816023593) (lf 123709622509721) (lf 3178765)))) (node (node (node (node (lf 873787397950718084) (lf 3522841) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 52231030431771) (lf 15033172003) (lf 52231030431771) (lf 52231030431771)) (lf 35738221977629) (lf 6241869851)) (node (node (lf 92919001391241) (lf 3162431) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628540153895) (lf 136352327729216) (lf 56628540153895) (lf 56628540153895)) (lf 97926090784102505085681668) (lf 1013431976714764496)) (node (node (lf 29139004465171) (lf 3359079) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094042157) (lf 16644014200) (lf 4094042157) (lf 4094042157)) (lf 745549) (lf 136904835899593)) (node (node (lf 118209782145159) (lf 100065759117336) (lf 118209782145159) (lf 118209782145159)) (lf 92484965266054652776169490) (lf 14027432137) (lf 8255135803))) (node (node (node (lf 13221601413) (lf 3178785) (lf 13221601413) (lf 13221601413)) (node (lf 18144022437905) (lf 13087604776) (lf 18144022437905) (lf 18144022437905)) (lf 35738356244535) (lf 53332555767837)) (node (node (lf 112711552868493) (lf 3424585) (lf 112711552868493) (lf 112711552868493)) (node (lf 6715398561535624495238) (lf 1925315) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630151028807) (lf 13134568224772871192612)) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (lf 15906349229) (lf 6241787981) (lf 68726792429613)) (node (node (lf 84122774184073) (lf 92369446043676) (lf 84122774184073) (lf 84122774184073)) (lf 30239992635415) (lf 51132995510293) (lf 1720442135247568958))) (node (node (node (lf 10134610055) (lf 3424553) (lf 10134610055) (lf 10134610055)) (node (lf 303139) (lf 116560312827956) (lf 303139) (lf 303139)) (lf 106115691307167) (lf 1826911)) (node (node (lf 927837190414786694) (lf 3473749) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 89464347790445215167578120) (lf 125358553464916) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7896134315035445444742) (lf 131407277777063)) (node (node (lf 17044108140563) (lf 3441021) (lf 17044108140563) (lf 17044108140563)) (lf 12819226791) (lf 15906480269) (lf 16040960177)) (node (node (lf 87421711769747) (lf 10940039198) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136309) (lf 119311441649815) (lf 3293443))) (node (node (node (lf 40133852274697) (lf 3424565) (lf 40133852274697) (lf 40133852274697)) (node (lf 88255274414894044026257412) (lf 125356540198966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953551024) (lf 123710025162959)) (node (node (lf 7674638247921714299016) (lf 3318163) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 483375) (lf 15772418144) (lf 483375) (lf 483375)) (lf 99135754491495030974873608) (lf 66527500738601)) (node (node (lf 84023517438318590189256710) (lf 100065222246416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783057) (lf 13893165199) (lf 2040037)) (node (node (lf 85837127663781805736280084) (lf 11274616867) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 123709622493385) (lf 3375377))))) (node (node (node (node (node (lf 155655) (lf 3391763) (lf 155655) (lf 155655)) (node (lf 121506572230805) (lf 12215148598) (lf 121506572230805) (lf 121506572230805)) (lf 8254873627) (lf 136903762026649)) (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 12214829110) (lf 125906229469349) (lf 125906229469349)) (lf 811075) (lf 1008928926708973774)) (node (node (lf 1543675923) (lf 3539297) (lf 1543675923) (lf 1543675923)) (node (lf 1417379) (lf 15772450916) (lf 1417379) (lf 1417379)) (lf 119310502125705) (lf 136904835916005)) (node (node (lf 87421443301511) (lf 117657408552976) (lf 87421443301511) (lf 87421443301511)) (lf 106114751766673) (lf 53331750412361) (lf 1745077))) (node (node (node (lf 4630585349) (lf 3326235) (lf 4630585349) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 15436374118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 68723570745373) (lf 14967087323)) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 14228676692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713432342661) (lf 6913040483)) (node (node (lf 46731190542357) (lf 3539303) (lf 46731190542357) (lf 46731190542357)) (lf 4094009357) (lf 1679555) (lf 136904835670185)) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339638464533) (lf 123709085524113) (lf 8389500989))) (node (node (node (lf 1543577607) (lf 3195173) (lf 1543577607) (lf 1543577607)) (node (lf 18143888220177) (lf 125355600674856) (lf 18143888220177) (lf 18143888220177)) (lf 34638576148511) (lf 68725718556701)) (node (node (lf 17043571204103) (lf 3195211) (lf 17043571204103) (lf 17043571204103)) (node (lf 22542605918217) (lf 116561655005256) (lf 22542605918217) (lf 22542605918217)) (lf 56630687883271) (lf 61029942616163)) (node (node (lf 86321931657349) (lf 3375481) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 5167947789) (lf 1067481769849749676)) (node (node (lf 118757524684948) (lf 13087506460) (lf 118757524684948) (lf 118757524684948)) (lf 11437260579666835849238) (lf 12544200348022960848916) (lf 991297))) (node (node (node (lf 13356032135) (lf 3195179) (lf 13356032135) (lf 13356032135)) (node (lf 1368227) (lf 12080472116) (lf 1368227) (lf 1368227)) (lf 860289795624386718) (lf 53332690001951)) (node (node (lf 44533509398541) (lf 3424599) (lf 44533509398541) (lf 44533509398541)) (node (lf 128104447402121) (lf 14228095060) (lf 128104447402121) (lf 128104447402121)) (lf 44535120453701) (lf 1071984270166769830)) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (lf 16040452239) (lf 7449747535) (lf 1071986469257216176)) (node (node (lf 120409073901723) (lf 13087522846) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 118761685827734) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (node (lf 990895282651824268) (lf 1597603) (lf 990895282651824268) (lf 990895282651824268)) (lf 12819325083) (lf 136903761928345)) (node (node (lf 110511187370119) (lf 3522871) (lf 110511187370119) (lf 110511187370119)) (node (lf 6641602578041397330052) (lf 116561118134336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412161093) (lf 6510223393)) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 1532079) (lf 15772467302) (lf 1532079) (lf 1532079)) (lf 8560262142083443769540) (lf 15638257833)) (node (node (lf 118207768879239) (lf 9664692240) (lf 118207768879239) (lf 118207768879239)) (lf 11879653521) (lf 12396644407632502292496) (lf 16712016089))) (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (node (lf 999886538786652302) (lf 16644333688) (lf 999886538786652302) (lf 999886538786652302)) (lf 103916399665309) (lf 1810525)) (node (node (lf 24740957921293) (lf 3342661) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005338443943) (lf 15033983072) (lf 127005338443943) (lf 127005338443943)) (lf 125908377247941) (lf 59930162520133)) (node (node (lf 29139004465157) (lf 3244397) (lf 29139004465157) (lf 29139004465157)) (lf 12685025453) (lf 1794255) (lf 909419)) (node (node (lf 31337759301641) (lf 126454038577176) (lf 31337759301641) (lf 31337759301641)) (lf 11363446580124630417428) (lf 5839167571) (lf 1007711))) (node (node (node (lf 4764917767) (lf 3162407) (lf 4764917767) (lf 4764917767)) (node (lf 53330676293661) (lf 136350717116456) (lf 53330676293661) (lf 53330676293661)) (lf 4228309023) (lf 123709890978005)) (node (node (lf 9961593105864873598982) (lf 3342667) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 57727112241161) (lf 126457259802696) (lf 57727112241161) (lf 57727112241161)) (lf 118211393167559) (lf 61029808365607)) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (lf 7449468967) (lf 14832771277) (lf 7449731119)) (node (node (lf 17044376608787) (lf 123155772080156) (lf 17044376608787) (lf 17044376608787)) (lf 12752183462) (lf 1761367) (lf 8389402689))) (node (node (node (lf 22541666164743) (lf 3326251) (lf 22541666164743) (lf 22541666164743)) (node (lf 55528357437477) (lf 105565330604086) (lf 55528357437477) (lf 55528357437477)) (lf 96716463925156082222497824) (lf 52232909938719)) (node (node (lf 82209907429028706310520840) (lf 3359067) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1044931881915957412) (lf 14362173526) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 57729259986953) (lf 66527500755045)) (node (node (lf 30238650327059) (lf 3539327) (lf 30238650327059) (lf 30238650327059)) (lf 26941189333009) (lf 7449862223) (lf 1007715)) (node (node (lf 1286173) (lf 123155906297886) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 119311441764505) (lf 3178761)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 17044242358287) (lf 14228414548) (lf 17044242358287) (lf 17044242358287)) (lf 33539064504349) (lf 1794139)) (node (node (lf 92919001325701) (lf 3244349) (lf 92919001325701) (lf 92919001325701)) (node (lf 30239724216359) (lf 126456722931776) (lf 30239724216359) (lf 30239724216359)) (lf 55530236715013) (lf 123710025179345)) (node (node (lf 15944596496403) (lf 3457381) (lf 15944596496403) (lf 15944596496403)) (node (lf 1053944579064430754) (lf 16644923512) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 8560262142083443769480) (lf 16712016101)) (node (node (lf 118209782145171) (lf 10939990040) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 123709085573265) (lf 8389615675))) (node (node (node (lf 13221568645) (lf 3440927) (lf 13221568645) (lf 13221568645)) (node (lf 18144022470681) (lf 100066832859176) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 68725718605853)) (node (node (lf 86321394720901) (lf 3342663) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005875364007) (lf 15436636262) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172895966150788) (lf 13134568226422340206660)) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11611185293) (lf 1053962173398220994) (lf 1958123)) (node (node (lf 10330428896601853558792) (lf 10201563160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12685058197) (lf 5839151123) (lf 778303))) (node (node (node (lf 10134560903) (lf 3326247) (lf 10134560903) (lf 10134560903)) (node (lf 87046201075363972919820312) (lf 12080144436) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 106115691405471) (lf 123709890928797)) (node (node (lf 96217938911367) (lf 3375445) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339370061833) (lf 13422788680) (lf 31339370061833) (lf 31339370061833)) (lf 127007083520135) (lf 13208364209916567371814)) (node (node (lf 117110136283269) (lf 3375485) (lf 117110136283269) (lf 117110136283269)) (lf 11879702695) (lf 13758931085) (lf 16040714415)) (node (node (lf 10404369013426501156891) (lf 15771861020) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953558581) (lf 1540278906820018198) (lf 3227907))) (node (node (node (lf 40133852209157) (lf 3309875) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894341157) (lf 116560447045686) (lf 55528894341157) (lf 55528894341157)) (lf 12953567420) (lf 6375989279)) (node (node (lf 97316511015049) (lf 3277149) (lf 97316511015049) (lf 97316511015049)) (node (lf 1044931881915941000) (lf 125359358771296) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 57729796874249) (lf 66527500754985)) (node (node (lf 47832447049751) (lf 10939924496) (lf 47832447049751) (lf 47832447049751)) (lf 11215908654132681342992) (lf 14027448463) (lf 811059)) (node (node (lf 51131384569883) (lf 15771877406) (lf 51131384569883) (lf 51131384569883)) (lf 66524816023577) (lf 136903762043081) (lf 3244301)))) (node (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 86441664234464075638292494) (lf 15033720928) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723839311925) (lf 6376087635)) (node (node (lf 110511187435657) (lf 3211583) (lf 110511187435657) (lf 110511187435657)) (node (lf 56627600613383) (lf 12885917760) (lf 56627600613383) (lf 56627600613383)) (lf 97926681079912863791333380) (lf 123709958095064)) (node (node (lf 46731190509587) (lf 3408231) (lf 46731190509587) (lf 46731190509587)) (lf 7315267629) (lf 745551) (lf 136904835899561)) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 15101206733) (lf 8389615709))) (node (node (node (lf 13221666949) (lf 3211553) (lf 13221666949) (lf 13221666949)) (node (lf 35736342749209) (lf 109962437656616) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211759) (lf 68725987057741)) (node (node (lf 112710479093893) (lf 3457353) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486285992611741450374) (lf 16643981379) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687899719) (lf 13134568226422339960868)) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (lf 15906218125) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 119307280507029) (lf 98966515908636) (lf 119307280507029) (lf 119307280507029)) (lf 34638307581975) (lf 1531274456545771588) (lf 1024121))) (node (node (node (lf 11208351879) (lf 3457321) (lf 11208351879) (lf 11208351879)) (node (lf 319523) (lf 117659824472116) (lf 319523) (lf 319523)) (lf 105015911309471) (lf 53332690034775)) (node (node (lf 927837191354310790) (lf 3490133) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 89464347826474012186542088) (lf 126458065109076) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8486430125394151096454) (lf 128108608413863)) (node (node (lf 30238247673875) (lf 3506557) (lf 30238247673875) (lf 30238247673875)) (lf 11745419407) (lf 8707854109071898083468) (lf 16040927409)) (node (node (lf 102815008792731) (lf 92369580261406) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558569) (lf 122609976533143) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 3473717) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517413531813) (lf 126456051843126) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 123710025162911)) (node (node (lf 936845489248256140) (lf 3375457) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 876591) (lf 136354475212896) (lf 876591) (lf 876591)) (lf 12101532526851584983048) (lf 57731139051561)) (node (node (lf 84023517546408279781031942) (lf 105562780467216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953460911) (lf 16040845519) (lf 2040021)) (node (node (lf 85837127663781805736280076) (lf 11275624488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4228358203) (lf 136904298930389) (lf 3440913))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 846763051944411276) (lf 12885426211) (lf 846763051944411276) (lf 846763051944411276)) (lf 94905178124558541550665754) (lf 136904298930377)) (node (node (lf 84122371432583) (lf 3424567) (lf 84122371432583) (lf 84122371432583)) (node (lf 125905424130181) (lf 12885450816) (lf 125905424130181) (lf 125905424130181)) (lf 1614019) (lf 1004422578034032798)) (node (node (lf 1812127763) (lf 3162467) (lf 1812127763) (lf 1812127763)) (node (lf 1532077) (lf 136354743648356) (lf 1532077) (lf 1532077)) (lf 128106595147913) (lf 128108608659625)) (node (node (lf 100615985504407) (lf 123154966773776) (lf 100615985504407) (lf 100615985504407)) (lf 12953460909) (lf 44535523123217) (lf 2039929))) (node (node (node (lf 4630618117) (lf 3375389) (lf 4630618117) (lf 4630618117)) (node (lf 105014032031895) (lf 1335403) (lf 105014032031895) (lf 105014032031895)) (lf 95509714830349899919622172) (lf 14832853147)) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811120685952352403462) (lf 14362001475) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377215173) (lf 106993846205060452603936802)) (node (node (lf 29138736029701) (lf 3178857) (lf 29138736029701) (lf 29138736029701)) (lf 7315365933) (lf 1794253) (lf 9150634525732254580904)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 14027399313) (lf 8389369917))) (node (node (node (lf 2617319431) (lf 3227941) (lf 2617319431) (lf 2617319431)) (node (lf 35736342732825) (lf 126455112319016) (lf 35736342732825) (lf 35736342732825)) (lf 4228341815) (lf 68725718491165)) (node (node (lf 25840603766799) (lf 3244363) (lf 25840603766799) (lf 25840603766799)) (node (lf 57727112241189) (lf 117661166649416) (lf 57727112241189) (lf 57727112241189)) (lf 98530627489893313900199942) (lf 57731273482279)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 7315628109) (lf 1957999)) (node (node (lf 118757524684936) (lf 109961632350236) (lf 118757524684936) (lf 118757524684936)) (lf 11437260579116744491030) (lf 1531274456545656852) (lf 794689))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351717) (lf 15772057652) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 6510338127)) (node (node (lf 44532435656713) (lf 3473751) (lf 44532435656713) (lf 44532435656713)) (node (lf 97318121808009) (lf 123159664394326) (lf 97318121808009) (lf 97318121808009)) (lf 57729259987013) (lf 127558852591782)) (node (node (lf 30238247673863) (lf 3441023) (lf 30238247673863) (lf 30238247673863)) (lf 8781505959783715618958) (lf 6375989319) (lf 130857723101360)) (node (node (lf 120409073868947) (lf 109961766567966) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 122060220711062) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 13422362659) (lf 1302559) (lf 1302559)) (lf 104466222637210) (lf 9150593986187843240136)) (node (node (lf 110512261111943) (lf 3211577) (lf 110512261111943) (lf 110512261111943)) (node (lf 8412490009117514285188) (lf 117660629778496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530505183301) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (node (lf 1925295) (lf 136354877866086) (lf 1925295) (lf 1925295)) (lf 7969930299079227113608) (lf 136904835915977)) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (lf 12953460881) (lf 123709085573321) (lf 16712007896))) (node (node (node (lf 9463472261) (lf 3522845) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459926) (lf 1015843) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115557138605) (lf 53332555817045)) (node (node (lf 42333143965709) (lf 3211591) (lf 42333143965709) (lf 42333143965709)) (node (lf 100616656707719) (lf 15301640259) (lf 100616656707719) (lf 100616656707719)) (lf 7822338331541218279556) (lf 59930162520101)) (node (node (lf 46731190509573) (lf 3342701) (lf 46731190509573) (lf 46731190509573)) (lf 11879686285) (lf 1925327) (lf 876643)) (node (node (lf 84626873552489231146975240) (lf 10201423896) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464594523139899412) (lf 6107603027) (lf 1007679))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (node (lf 35736342700049) (lf 11275305000) (lf 35736342700049) (lf 35736342700049)) (lf 4228243487) (lf 123709890977949)) (node (node (lf 87420906365063) (lf 3178833) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339370061861) (lf 13422649416) (lf 31339370061861) (lf 31339370061861)) (lf 127007486189767) (lf 56631493189671)) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (lf 7449600047) (lf 15906513101) (lf 13503516619794991923246)) (node (node (lf 32437673631771) (lf 125354795368476) (lf 32437673631771) (lf 32437673631771)) (lf 12752183446) (lf 52232641372183) (lf 3162371))) (node (node (node (lf 40133852209159) (lf 3408175) (lf 40133852209159) (lf 40133852209159)) (node (lf 29139809902597) (lf 12214362166) (lf 29139809902597) (lf 29139809902597)) (lf 106115691421873) (lf 6376054863)) (node (node (lf 82209907429036952849072140) (lf 3391835) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8560081976655523119240) (lf 15772336214) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 57729796874309) (lf 57731273498697)) (node (node (lf 47830836371475) (lf 83572547584016) (lf 47830836371475) (lf 47830836371475)) (lf 35737416605737) (lf 14027448519) (lf 1007699)) (node (node (lf 51129505521691) (lf 125354929586206) (lf 51129505521691) (lf 51129505521691)) (lf 66524279119897) (lf 123709622509769) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3473689) (lf 1335443) (lf 1335443)) (node (lf 34636696870935) (lf 14362001443) (lf 34636696870935) (lf 34636696870935)) (lf 68723570860085) (lf 6376104027)) (node (node (lf 110511187370117) (lf 3277117) (lf 110511187370117) (lf 110511187370117)) (node (lf 56628003282983) (lf 12885778496) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 123709890961617)) (node (node (lf 29138736029715) (lf 3506533) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 1015915) (lf 1417261) (lf 1417261)) (lf 8560262142083443753096) (lf 15638241481)) (node (node (lf 100615985488007) (lf 92369177608216) (lf 100615985488007) (lf 100615985488007)) (lf 3959873587) (lf 14027448465) (lf 1007707))) (node (node (node (lf 10000375941) (lf 3490079) (lf 10000375941) (lf 10000375941)) (node (lf 18144022470673) (lf 105564391079976) (lf 18144022470673) (lf 18144022470673)) (lf 851282596235411612) (lf 53332555767885)) (node (node (lf 95118293082253) (lf 3375433) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005338427527) (lf 1925187) (lf 127005338427527) (lf 127005338427527)) (lf 1630279) (lf 13134568226422340206628)) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906218149) (lf 1679437) (lf 1941613)) (node (node (lf 10330428900450345598984) (lf 86871887822876) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366241058964) (lf 6107586579) (lf 8255168575))) (node (node (node (lf 11208302727) (lf 3375401) (lf 11208302727) (lf 11208302727)) (node (lf 87046201075363972919820304) (lf 13087703092) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691372719) (lf 123709890863261)) (node (node (lf 113811198828687) (lf 3391829) (lf 113811198828687) (lf 113811198828687)) (node (lf 57728186064937) (lf 117661971955796) (lf 57728186064937) (lf 57728186064937)) (lf 127008023109831) (lf 13208337187768711561254)) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819243183) (lf 15906611405) (lf 1076488969238724782)) (node (node (lf 10404369013426366930962) (lf 136349911810076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 31339772813353) (lf 1540282755446259734) (lf 3252619))) (node (node (node (lf 40134925950981) (lf 3375413) (lf 40134925950981) (lf 40134925950981)) (node (lf 55528894275589) (lf 117659958689846) (lf 55528894275589) (lf 55528894275589)) (lf 106115624304816) (lf 123710025195735)) (node (node (lf 114908697059465) (lf 3293533) (lf 114908697059465) (lf 114908697059465)) (node (lf 385069) (lf 126458870415456) (lf 385069) (lf 385069)) (lf 12101532530700077023300) (lf 57731273269289)) (node (node (lf 47832446984199) (lf 92368640737296) (lf 47832446984199) (lf 47832446984199)) (lf 106114751783081) (lf 14966972615) (lf 679987)) (node (node (lf 51131384602653) (lf 136350046027806) (lf 51131384602653) (lf 51131384602653)) (lf 66524279021593) (lf 119311441666201) (lf 3211535)))) (node (node (node (node (lf 872488965) (lf 3244315) (lf 872488965) (lf 872488965)) (node (lf 86441664369572614550798358) (lf 15301640227) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33538661785629) (lf 6376087579)) (node (node (lf 110512261177481) (lf 3350935) (lf 110512261177481) (lf 110512261177481)) (node (lf 56628540203047) (lf 13422362691) (lf 56628540203047) (lf 56628540203047)) (lf 97926681115943859833552900) (lf 123709958095056)) (node (node (lf 46732801122323) (lf 3424615) (lf 46732801122323) (lf 46732801122323)) (lf 4094009381) (lf 876635) (lf 16712016073)) (node (node (lf 7896026205551489900690) (lf 10201096216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 31339638579221) (lf 123709085556881) (lf 68727732019293))) (node (node (node (lf 13221798021) (lf 3244321) (lf 13221798021) (lf 13221798021)) (node (lf 53328528793625) (lf 116559507521576) (lf 53328528793625) (lf 53328528793625)) (lf 35738356211743) (lf 68725987057693)) (node (node (lf 918828891648401540) (lf 3490121) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8486322024707295297670) (lf 16644595832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47833655336967) (lf 15906676933)) (node (node (lf 117108257235091) (lf 3506547) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488437388) (lf 5436448781) (lf 15906676941)) (node (node (lf 119307280490633) (lf 100066027552796) (lf 119307280490633) (lf 119307280490633)) (lf 11437260579666835947558) (lf 12544200348022960848916) (lf 1024097))) (node (node (node (lf 13355835527) (lf 3506473) (lf 13355835527) (lf 13355835527)) (node (lf 417827) (lf 123157382692916) (lf 417827) (lf 417827)) (lf 105015642808479) (lf 6510338139)) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (node (lf 89464347826477860678582280) (lf 14227955796) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 47830433718291) (lf 3539325) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 1695823) (lf 15638077617)) (node (node (lf 120407194837147) (lf 98966650126366) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 122060287959238) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3506485) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119098552453) (lf 12214689846) (lf 95119098552453) (lf 95119098552453)) (lf 565315) (lf 123710025097375)) (node (node (lf 936845489248256136) (lf 3408225) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 876603) (lf 15033401440) (lf 876603) (lf 876603)) (lf 12101532530700077023240) (lf 66527500509225)) (node (node (lf 87421443301523) (lf 13087408144) (lf 87421443301523) (lf 87421443301523)) (lf 11879702673) (lf 14966972559) (lf 2039989)) (node (node (lf 85837127663780156267462668) (lf 12080021539) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4094124083) (lf 123709622493337) (lf 3457297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a58ec4bd0ba1 0xeda58fc17102ee 0x2c860a88289086a 0x6a591c5ad0ba5) (w 0x2442592c08d012e 0x23842eb4b2792b2 0x6dc4088b298fd2 0xeaa332c6651657)) (q (w 0x2cbe1c88b2d8256 0x22dc598c96311c1 0x1bdc27e85d71667 0x258c4414b35897a) (w 0xf0459cc811166f 0x2cf61c881b31677 0x25644ab4b3f8256 0x112c14a83be9683))) (q (q (w 0x210c43382790602 0x1f3c3ea87d10fae 0xd9406d4b43800e 0x2d1e0b581b2968b) (w 0x824106840b03d5 0x2d2e59888109693 0x19e429a4b4d8ba6 0x1ddc2e94b4f8cfe)) (q (w 0x2d4e1c883c096a3 0x16b42e04b5582ea 0x4f40a5801a96af 0x25864b1896096b3) (w 0x2d6e0bf81850035 0x2d7633d84cd0bc1 0x1eea5afc1230755 0x1dfc58d4b618eda)))) (q (q (q (w 0x115422d831496c7 0x2d9e35286d296cb 0x2a6c54586011519 0x18143068ac496d3) (w 0x18343058ac896d7 0x2bf43048ad296db 0x181c4d44b6f96da 0x2dc65b789b31346)) (q (w 0x2352414c9591051 0x16fc5b9c8e112c6 0x2d8436945bf8ba2 0x16fe2d685be96c3) (w 0x2dd643d89491055 0x170a5bbc96311f9 0x16b42e88b7996e6 0x1fa449c877896f7))) (q (q (w 0x21ee4a4887a96fb 0x24845bfc93711cd 0x2e0e59b88769703 0x1ae25c2c7250f1d) (w 0x256446b4b878ee6 0x1a3c5bb88e09713 0x2e2e1ed83ac96ef 0x2e361008b75075d)) (q (w 0x1b9a5c7c7e910ed 0x2e4e2688b918562 0x762480c9031201 0x1792202c621080a) (w 0x252446c462189a2 0x8042e2882b172b 0x2e6633e85e2972f 0x2e6e54586091521))))) (q (q (q (q (w 0x1e3a406c80d02f1 0x186c3474b9d8e3e 0xe0418a4b9f8c3e 0x2e8e1c5847a9743) (w 0x1a8a5d2c883077d 0xe445c54ba78b46 0x28fc0a78a329717 0x2eae3bf8a6a9753)) (q (w 0x2eb6534814f15c5 0x232a3f2c7e51059 0x1484416c86b11f6 0xabc1e84baf8602) (w 0x2ece3df8b1a9763 0x2b4c5dac77f14b1 0x50e0a1801a976f 0x21b618087e110d9))) (q (q (w 0x2ee643c8959128d 0x14525ddc7750d71 0xc525dec5130a96 0x256443c4bbf8656) (w 0x28b455f801a9783 0x2f16481887e9787 0x170c1d68bc791ba 0x17dc3068af09793)) (q (w 0x2b4c2fc8ac69797 0x24dc46d4bcb9796 0x170c5e7c915179b 0x1ddc2e24bd18d72) (w 0x240c46e4bd3875e 0x2f5e1c582f497ab 0x2f66131826505e1 0x17825edcb89128d)))) (q (q (q (w 0x258c48d4bdd8cfa 0x1b5c5f0c90f17bf 0x43e087822a97c7 0x170a5f2c72317b1) (w 0x21ac1804be78eee 0x14d23eec7dd17d3 0x18b43514beb8cee 0x2fbe2bc875697db)) (q (w 0xf425f8c5530ec1 0x154429a4bf38562 0x1a8435185770c4a 0x2fde1c5847897eb) (w 0x2fe60c681830035 0x21e41e087e31109 0x2fee5c583db0722 0x6a5fec1470391))) (q (q (w 0x60c4f2c9db13ca 0x27aa5ffc189031a 0x2ffc50c8aa916b6 0x300631f820097ff) (w 0x300e13283d11409 0x1c8c17a83370ec5 0x62c0c0801a980b 0x1c8c1c582f2980f)) (q (w 0x302e43d895a9813 0x50a606c94912b5 0x1df4562414382aa 0x303e3be8ad682ab) (w 0x71a608c09d0385 0x4ec00d4c13813a 0x256442c4c15828a 0xb6460cc879182f)))))) (q (q (q (q (q (w 0x30760a281c89837 0x307e0c08c07164a 0x71c0e2813b1649 0x25244504c1f983e) (w 0x18a434248a190b6 0x1a16119822b0aee 0xeaa610c6630ba1 0x25244724c238eee)) (q (w 0x25244434c2592ce 0x11242278300910f 0x25be03e896e984f 0x219c614c9430fa9) (w 0x30a44634c2b800e 0xea2614c521000e 0x250c4634c2d8722 0x1fa44708c20985f))) (q (q (w 0x256445c4c3191aa 0xe441df4c3391ae 0x1ae261bc3d5186b 0x10342304c3984e2) (w 0x1f7a230c233045a 0x1dcc35a47df8fc2 0x1f8c46b89110b7a 0x1f8e48188e88fc3)) (q (w 0x110461b4c3b9116 0x18ec09885c0986f 0x30fe3df89b4987b 0x310613886fd0d71) (w 0x2a2a621c45308e9 0x11da622ca930922 0x16b42e84c478822 0x1da419887609893)))) (q (q (q (w 0x313661d85d69897 0x312e3b08c4b0e89 0x1992627cc3b0785 0x240c45f466582ca) (w 0x206e3f3881a98a3 0x11ec23c843316c9 0x2d94215847498a7 0x16f262ac381062a)) (q (w 0x4944de4c578922 0x316e5ca895a98b3 0x1f5c62ec7d5000d 0x2e963f48ba48faf) (w 0x170262fc8130371 0x235a630c5ad1862 0xd542394c17982e 0x16ac3b04c6386b6))) (q (q (w 0xeb43bb85c08b57 0x319e2c1876098cb 0x1d8c3b4854f0e89 0x1fc37e84fc98d3) (w 0x29642488a6098d7 0x29ec2488a7298db 0x21863f3886098df 0xc52446c7e71119)) (q (w 0xe441d64c71855a 0x2202639c12b07b2 0x124c56547e78fce 0x30ac18048818932) (w 0x31d643383009857 0x13f263bc775077d 0x231c2904c7980fe 0x31f6214831498f7))))) (q (q (q (q (w 0x10d621a842d0629 0x204a63fc1df0c55 0x320e43c8c8192b2 0xeb2642cb271171) (w 0x21e643c88d717ce 0x2162643c125138d 0xf7c5284c89964e 0xf645294c8b87d2)) (q (w 0xeb2645cc8b14da 0x113459f4c8d8256 0x24dc45e4c8f82c6 0x3162649c8171923) (w 0x30cc2e14c598256 0x1fc03d8976992b 0x32660b183c4992f 0x1a64dcb891025))) (q (q (w 0x21e23e7c7d10f9e 0x124413881b91902 0x1dec5d58b090256 0xe3c62947d180fe) (w 0x27644fc898d10f3 0x994124823f04a2 0xcec23d4c819632 0x293c1c5876318d2)) (q (w 0x2b543bd8c810fa2 0x134436f86dd1632 0x293a3e8c7c7153a 0xf641f58a850562) (w 0x1f463e88bab1903 0x2c2264ec44d1931 0x327e3bd8bab04e2 0x1f4661f87bf0fa1)))) (q (q (q (w 0x2172650cb3110ed 0x329640b8ca3926e 0x2d1c653cb4b0ba9 0x3082654c5ad02d6) (w 0x313c2ea4cab8b5a 0x32be0b58391195b 0x32c64fc845908e9 0x32ce129823f153a)) (q (w 0x116465ac7c71539 0x5640b283cf13f2 0xec42088cb30366 0x23843f4881110ee) (w 0x293c64f8c210256 0x32046578a850562 0x12dc57985ad1756 0x1f463e88c3f0526))) (q (q (w 0x6ca3f4c7e71919 0x1702610c5c11936 0x97c6464c819936 0x1efc3e84caf84b6) (w 0x199611f86648fa3 0x2782659c9491029 0x320c1d64cb782ca 0x32ee1c883c29973)) (q (w 0x293a65ec9511085 0x1ddc2ea4cbf8f7e 0x330e3df8ae49983 0xb72662c1270371) (w 0x330a663c2710dfa 0x2dc07e47d18fa2 0x20764a8881c816f 0x2f1640c8bc50755))))))) (q (q (q (q (q (q (w 0x204a664c38501f9 0x6da414c1fb1052 0x1fc6634c939926 0x1f463be87d09997) (w 0x1d82666c63b18c1 0x258c48786bd0e6e 0x124437e8cab11c2 0x2b545278b09193e)) (q (w 0x333e3bd8ae515e6 0x334652083e7151d 0x334e54683e7147d 0x333207cc09101f1) (w 0x15bc6674ccd8262 0x12dc3c785f909b6 0x1b7c36e80650912 0x1e3a667c7d10562))) (q (q (w 0x1b743e88cd58c1a 0x215a667c77d199e 0x220e4418cd792c6 0x27e266cc09b01fd) (w 0x32b40ac81750d0a 0x293c1ae835b07ae 0x12dc13282930576 0x2bcc542839100ca)) (q (w 0x11e462a89f88d0b 0x2c7c1e38439089a 0x148446389430faa 0x18bc31b8133153a) (w 0x16f42e18c3713b2 0x240c46a888b187a 0x32ac47088e912c6 0x2b5426d84910abe)))) (q (q (q (w 0x1a14156878f0c1a 0x122425b82650526 0x1f4434486dd00ca 0x2c6458b8ac1145e) (w 0x2eac1c8877b1612 0x2bcc2d68ccf150a 0x1e3a342c77d15ca 0x1b743428b1f8bf2)) (q (w 0x44c0e246858fa2 0x315603484fe8fa3 0x722667c35d01b5 0x183460f4cdb8142) (w 0x337621189c0983f 0x337e1e38c3b0ba9 0x31f2670c8b709ed 0xe3466c4c7d885e))) (q (q (w 0x1a163df868499b3 0xb62671cb830755 0x258c4874ce590c2 0x33a60c383ce99cf) (w 0x33ae1d687750d6d 0x33b6226817519bd 0x153e3b4854f0ec5 0xb7a677c35d01b9)) (q (w 0xcac1474cf180fe 0x33d63bf8a5099e7 0x181c5ce4cf787d6 0x196c2ef8a5c99f3) (w 0x33ee63587bb097a 0x33ea67ec8b912ca 0x258c4a488b712ce 0xb0c36a891b123e))))) (q (q (q (q (w 0x33f44ac89110d72 0x33ee35286f707d6 0x2a462c8433067d 0x1ff440b80f30362) (w 0x22f411d8949126e 0x16a428089791176 0x1cdc13387670b06 0x2a61c386b50d72)) (q (w 0x177c33d874317d5 0x12f42c18a5d0ece 0x256445c8c6b0a02 0x33ec3a380a91222) (w 0x31b452b878d070e 0x1df452d807f14ce 0x1a941fb8bb70dee 0x1dfc531877b14c2))) (q (q (w 0x2a61f58bab0f22 0x17c452e86731669 0x277c18a80a90f1e 0x10e422c845308ae) (w 0x294c531807f02b2 0x280452d8c6d14ce 0x1dfc5db83d1079a 0xfdc1f5877b0efa)) (q (w 0xb0c36b40a999f2 0x240c48b89230d72 0x298427e86a5117e 0x2cd652c86f718da) (w 0x2fae25e86730bad 0x33ee2ea87730da5 0x11e423a837b18f9 0x33fe3228b5699fb)))) (q (q (q (w 0x2a467a4d01824a 0xf32054c3e107d6 0x238c2e94cf588b2 0x170446b89590ce6) (w 0x2c6c4eb8645024a 0x340e2d681650862 0x11ea682c6450b81 0x342618a8d07870e)) (q (w 0xf34685c45308ae 0x27dc5168b151a06 0x1d9a67aca9b19ea 0x7445d74d038b46) (w 0x168c2874d0d839e 0x14844168c269a1f 0x2b8a416c0af015a 0xfac5348cf50f0a))) (q (q (w 0xf841fb80a91506 0x33d62f78d0e984f 0x171c687cc9b0361 0x33d4569807f0922) (w 0xf45838ae30c8a 0x1e0c3c281130062 0x275c1db823516c6 0x31f418a8b210512)) (q (w 0x114c22b89f71786 0x5640cd8199032a 0x309c57883d1079a 0x28b454d8a691506) (w 0xfdc1f580a9162a 0x1d6419f40a987c2 0xdc37386e9070e 0x6545e18289076e)))))) (q (q (q (q (q (w 0xc5463e83d10336 0x114c5168b1508ae 0x30943dd4037879a 0x1e4457187471646) (w 0x19cc5b187850dd2 0x11644fb803715e2 0xf441e681590872 0xde54d8a691506)) (q (w 0x6723acc7050dcd 0x2942612c00b0012 0x1402613c77f079a 0x11645284c339866) (w 0x1dfc1e88a509a23 0x49468785c29a27 0x30344894d0f846a 0xdc38486e6981b))) (q (q (w 0xf841fb83eb0152 0x2a61aa8478806f 0x1841e48709057a 0x29742f885e50f1e) (w 0x994160877f14a6 0x218a68ac03707d6 0x1244180827b197a 0xb6c2e381cf0642)) (q (w 0x217c46b820103f6 0x252448189591056 0x6c440a88191026 0x205611a807f0dee) (w 0x14d465ec6770bbd 0x17bc287858f0b32 0x34660ca85e49a2f 0x2f0c68dc0610bc9)))) (q (q (q (w 0x170a68ec5ef1a32 0x2f0a68fc491170e 0x348e0308d21832a 0x11ec198832f0ab9) (w 0x1e0c1da8d1d0966 0x179434a86910f0a 0xd6c1328453062a 0x2c5433b8535079e)) (q (w 0x2afc69185e70cf6 0x11ec19583b68d23 0xc543488d1d98fa 0x348c1e7835b08a6) (w 0x275a348cb1504ca 0x16f4092862d041a 0x244435c87730b86 0x216449b895911b6))) (q (q (w 0x1bf424882db10ba 0xe468b8ad300fe 0xedc133803f0066 0x343242ecabf162a) (w 0x8040fd83210e92 0x247441782db0daa 0x257c4ac88a310b2 0x1d9c39b87ab12ae)) (q (w 0x14dc2528cf500d2 0x19ec29a87910b46 0x2edc2f785df0cee 0x1bc44fb8235102a) (w 0x2c3c0ac81990d4a 0xad40928645079e 0xd041af835506b6 0x10442188c7d13ae))))) (q (q (q (q (w 0x2c5458982650526 0x2d8c5158abd157e 0x1e145718783160e 0xc865348691003a) (w 0x1b6e3b386db0ed5 0x9141e781590361 0xe3c18a898b08a6 0xaf436d8815870e)) (q (w 0x2c54132873718c6 0x11ec58a881492af 0x1ad43528b0f056a 0x245c280858312ae) (w 0x256448188131172 0x12442e388d711ba 0x1914569807f0dfa 0xc401e89d71a2e))) (q (q (w 0xc8442e811302a2 0x2c1c57186910012 0x2bc45b187830f0a 0x2c5455f8a9b14d2) (w 0xfdc1f582c11a2a 0xc8601b82650526 0x114c348cc7d1a11 0x29a458a826506b6)) (q (w 0x31f240ac3f707d6 0x2c5413284750152 0x19cc591485d9536 0x29a440a885c92af) (w 0xdc1fb83eb1536 0x1fc03c8980902b 0x345e58c8c7c9a2b 0x19144b188d50b81)))) (q (q (q (w 0x16b45918c5911c2 0x348e4de877d14b6 0x594339843314d6 0x116422989df062a) (w 0x10cc18a4d2594ce 0x19cc691442b8856 0x994533842b1756 0xd4c3ee4d2782b2)) (q (w 0x8c429080c31196 0x1ec43da87390e76 0x1eac32d866b0cde 0x2524437895b1a46) (w 0x170446b88d912b2 0x296c2d68c590c8a 0x27fc3bd877d14c2 0x1e444de8a6514aa))) (q (q (w 0xc541fd840b14d6 0x349c4ef8479065a 0x104414983cf02b2 0x994533842b1a4a) (w 0x11e21a9c3eb0efe 0x21be1aa87dd86b6 0x193c0f5435386a6 0x11ec1978207041a)) (q (w 0xcbe2298d0883d7 0x32040d848cb94ce 0x318c46584749903 0x9941f5877f06a6) (w 0x342662285c286a7 0xd4c693c77f14a5 0xdc1f58321102a 0xfdc67b8a82806f)))))))) (q (q (q (q (q (q (q (w 0xde01b832187c2 0x205645e8b7f0ba9 0x275c0a081511785 0x2dfe08985c70c8a) (w 0x33de031806507a1 0x114c22b8d1d0629 0xeda68eca2d162a 0xad416d8c7d04ce)) (q (w 0x2dfc68e83cd0526 0x240c49b885f11b6 0x124427e88bf117a 0x1e145838ae30dfa) (w 0x2c5425b8b630f06 0x1fc67b877f145a 0x1a643c2865890bf 0x318c1e784310bb6))) (q (q (w 0x2dfe67b82bd08ae 0x7ac68ec6590d31 0x176c3c2831518fa 0x11642298457032a) (w 0x2c545bf83cd07a2 0x54432c41eb945a 0x4342ed8bc30d32 0x28b467b814307a2)) (q (w 0x176c68e4b7f8912 0x115c63183cf0862 0x7ac0a18b7f057a 0x148c29685770ade) (w 0xb0442f84dd09be 0x33dc3bf8a2d0912 0x321427e414389c6 0xc841fb814283d7)))) (q (q (q (w 0x1ec40e6821e8287 0x24743ea86d3000e 0x219c4ac89431066 0xa7435b83011222) (w 0x1bc435282c3052e 0x1d243a58bae8587 0x114c22b869089bf 0x1dfc5168b15079a)) (q (w 0x340a348c3f70642 0x217e3c887ab0e6e 0xd5442f841118c5 0x10c4238486786be) (w 0x2b8c433864513ae 0x246c4b189550f0a 0x1bc422b83550dae 0xb0458782bd0d4a))) (q (q (w 0xa4c1fb877f145a 0x31f4197885c90cf 0xcbe15a8a2d162a 0x2c1a5bfc7730dad) (w 0xcbc4338c858f06 0x50c5698cf7096e 0x1a441fb83210efe 0x50e1fb8b63006e)) (q (w 0x1dec3be8b3514b5 0x296403f83f714d2 0x12dc5318cf907d6 0xfac0a18a69006e) (w 0x205427e432f87ee 0x280469288ca8d23 0x1c243c7481588ae 0x2974465c5f110cf))))) (q (q (q (q (w 0x1e3a681cc27102a 0x1b7452e8d1d8be2 0x29a401b832106a6 0xcbc1fb83eb0286) (w 0x50c534832f1a06 0xf841fb83eb0642 0x50e59984fc806f 0x138c2d68c450d21)) (q (w 0xdc6938a9a8643 0xaf201bc3eb07ee 0x15c0e3432f86b6 0xf3c67b832e86a7) (w 0xcbe0c785e507a2 0xf3c1ad83530579 0x2dcc2ea469187a2 0x16b425e8b571667))) (q (q (w 0x340c38f8a8a9a07 0xc82692c1310c8a 0x7245458069097a 0x34944e08c15183e) (w 0x2a3c34881590316 0x294c1eb8a6d065e 0x1df43bf8a9d151a 0x282454482c10ef6)) (q (w 0xdc4ce860b152a 0x1dc41e343218dd6 0x24dc4b388890f76 0x305648f89211292) (w 0x1e3a60fc60b0f1d 0xdc4ce860b0642 0x240c49186d68643 0x1b5a692c8e90eea)))) (q (q (q (w 0x22e448e84fd0596 0x1244620891112b2 0x26ac4cc89118d4a 0x1bdc25e877b0efe) (w 0x17f45b889a7134a 0x1a243c7860b0be2 0x1c7c4d14d278f0e 0x34a637586b90922)) (q (w 0x4c4211864517a5 0x11ec22b842a97a7 0x10ac6214d2b88f2 0x34ac1c3837d062a) (w 0x12445e9898f1887 0x26c44ca871f1346 0x245449b88db10fa 0xf5c138899b1a52))) (q (q (w 0x26ac4d289990d4a 0x1dec3be877f136a 0x349466f4d299a4e 0x305436a4cdf8baa) (w 0x188e0e88622982b 0x171462dcc5b0f55 0x34b624b87391a4b 0x1ada697c9491225)) (q (w 0x1cec13687ab181a 0x34ce38f8ad09a63 0x1ad269ac903122d 0x7440fd4bcf979e) (w 0x23b44b188269a6f 0x16cc0e8862303f6 0x160c32d86a09a73 0x22e447184ff0ba2)))))) (q (q (q (q (q (w 0x235c0e3895900d2 0x4c46818b5702b2 0x2d3c4ef4d3b8b5a 0x2d925a7ca5714ce) (w 0x34f623a847b070e 0x340a490c9371241 0x31b42e14d3f8c8a 0x1a826a0c4e30b5a)) (q (w 0x19f43504d438b26 0x1ae41688b349a8b 0x351e48d8963121e 0x1a942718c6d0dae) (w 0x19f42ef4d4994c2 0x352e25b84bd14ba 0xa4c14d8d11184d 0x1dec6a58d490efe))) (q (q (w 0x31b46a34c278efe 0x344653086a509c6 0x344436b82cb1669 0x344653086a509c6) (w 0x20ca698c4251a61 0x188c10f88ef12b2 0x34c426f85af03a2 0xc544bc83fb046e)) (q (w 0x26f41be8387071e 0x18b432b85570ece 0x167460a86a30e8e 0x14d43c8844d0a6e) (w 0x19dc33d81590536 0x177c2f28a510cb6 0x12dc25e8a5d065e 0x1a9461389df1a22)))) (q (q (q (w 0x299c4ff8a5514ca 0x2eac5308a0114ae 0x182c3bf877b0582 0x23be25e89109067) (w 0x26fc4dc832f1395 0x300e0c78c029223 0x19ec3504c15865e 0x2a0429a8c278b26)) (q (w 0x29da688cc1514e2 0x351e50c8aef1886 0x16746a4c6570d45 0x3536327869c9a97) (w 0x352c6888d4f8cee 0x2f4c47789111a8e 0x245449b88db10fa 0xb0424882711882))) (q (q (w 0x160c5f6491187ae 0xb2c1cf84ff16ae 0x248c49f86d70ef2 0x258c48188b711aa) (w 0x1e442ea88e111d2 0x2ba40ac85ad097a 0x288453d832f0d22 0xf5c16086eb1222)) (q (w 0xcbc4778af28597 0xb045428a311612 0x114c1e6491187ae 0xdf41c382bd062a) (w 0x273c3228d3a9a23 0x62c25e8d111a56 0x2c14197869115d2 0xb2c3528a2114f6))))) (q (q (q (q (w 0x1bac41983d71222 0xb2e160860b0ef6 0x20d407981f3043d 0x23944b189490ff6) (w 0x1fea079c23711c2 0x87c078883112c6 0xc0429081cf0192 0x23ec4a1886b118e)) (q (w 0xa7400387db0faa 0x246a3fdc237052e 0x1b5c16d883399ae 0x3cc2ec85b50ff6) (w 0x160c2d4898300fa 0x18b432386350d46 0x12f45098aa315be 0x1fec39c82c281e7))) (q (q (w 0x246c10f86d7039e 0xb0e11b86a51062 0x1eac16d87390ff5 0xb0c4b1895510ae) (w 0x32841d742c38f22 0x16d41ca811b0bb2 0x1ce41c984de8237 0x1eac3118b610ef2)) (q (w 0x23c44b38923127e 0x258c4a4890312aa 0x176447088e511d2 0x191e33987910d4a) (w 0x1a843b3857d0ead 0x260c03e82c28ff7 0x16cc3fd85830b52 0xcec079811b0c8e)))) (q (q (q (w 0x10444e48315062e 0x34ac21c845308ae 0x3444339847908f6 0x62c25e89e9003a) (w 0x2b5c0ac8187180e 0x9c453a832f0d22 0x2b9456d83d70d4a 0x2b7c5518a1314b6)) (q (w 0xb2c50a8aa515c2 0x1dec69386eb0582 0x34a4305877f0efa 0x2b12079c0370642) (w 0x2e3c49c42c38e3e 0x1c1ca8779075e 0x148446389430faa 0x164c2ce85350c2a))) (q (q (w 0x191c3fd84c1098a 0x4c418b833b1a5a 0x10444e383150c8a 0x34ac21c845308ae) (w 0x34443c8847908f6 0x62c2d689e7003a 0x2b1c0ac8187180e 0x9c4539832f0d22)) (q (w 0x2b3c56583d70d4a 0x2b5454f8aa1141e 0xb0438f8bb71422 0x34cc3bd86eb0f0e) (w 0xcbe305877d0586 0x9941aa818b0579 0x3072323c3cd079e 0xf5c54247d5812e))))))) (q (q (q (q (q (q (w 0xf5c530486b9756 0x31c61548e994f6 0x88c0e781cd018a 0xcba478c237043e) (w 0xdc6938d2901e6 0x23542de40f38642 0x23844e889630c8a 0x19cc1c38b231a56)) (q (w 0x27c418a81590b5a 0x114c22b869115d6 0xf5c53e8c1508b2 0x2894160877f14c6) (w 0x1c7c5668491161a 0x1c54580877d15ba 0x16f248dc60b0f1e 0xf5c53e493996e6))) (q (q (w 0x11e43bf864714c6 0x2c4448dc2c11236 0xdc19080f3135a 0xc862c186a281e7) (w 0x27e249cc6451271 0x2f4a5c7caf30ce6 0xf4260ec8db10fa 0x63c66bc5e50dba)) (q (w 0xa4c0ac83d09a4f 0x15c01880a69a53 0x34ee0e381c507a2 0x24526a3c60b10cd) (w 0xc40e24d51926e 0x351c0794d53838e 0x31f45b280a89aab 0xe145b24d57885e)))) (q (q (q (w 0xd9a6acc47508f6 0x355c5b2837b01a2 0x356e6ac842f18fa 0x1b9a6aecd0b08e9) (w 0x35861498d5f896e 0x266c4d889951ab9 0x358e3bf899907ae 0x240c3ba887f075d)) (q (w 0x16f448a88dd1882 0x30743228131126e 0x10aa46ec2710922 0xf3248acd2b06fa) (w 0x34ac215846f056a 0x269c2d688dd131e 0x26943c785f116e2 0x1df438489b51356))) (q (q (w 0x26543c386890ef6 0x26641eb899b1362 0x26746b184110efe 0x3ce01b80f31aaa) (w 0x25126b1c7bd1369 0x114c18a4d659662 0x35a60ee840e9acf 0x26ca6b5c7bd1365)) (q (w 0xcc1db4d6d9ac6 0x7741054d6f8062 0x3cc01b8d6c9ae3 0x35d65ed85c09ae7) (w 0x35de37f86f51599 0xd6c1e480610575 0x35ee3de8ae49af3 0x1ae4673cce711c1))))) (q (q (q (q (w 0x1a9425e84910baa 0x35fe3de8ad49afb 0x2c1a6c0c7bd1621 0x12443b18d838e06) (w 0x23543d585bd0e6e 0x2c8c470896312aa 0x2c6c33986450f22 0x2dc457189f713ae)) (q (w 0x361e3de8a849b0b 0xd8c6c28d8987c6 0x2a026c2c31516ca 0x2efa6c5cb1507c6) (w 0x34144eb4bbf86ae 0x1b9a6c6c113028e 0x2dcc5914d8f80b2 0x364e3398d9196ae))) (q (q (w 0x2bc408989d70c8a 0x2eb45ad8bf913ee 0x2ff40e481590296 0x2fe655f839d038e) (w 0x1b9c374875d08f1 0x1d762178d5716ca 0x11d41db828916c9 0x2d941be84788513)) (q (w 0xa242178c7d17fb 0xa260058009034a 0x235c4ac88e312ad 0x275c32285bd1aaf) (w 0xeda6cac5ad0862 0x365423d8cf399e6 0x124455f8b5b13ee 0x6f41448159160e)))) (q (q (q (w 0x2b8c2f98af10582 0x69c3448b710bfe 0xa260ba8956837b 0x238c1448d3d13ed) (w 0xed46c688d712b2 0x1e0c2d681bd0382 0x17fc2f98ae315e2 0x3cc5418d8b17f2)) (q (w 0x47462e41bd88ce 0x343446381fb1286 0x1ce406480c50a42 0x20ac3d580f10e76) (w 0x22ec4a4895b0ffa 0x167432c84fb0c2a 0x1774350869d0b06 0x19142dc8237096e))) (q (q (w 0x1e4439386e90922 0x11e46bc836318d2 0x28ac55e8b1306fa 0x2b4c1a089d7160e) (w 0x6244fb878515c6 0x10bc218841100d2 0x2ff40d240c598fa 0x262c56986fd018a)) (q (w 0x2c00e8091012e 0x10bc58380550582 0x155c3a240c598fa 0x29a3fec7670d46) (w 0xd8c3fe85a90b46 0x31445dc37d08f2 0x154160842f18fa 0x11ec6b78cf2818b)))))) (q (q (q (q (q (w 0x6ec16080c5118f 0x1c5c2d18768818b 0x255e2ad80c08377 0x34323efc7df000d) (w 0x8dc0fd8201015a 0x362c3c180c496b7 0x3160de846701e6 0x2d5a5fcc6770bc1)) (q (w 0x14d45fc8af11866 0x2afc2c185930b3a 0x11e41b1876697f3 0x17943434bfd86fa) (w 0x155c5fe8c7d1a7a 0x1a8c31286590a46 0x2c1c2488bf90d42 0x275c3228b070dfa))) (q (q (w 0x10945ad4bf995a6 0x87c06480c71a1a 0x8dc41588350446 0x109638186e6818f) (w 0x2c9402c878317f1 0x4f40a78bad16b2 0x3140e28113028e 0x3cc55f8d8b073a)) (q (w 0x3160de806908ce 0x1d744fb81751b29 0x2c3c25b8b070922 0x2f342de475d897a) (w 0x275c27e8645117a 0x12442d684310eba 0x2c1c37e88c7160e 0x6fc5718af10f06)))) (q (q (q (w 0x3142ff85f316e2 0x1a2454181bd00d2 0x3cc6c581a70582 0x1f428040c588ce) (w 0x104421c8474837b 0x3163de80c48ebb 0x3145b183e31509 0x115c05483cc818b)) (q (w 0x2a463e8d5c8153 0x3cc463cb15117b 0x2c963de80c508ce 0x35725acc2b907a1) (w 0x2c940548b191a2e 0x1dfc58a40c5818a 0x10a42178457062a 0x2c961b4847b08f2))) (q (q (w 0x11ec23c845718f9 0x2c9659280c496b7 0x2d6c5e6c7bd1631 0x2c9659280c506d2) (w 0x222c48b8bbb078d 0x12dc27d88bf1206 0x160c56986e90922 0x31a43fe80970e4e)) (q (w 0x2b8c63e83631176 0x1e1458a8a83160e 0x11ec217877f0f06 0x11e46bc81590872) (w 0x337a3fec1c900aa 0xb043fe48bb897a 0xb2416b82cf05aa 0xed40628369164a))))) (q (q (q (q (w 0x1ff6062836908f6 0x11ec3fe83b50389 0x2c3a1dac0c506d2 0x27dc0ba8d851176) (w 0x10a4217843916ca 0x11ec23c84110862 0x16b45418b1516e2 0x33c07f47fd95c6)) (q (w 0x17cc3fe8af09177 0x1a241da860b0bfe 0xb2416b8369034e 0x2c946c48b25018a) (w 0xed63e08a9a818b 0x7c410f47fd818a 0x235441a85c30b7a 0x238447289631292))) (q (q (w 0x7c62d684910ba6 0x2d8a41ac35f0799 0x1ef454e47fd8ffa 0x238635286d4917f) (w 0x1ff41f980c5117d 0x2c00481a4818b 0x1ff664a84fc834b 0x8ca062c77f0189)) (q (w 0x239622f83cb06ba 0x402592c3550795 0x1a9436b4b5b8b52 0x358a62ec4bd17f3) (w 0x2a6a66fc0c507ee 0x26ca679ccdf0efe 0x244c35b4d798efe 0x256c3b389490e6e)))) (q (q (q (w 0x31a4393885f0b46 0x2c1c57186a50c8a 0xd7c58787830f0a 0x31f422b83cd056a) (w 0x1dfc58a8b1b13ae 0x10c420882d7059e 0xda466f8cf3085e 0x217e16080c51ae6)) (q (w 0x2c54685885d0799 0x168c385851490bb 0x217c3bf885c9227 0x1ae242eccf319be) (w 0x6c43b988191a6a 0x2a0a42fc2351a1e 0x67a679c9b307c2 0x11e20cfc1a30022))) (q (q (w 0x1dfc67941a396ca 0x21760628cdf10ba 0x247a66fc4e90b85 0xfc46bc491f9292) (w 0x316062885d07e6 0x28c242ec3b91805 0x1dfc5164c038f7a 0x314685cc0319e7)) (q (w 0x343e3de8a6a818b 0x1a7269ac3ed018a 0x15c00d4d738cb6 0x33226bcc1c71aa6) (w 0x134405380bb0b3e 0x346415e853519de 0x15c33b867b062a 0x116422984571af2))))))))) (q (q (q (q (q (q (q (q (w 0x354c1e783d10bc6 0x33262f9818f038e 0x3412677cd351635 0xc3421b4d798262) (w 0x2dcc6bc4d858606 0x24544eb85ad1646 0x27dc3398159162a 0x2a6c6778a69030e)) (q (w 0x34d40628a6907ce 0xf9c54d8b151aba 0x245669a80c514d2 0x1d9c229833b0629) (w 0x360c3b04cef88f2 0x1eac16d873704e2 0x188a4aac95510ae 0x34340fe882d0b66))) (q (q (w 0x1cec39c88f1089e 0x25244ad882b0f56 0x20c447682db10b6 0x2554583896304e2) (w 0xa4c37086eb0e06 0xda42378d11079a 0x1a842bb857d19de 0x2c5458982c10b26)) (q (w 0xf9c54d8a2b157a 0x275c11b8a690846 0x2c6c3c886730abe 0x2c546ae80c51b0a) (w 0x31453483e71536 0x1954329864d0a6a 0xd44c585cb0c5a 0x5340e480690122)))) (q (q (q (w 0x7448a8ae30bfe 0x61c0c58c0713ee 0x34d455f8b1502b2 0x115c592847883fb) (w 0x16a42d18d3a85b7 0x11bc18a833b0db6 0xf3c1e8869108a6 0x7f41608b1505b6)) (q (w 0x31453483e71536 0x85c0fd46239a6a 0x1b843a387bb0422 0x12dc25e8b0f0e06) (w 0x16b43398b230ba2 0x20b622c83ce8423 0x2594415821113ee 0x23644ac894911c6))) (q (q (w 0x23746828b0711ae 0x2b8c2d681310c8a 0x1e4431185ff16de 0x104421589d71636) (w 0x7f416d8b150d12 0x31453483e71536 0x2a6c58a8d5d1a6a 0x34d40628a6907ce)) (q (w 0x84625e8b0e83fb 0x2bc2311c4590795 0xf9c54d81fd1992 0xb0458a8abf14d2) (w 0x2cd20fecd35018a 0x2eaa418ca59097a 0xb446be485b8f82 0x1c7c5318a591062))))) (q (q (q (q (w 0x31453086eb10ce 0x1dec3c781590b5a 0x7f4305877d14b6 0x219c34842d1818a) (w 0x182c16082d11063 0x23bc54542d183fa 0x1bac433871f152a 0x108c46e48d787ce)) (q (w 0x334c46b8a9291b3 0x1e3c16082d107ce 0x7f4305877d0ef6 0x2b544888b1091af) (w 0x246c165832e91db 0x182c433871f11da 0x1e3c3bd832f8dd6 0xb4446b81fd0c16))) (q (q (w 0x20e6451883885a3 0x260c492801d11e2 0x16a462e8159180e 0x1fec161869115ba) (w 0x2a943c786eb10ce 0x284c5518adf15c2 0x1df4339877b15b6 0x272418b833b0c16)) (q (w 0x2b844f48d2b062a 0x10e422c845305a2 0xda4164847908f6 0x235c23380a91aaa) (w 0xb0e0fe82c10efa 0xee43c78d271829 0xb0452e82c98c16 0xb4616181fd018a)))) (q (q (q (w 0xb0416882c919a1 0x2b5a168c2c303fa 0x1dec3be8a5d065e 0xb0c168878f0592) (w 0x31416081fd0c16 0x29a41f18a5083fb 0xfb41eb8a828587 0x1df452d42c38586)) (q (w 0x298c1658a588593 0x294c3c788670e3e 0x1df452d860b018a 0x7f41618a5107ba) (w 0x1df453a42d1818a 0x1c7c53e8a730596 0xf5c536878f10ce 0x314161860b07ce))) (q (q (w 0xb2e3168d728587 0x7f616881fd0585 0xb0e4cc83f714d1 0xb461f683eb1365) (w 0x205423c42c38586 0xdc1b483e114a2 0xb0c4cc83f114a6 0xaf21eec0c503fa)) (q (w 0x219c68985e500ca 0x1c7c636885f02b2 0x11644de8c5913be 0x298423c8d2b0152) (w 0x29742f8877b0f1e 0xb5c3be8a5b07ba 0x29441b482d5059e 0xfc41f0803714a6)))))) (q (q (q (q (q (w 0xb0c160899914ce 0x26aa01bc0c503fa 0x33e44d1877b11ba 0x34ac208898f136a) (w 0xda44d885ad08f6 0x266c3be89a501e6 0xb0c1f3899d07ae 0xdc0fe83eb018a)) (q (w 0x30746a88c4085ab 0x268c4d684910d4a 0x34ac4c78cf910ce 0x17c43bd89b51356) (w 0x1df44d282d5134e 0x26c44cd8369059e 0xfac1eb899d01e6 0x7f4161803707ce))) (q (q (w 0xcbc50a4037818a 0x182c3c7877d0ef6 0xfac5168a09132a 0xdc50083ed07ce) (w 0x13544894037818a 0x148461788a6818b 0x5d454240f3893a 0x10bc68341fd93f2)) (q (w 0x2b542488b08859f 0xe419a828e85ab 0xcbe2c08b4485af 0xb5a1eec05d199d) (w 0x1cd43ab42d784c6 0x138624484e087cf 0x136a26ec48909b9 0x121c25a44db8912)))) (q (q (q (w 0x12be24384ae896b 0x12ca258c4870961 0x17bc5ae44b3890e 0xaee13282ba8d23) (w 0xaf215fc265057d 0x1ccc3a242bd84ca 0xa3e131828e8e8b 0xa42146c2630519)) (q (w 0x1cd45f7429184c6 0x20561318bbe8eaf 0xa8a39ec72b0e79 0x97415342a384ba) (w 0xa9612e82a4854f 0x127a1cdc25f0735 0x11fc24e449f88fe 0x131e24084c6893b))) (q (q (w 0x1322265c4810995 0x11fc24d44c98902 0x1d3e396874e8937 0x9e2353c72f0d4d) (w 0x96c13d427984b6 0x217e1ec8b2e84f7 0x2faa46bc6ef18b9 0xe0c60248dd82ca)) (q (w 0x23be2438bf491db 0x34b2488c3d9191d 0xf6459f49138c82 0x246e3368d38922b) (w 0x348a26fc72d09bd 0xee460a49558efe 0x2afe12d8b4292cb 0x1a3edc7db000d))))) (q (q (q (q (w 0x1f6400347d38fa6 0x1463f58050800f 0x42a3ecc8030215 0x201c08547eb900a) (w 0x200e43183008217 0xc02402c8650601 0x21cc1cd430190d2 0xe6e43a839a900f)) (q (w 0x1482203c891080d 0x231429048639186 0x21a6464852090cb 0x1a9a290c8cd0a41) (w 0x243435348739212 0x224648586a690eb 0x1de2353c9070d4d 0x24f43bc48c39276))) (q (q (w 0x23264a08778918b 0x1f623bcc93f0ef1 0x258c20347d992c6 0x1fae4ac87ea880f) (w 0x1ffa461c9591185 0x24dc02847ff926e 0x23164a488c480a3 0x20da40cc9031031)) (q (w 0x240c08548379206 0x20be451882e8217 0x226a400c8a31001 0x2544426489b92a2) (w 0x200e4a88802909b 0x1a9a431c95110c5 0x254c42246a792a2 0x1f4e4a987d2908b)))) (q (q (q (w 0x2192402c9531009 0x250c423486592a6 0x21464a18850908f 0x22c2451c943114d) (w 0x250c43948a79286 0x22a649988a890e7 0xc02003c933000d 0x24cc43443019266)) (q (w 0x208e47d882290d3 0x22ca455c8fb1155 0x23ec46848b191f6 0x233647d88f69167) (w 0x212a3edc8fb0fb5 0x227c412484b913e 0x215644f8854904b 0x21023f8c89f0fe1))) (q (q (w 0x2aec00d4841913e 0x14ae295801a913f 0x6a243c4870035 0x11f400d48d19572) (w 0x1226244801a88fb 0x6a292c5250035 0x28ec00d45318a62 0x23ee558801a91ef)) (q (w 0x6a481caa10035 0x2a2400d4907954a 0x242e561801a9213 0x6a486caa90035) (w 0x2ad400d493394e2 0x24ee4d0801a926f 0x6a49ecaad0035 0x25fc00d493f94ae))))))) (q (q (q (q (q (q (w 0x6e4e2801a9283 0x14d200cc0190a69 0x3c29a4943941a 0x5600a8534801f) (w 0x227a29aca291285 0x289c468489f9452 0x11f6505847c91a3 0x224243ac26110e9)) (q (w 0x984353489184c2 0x21ce13088728d4f 0x23ea47bc9fd11ed 0x284448148fb9442) (w 0x241e50a89069207 0x242a484ca091211 0x2864486490b9462 0x24ce5028932921b))) (q (q (w 0x24ea49bca25126d 0x287449e493b932a 0x24fe500893e927b 0x6a4a0c9751281) (w 0x25545d5401b9372 0x25263778d7c9287 0x1af24a8c27119d5 0x2eec1d4495384e2)) (q (w 0x234062495584e2 0xe541c98c2a818b 0xec41d5826f12b3 0x2f04593895492c7) (w 0x5400c8bc292ab 0x145a4bacb15001e 0x12ae38b85a30956 0x25fe0c58181090d)))) (q (q (q (w 0x26860c581811785 0xa424dcc88d0781 0xeaa4e2c2f10656 0x53447b4a099772) (w 0x1c8c28a4a0d827e 0x150c5d74a298b46 0x1adc35c872b063a 0x296425e8a629477)) (q (w 0x16d425f87d694af 0x1a62538c5d30bae 0x1be456a4a898b26 0x338c5aa4aa19612) (w 0x60447b4aa58722 0x60449f4aa98316 0xe146b34aad8316 0x2ac623d847506f6))) (q (q (w 0x83255ac8a50935 0x30a255cc3b705ae 0x171a55dc5b10b5e 0x326c2e34ac3824a) (w 0x494597c1b9164b 0x2f9c1d54b358c76 0x30aa59fcbc11712 0xc525a1c297053a)) (q (w 0x1f5a1c2c38506f6 0xa6c4704b4582ba 0x97412d82d896bb 0x76c0c98110977f) (w 0x1c4074be78282 0xe641e0417d82fa 0x20b25f7c15d17d7 0x328c4a54bf58332))))) (q (q (q (q (w 0x301e3bb83c0980b 0x20445c48b370b82 0x30560b181b31026 0xa3a405c0071015) (w 0xa6c36b4c2f8656 0x5400c890898bb 0x12442804c8f801e 0xa641e14cc980fe)) (q (w 0x2d40498100999f 0x22604488ba99a3 0x2d1245dc62d0b81 0x58c1e04b4582ce) (w 0x33ae4b0881099a7 0x3482677c43908ed 0x11fc2de4d078336 0x24ac39e4d118906))) (q (q (w 0x21c2689c72b10c6 0x233a1bac3751006 0x13442ef487190c6 0x348618e873c919f) (w 0x1b5a691c72f0d6d 0x6544854d2d8eea 0xd141df4d358336 0x97412d82dc9a73)) (q (w 0x1ce424b87e09a77 0x4e640581389aab 0x2382405c04d0dad 0x6e26b3c3470686) (w 0x252a6b9c0730252 0x1a943c586b71aa2 0x171c24b8aba9afb 0x1b4a6c1cd110b82)))) (q (q (q (w 0x10c44ec4d898ada 0x202a6cac4731b1b 0x206c4a7480b8096 0x36663c581b71b2f) (w 0x1ad26cdc53d1a41 0x151c35e4d9d8d4a 0x4543254d9f8a82 0x21a43eb88f50232)) (q (w 0x36341db411598f6 0x151e2a386b48c97 0x348a6d0c07f09fd 0xfc2434d238e56) (w 0x368e03f81b8807f 0xb726d2c58b0a01 0x4944e740298052 0x6400a88fa9b4f))) (q (q (w 0x1cc1704da9801e 0x32941704dab84e6 0x31444a64ca58372 0x345e5188d169b5b) (w 0x874111840303ad 0xfe131803e8447 0x323a6d7c19907a5 0x14f43f04c8f9532)) (q (w 0x1cbc35a4db18a72 0x165c07e4db38e56 0x64244459781a6 0x36de4538c7a9b6b) (w 0xdae1b5836f17d1 0x36e63a982b50dc5 0x6400780151219 0x115c2394dbb95de)))))) (q (q (q (q (q (w 0x134c0cd85e49b7b 0x37062d785bc9b7f 0x370e40b8c910a01 0xb726e2c49509f9) (w 0x1a9414d86b91912 0x372614d82dc9b8f 0x1f0c6e5c7bf16c5 0x373e1c784769b9b)) (q (w 0x1b5a6e8c2930dcd 0x1a943788b5d0ad2 0x2ce464e4dd38536 0x14526eac163036e) (w 0x19a44fc4dd789a2 0x376e44689249bb3 0x197e333865f18f5 0x11b25d2cba510ad))) (q (q (w 0x322435c446d9142 0x228612d82611a76 0x31f2644ccb3035d 0x35646ad8cfd06c6) (w 0xe1c1be83149a77 0x377632f868e9ab7 0x179a6efc7bf1611 0x36d26f0c159096e)) (q (w 0x145a6dac4cd09a6 0x12d42894de3894a 0xd7c15d4bbd977a 0x14326f2c6e70dc2) (w 0x2a726f3c515006a 0x12d42864de98f7e 0x17840ac83c49bd7 0xdfc06880fc9bdb)))) (q (q (q (w 0x37be0b189ea86ff 0x36926f8c8b50995 0x1ce435a4da580f6 0xa841e14df3891e) (w 0x31d43ed8b451beb 0x15843694df797d2 0x152c4ba45658aca 0x126409485c69bf3)) (q (w 0x37f63008b9c9bf7 0x3f407f802f0181 0x3060ac83ca805f 0x37fe33f858f0d41) (w 0x8bc116836101b5 0x380e2bb84e09c03 0x381604b814b0391 0x2934703c7bd149d))) (q (q (w 0x28da705ccf91c13 0x440534e0d8f82 0x354c0e281c702ae 0x38463e08a4e9c1f) (w 0x1eaa709c7bd1499 0x1db41d18b230596 0x35444ae86b50d7a 0x235446d8bd51662)) (q (w 0xb2e24885ad0b86 0x34963b687731a49 0x245c70acbd50b89 0x34943d586b50ede) (w 0x38660c781c49c2f 0x1bac60f87891499 0x26ec69f8a409c37 0x119421581891a7f))))) (q (q (q (q (w 0x56420489fd1496 0xb2c3d18d029c3b 0x51447b818d1482 0x382c51e8e1d1b0a) (w 0x11ec23c8e1b149e 0x5640898e11146e 0x28cc0e481c7021a 0x63c6958d3e8597)) (q (w 0x291c3bf8a450596 0x1c5451f811302b2 0x1df40e481c710ce 0x27f4525860b183e) (w 0x28dc5278e0b147a 0xb2e7038a4d1c22 0x9d414f82a11855 0x23145e983c70b62))) (q (q (w 0x23165ca887b110e 0xe444dd8537018e 0x740a2800f089a 0x1dfc47b89dd1466) (w 0x6340c4867b146a 0x18946818a41031e 0x1a94248865b0c5a 0x291c52286a10d46)) (q (w 0x307c43387150ebe 0x1e445248a3913f6 0x356c1fd838f12ee 0x44c51b89fd1496) (w 0x28f47098159021a 0xb2c7088a4f1c16 0x137a5e9c1c70392 0x1b4c1d78df304ea)))) (q (q (q (w 0x1a9448f887b1a5e 0x34fe39c87aa9a5f 0x246c697895b018e 0x291435184bd0c5a) (w 0x219c38a875f148e 0x11343398a4d183e 0x108c11b83db0722 0x26ec51a89dd1482)) (q (w 0x5245548185031a 0x28fc5d4814d141a 0x71c089815917a6 0x292451c89fb0392) (w 0x1e4470d8e0b147a 0xfec1c78977149e 0x27f452582cb1ab6 0x384a165ce11146e))) (q (q (w 0x293c165875f8c16 0x1d7e3af8a4e8597 0x1abc2c18bed0f55 0x32444ae83af0a02) (w 0x236c5ea87e716fa 0x12442e188df11aa 0x256e38a8a449237 0x28d41c8891b9236)) (q (w 0x1e4423a841119d2 0x104448d4a0d8b5a 0xe4469e85ad0f22 0x292c5068459146a) (w 0x246e51e806913fa 0x246c506c77f1465 0x44c7038a4d183e 0x28dc5278e0b038a)))))))) (q (q (q (q (q (q (q (w 0x246e3af82cb1c22 0x238c46186a512b5 0x291a4adc4bd0baa 0x28cc1c8895b10ce) (w 0x293c3c88c1f0efe 0x1d7c2d68e0b147a 0x246c0c38a3502b2 0x1f4a3afca4f1c26)) (q (w 0x170c27e811f097e 0x238c4738b891922 0x746a981591646 0x2aa4418491b8b5a) (w 0x1dec52284911236 0xfe43bf888f1466 0x27f451c89fb146a 0x182c3398069034e))) (q (q (w 0x1d7c4ee87bd149a 0x382c51e8a4f0596 0x124427e43f99c22 0x3244447c4bd1063) (w 0x1c544738a47148a 0xfe40ba8b2310ce 0x1ef4526860b183e 0x28f43af89dd0ce6)) (q (w 0xb2c0348a4f1c16 0x1d7e02c84dc87f3 0x246e2f185e50cf6 0x356c06383fb1189) (w 0x26ec5fe87fb0262 0x1a8c31686570aae 0x27ec52585370b3a 0x1e444fe8a491472)))) (q (q (q (w 0x113452386a50722 0x137465e800e8ff7 0x23143fd89dc918b 0x2444bb8c270312) (w 0x1540c188f7003a 0x17cc525891b02b2 0x1fee51e8a450922 0x23162f981891731)) (q (w 0xfe452085f310cd 0x25943fd8a3492b7 0xb2c5278e0b12b6 0x1dfc519877b0be6) (w 0xfe45208e11146e 0x15bc43384dc8597 0x177c35085e300c6 0x196c16547fb8be6))) (q (q (w 0xfe45208e0b0ff6 0x29a165ca4f1c26 0x16a42ce8015001e 0x1fee02b8d8e87f3) (w 0xb2a4adc73f0ed5 0x1df470442cb9c36 0x178a165c2cb147e 0x1b7c15e4977831e)) (q (w 0x290a36fc06506be 0xb2e1658aa9997e 0x11e25d4c18f0bc9 0x15dc26e40f581ea) (w 0x2fb62f285e317a7 0x34be0438185038d 0x291a6c7c1751645 0x722705ca3d0de6))))) (q (q (q (q (w 0x1272709c1c500aa 0x2c7270dc7cf114a 0xe9435c4b7f96fe 0x1a143714e1d8b86) (w 0x2c9c70e4e1f8dc2 0x2dcc62b4e1d9712 0xd8c41a4e21963a 0x6440cb88f6906b)) (q (w 0x1cdc2c187669c47 0x2b0e2488ac29c4b 0xaf2713c4bd0bad 0xc8c6894e2980c2) (w 0x57c0b487de9c57 0x38b663d852114e2 0x38be3c7877d0c21 0x38c62eb8b810da5))) (q (q (w 0x2f42719cb810dad 0x1dfc7044e358922 0x32fc67c8a429c6f 0x2cc45ef8cfa9c73) (w 0x38ee0b28d9299f7 0x8ca71ec5a30ed5 0x1c24523405d80ba 0x1d1c39b84df0ec6)) (q (w 0x1eac2a481d1039e 0x356c10081fb0f76 0x2f54417896112ba 0x108c56188df11aa) (w 0x27ec52582350c8a 0x1e4409589fd1472 0x38fc62189ba9c7f 0xfbc526877d147e)))) (q (q (q (w 0xc5c22c89dd0872 0x115c5258453062a 0x38dc51983d9146a 0x38fe4fe82cb132e) (w 0x290c71f8cf91479 0x28cc1f78a4d197e 0x38fe16589971c6e 0x293471f877b1489)) (q (w 0x265c71b8a3307de 0x137271fca4f0596 0x66c71c8709184e 0x17c43c785e30bbe) (w 0x38fc32d86731482 0xfbc5268cbf1486 0xf6451a845913ba 0xb2c4cb8e371466))) (q (q (w 0x38fe5e785c29c73 0x18438480a90579 0x28d43c783cf079a 0x28cc1f78a4d07b2) (w 0x38e416589971c6e 0x13f40d685d49c83 0x387445c88e3035b 0x291c24886a5097a)) (q (w 0x1bac38a8709148a 0x29042d68607147a 0x290c3be8a3f0be2 0x28cc1f78a4d197e) (w 0x387616589971c6e 0x1b844ee832f0461 0x12dc32d86730816 0x2c8c6ad838f057a)))))) (q (q (q (q (q (w 0x11d423c80a90baa 0x12442e188d51662 0xf34522815900c2 0x292c70e877b079e) (w 0x28f471c812b13fa 0x17c452085ad0c0e 0xf6451a877d147e 0xfbc5268cbf1486)) (q (w 0xb2c4cb8e371466 0x32440d6432f9c82 0x170c46a88db1662 0xfa450641ad8b5a) (w 0xcbc51b83f5149a 0x171a165c2cb132e 0x163c34c432f8922 0x168c3504a0d8cf6))) (q (q (w 0x185c30e85c0997f 0x97412f83be8c3b 0x38de0b585d49c3b 0x11ec23a840d1029) (w 0x205659b8944881b 0xf0271cc3910755 0x1dfc52a4e418882 0x2cd61248b349c87)) (q (w 0x18ec592cb250365 0x1a72722c1250492 0x1372314c6270c52 0x3442723c7250e22) (w 0x48c0d94d118c72 0x49431d85c69c93 0x2a8c6188d109c97 0x120c2408ac10efa)))) (q (q (q (w 0x38da688caa71863 0x1a72726c4830902 0x2f1c1d54e4f8c16 0x394e3de8ac09ca3) (w 0x1a6260ac2351829 0x172a72ac5a30bde 0x2aaa72bc1530952 0x16a434f4e598f86)) (q (w 0x397626786e09cb7 0x8ca05ec0bd1691 0xeda2bac6a10aea 0x5640e0440d881a) (w 0x397e3c88b7c9693 0x4c41d54e6191aa 0x12142408c5c9cc7 0x37ae6f38dea9ccb))) (q (q (w 0x23aa733ce5f10ed 0x11fc61c49b99372 0x16543504e69890a 0x39b63f389189cd7) (w 0x39be2f185770bc9 0xeaa738c60b0389 0x2e62739cb7d10ee 0xf641e04b998be2)) (q (w 0x39de1c881631ceb 0x13f2732c6f71cc9 0xe444614e799922 0x39f62268e769cf7) (w 0x121424183910ef1 0x18c2f14e7f8f22 0x1c8451c4e818bbe 0x3a1641b888a9d07))))) (q (q (q (q (w 0x3a1e0e380590bc9 0x3a2603085f50bc9 0x1df43bd87fb1779 0x3a2e004870f09aa) (w 0x120c746c12b0b85 0x2e247218e8f88fe 0x1ec0db4e9191c6 0x3a5604582f29d27)) (q (w 0x1e2a74bc4230755 0x3a141e04e998dfe 0x1bec3c5421f843e 0x1f741764e8587c6) (w 0x12ae04b84aa8fbb 0x170a74dc67f0d35 0x230c4424e9d9ca2 0x2a7c7328ab29d3f))) (q (q (w 0x390a750c71f0e12 0x3a8e48e8b271882 0x2a7c5578a391cca 0x1e3c67c87150e42) (w 0x121423f88671566 0x2ace7298abd14de 0x38da732c7210f1d 0x2a9c551899f1d22)) (q (w 0x2acc2f885fd0c16 0x120c2408e53157a 0x3a243734ab394de 0x3a2638784d11bca) (w 0x2aaa748c5f51739 0x3a445538ab31862 0x2abc7518ea09d23 0x1e3c39087151472)))) (q (q (q (w 0x2a7c537848508fe 0x17e46884e919d22 0x34467488ab31556 0x2b02748c0b90201) (w 0x390c7478bd51cfe 0x267c537877d1546 0x99c17a4a6f9a22 0x2af45598e589a23)) (q (w 0x99c3604a6f94de 0x1c9e16087269567 0x145a721c4dd0bbd 0xac41784e598b46) (w 0x3a8604681c69cff 0x1dec55e4ea38316 0x251c3c54ea59ca6 0x3aa61d088c29d4f))) (q (q (w 0x2af2755c60d1709 0xf3a618c7c31862 0xaf2756ca6f031e 0x33dc34284dd170a) (w 0x63c2f185e50aee 0x3ab41ad8a6f0bf2 0x30c455387c3157a 0x2a9c537818f07a2)) (q (w 0x120c2e14aa79862 0x39a47414c3188fe 0x30c2734c6eb155e 0x2a7a618c60b0fa2) (w 0x7243ea806909fa 0x17123eac47f0902 0x11fc24181310c8a 0x270c0a287d49d07))))))) (q (q (q (q (q (q (w 0x62c0c0847d1d06 0x245c6288bd51862 0x2b0430586eb1cd2 0x3a945378aa71556) (w 0x1df4551877f14aa 0x2a9c555860b0f1e 0x2a9e05085168fab 0x1f563ea8e531579)) (q (w 0x1e3a555c0591751 0x2840e34c318e1e 0x3a9a734c6091ca7 0xa32741c3ed164e) (w 0x10c44e14335866a 0x24e049850e9387 0x14346f385530969 0x3a9e0958b469d4b))) (q (q (w 0x241a756cb510785 0x2b8400a800f0032 0x4ec0a289069d5f 0x2e861bb8ba09d63) (w 0x3ace156837905e5 0x145c2bc805909c1 0x172425a45178a1a 0xb1427e45c9807a)) (q (w 0x2eba75ac8d7097a 0xa8a75bc4470896 0x3ae636986d7069a 0x3aee08f81330fbd) (w 0x3c00a80191275 0x166400a4ebd9362 0xfbc3c54ebf8b1e 0x3b0e5a883c09d83)))) (q (q (q (w 0x3b165988b3702d6 0x3922763c4090629 0x61c06c4ec9846a 0x16e1ee83cb00b6) (w 0x72206cc9590755 0x2e424acc0a10c06 0x333c13c4ecb8e0e 0x31d43ed884702ee)) (q (w 0x13c2ea4ecd97d2 0x25144468b310786 0x1322767c177129e 0x1f8c5914ed18ac2) (w 0x3b566cb878a9da7 0x16b44a44ed78366 0x235c5c085d69293 0x1f045174ed9897a))) (q (q (w 0x1fc25e86649db7 0x349e69389648ccb 0x28aa5d8c19b1761 0x3b7e3bf8edd8f7a) (w 0x96c770c4910d71 0x3b7c5174ee384c2 0x3b966cb81b89dbf 0xf0a773caab038d)) (q (w 0x1df45094ee9902a 0x3bb62d688c29dd7 0x3b72777c2450371 0x136a778ca130efa) (w 0x702779c6e30af2 0x2e4277ac18b0116 0x9fc17a4ef79de6 0x283c7308c569df3))))) (q (q (q (q (w 0x1e3c3bd860d143e 0x18e42d6826104be 0x2f847714efb9de2 0x283c50f8a2311ae) (w 0x97438f87150e12 0xf6c3c5425d8dd6 0x307c77d8a1a9447 0x3bc412e87bd1456)) (q (w 0x32ba12ec7bd1456 0x98412f83eb1cce 0x1aea733cedf13fe 0x2df46a883af0f42) (w 0x237c46a88db0fce 0x98412d825f0b86 0x1e3a3d0cedf13fe 0x39842e04efb8c0e))) (q (q (w 0x283c77d8a1b0c72 0x27ec39087a10922 0x97c3bd8a1f1cce 0x27fc09585ad04c2) (w 0x3bc412e89931dbe 0x2f543ce85c08f43 0x32bc43b887f16fa 0x4ac3d08a2b07de)) (q (w 0x3bc42d6825d1326 0x3b7c4ff826104be 0x1e763048ba684bb 0x336a3d0c411075d) (w 0x2843074a2b8c12 0x311a307c1c50382 0x2efc1d4843906d2 0x223443087e71c3a)))) (q (q (q (w 0x27fc1eb825b04be 0x9745174bbf9dbe 0x336e05081c284bb 0x387634e85710d45) (w 0x1a8a730c7971185 0x3b8a733c5a30bf6 0x1e9435d4ee38dfa 0x236c3f38d51075e)) (q (w 0x1244095832f11be 0x286c4c98a0f0c72 0x17e42fa8a2f143e 0x1e3c509877b0be2) (w 0x96c12f87210efa 0x285c76f89ff04c2 0x1fc450425b84ba 0x283c24886fd07d6))) (q (q (w 0x17e42fa8a1f1326 0x97450b878f0ef6 0x3b7c4ff825b13f6 0x27fc1f58cae84bf) (w 0x17e44b242619dbe 0x2efc50182611326 0x283c77189190fce 0x1c5438f8709143e)) (q (w 0x97450b825f0dd6 0x96c4fd8edb140e 0x2540e4425b9dd6 0x97e0c1862084bb) (w 0x1d8c3b5857307cd 0x15ce2d48d4484c3 0x1a82450c5ef174d 0x167435149938b52)))))) (w 0x28bc12d8edc93f7 0x27fe208847a84b7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,732891937394475107831146151941),(23,62871669684270893469147278),(27,15099961385),(31,108312969494662),(40,128450951049373550557331463),(45,7600914342913118437519),(46,8191210144476133769351),(68,7674750854955969683591),(73,65289669010057028514750597),(84,12953510063),(91,7674638263315883761806),(94,544759511306613043529272934533),(96,104465886920727),(98,8523409190730717143175),(99,314292731255246468189317730161955249549109068986220561),(108,3434459051264638490172088500874360307222364164),(121,2150183033198643116711202311913476),(122,869299191419101321),(124,7674534665130284777605),(133,129660319644891343849947155),(135,7010478902823754031246),(138,1382790497486574173689316830798016512346079236),(141,1906761925468508367274303178326035),(156,1703885830509216145507382959587332),(161,12654934849062871531528),(170,136902620119112),(190,1744450650320982405170890815881220),(207,963870386419859607),(209,8633945517992719958175),(210,963870386419851397),(214,2109586026038976586993339275091988),(221,1071982620496699568),(222,99135754491495030840434705),(245,13171443683126738976776),(248,16783410208714565355257269412828520470),(254,819742001922236439),(264,9150620954450769551431),(271,1906700024235119248655621244010518),(273,47525620721578901624694724067850338318),(301,35),(302,972870438513442949),(303,8523368657784314994835),(304,1062977070844739758),(316,10773348923201055662084),(317,10773348927599370608644),(324,1540278907021221919),(326,810742502202318980),(327,1026915284316102788),(328,1026919682631049348),(337,10846928735012546469894),(338,10847144907794660253702),(339,10847144912193109417990),(349,819750800968704134),(350,1035923583082487942),(351,1035927981531652230),(353,1116991673835397161),(356,136901277941812),(357,11274756136),(359,12953493677),(360,1116976274297233449),(362,1026930674525446213),(363,125355601207437),(365,106115154436246),(384,14794766160564486242338),(400,123709823844433),(407,12544240884268099248148),(410,810740302977540228),(425,972869339001831559),(437,122105418783587037975224354),(442,262462633281657466569179283472),(447,936844940431990924),(450,8633945523490613641361),(461,14905230450026009223186),(474,136352327770232),(494,113260906021007),(499,131407076245678),(508,579423948506633073266473107593),(514,1270082716897075218),(515,124826092160020613624643610),(518,8633945524590393647252),(530,127008962560166),(533,8633945525139679756445),(538,8633927506343123763357),(560,67102467358087024028598414),(566,89765140462371964467937312),(574,80273342496835),(579,887298196832829572),(580,896305396087570564),(589,11953868503918762827780),(590,11953940561512800755716),(591,11953940565911115702276),(597,8449622214435878936709),(599,954875284611965060),(600,1026932878649892996),(601,1026937276696404100),(602,1026937276964839556),(611,12027664488512367419398),(612,12027736546106405347334),(613,12027736550504854511622),(621,963883583378350214),(622,1035941177416278150),(623,274853821881965740856030101538),(624,1035945575865442438),(651,591805464962424588981524570308),(656,15053020595190753755202),(658,923326993851793540),(661,932334193106534532),(664,986377388634980484),(666,119860593524899),(675,107598235323386772811522116),(679,130857454641328),(690,13208337187768711651407),(697,1013428677843869841),(698,68010268680582949835628694),(715,932341890560434316),(725,589330793883496443754443243664),(735,28413151353713249686683668),(740,1026942224767164565),(775,614085967227608355171441229972),(782,1531276106215890964),(784,1040450275608436886),(785,869295344537821334),(788,123709756735643),(803,8486358058452787724441),(805,7121258454154327588892),(815,14610298741271156064322),(818,255044967753976253774043537433),(834,1121523314164293729),(840,1013428127551529110),(851,1751956336851836994),(877,1062976519612530855),(879,131404995559591),(915,9150634525732254580777),(926,1639378441399271468),(930,130307430383788),(935,1648378493358686254),(939,131407076188334),(940,1121523316177813670),(942,12952526909),(943,1035941177416278153),(956,1927607717301207090),(974,123709823721625),(976,11364045558875070693396),(999,14351864145614343290884),(1000,118757524684821),(1001,14499438098204019703812),(1002,1253443),(1003,14647012050793696116740),(1004,124824616366432827151122451),(1005,14942159955973048942596),(1006,8560158541698083135652),(1007,15089733908562725355524),(1008,126034501659974905484714052),(1009,3514711),(1010,3514653),(1011,3547445),(1012,130869356172006858332340249),(1013,126033542186047456325828627),(1016,3350793),(1021,127558852092039),(1022,257517220870620737397615394824),(1023,3481873),(1024,3547409),(1025,14352044302795457003554),(1026,14499618255385133416482),(1027,14757656497436332810258),(1029,13208337187768711176199),(1030,118476722705714804257079302),(1034,3088695),(1036,3514649),(1037,3547417),(1038,3186971),(1041,3318043),(1042,3350811),(1044,84930433299070833855250452),(1046,106115154305174),(1047,3547421),(1048,99135754586077220420763656),(1049,2941225),(1050,16040517807),(1051,3514655),(1052,3547423),(1056,3350817),(1058,3219749),(1059,3252517),(1061,3350821),(1062,3186983),(1064,3252519),(1066,3350823),(1069,16710639668),(1070,118209782243481),(1071,11363577188362450542617),(1072,3547433),(1073,14352044320389790793794),(1074,14499618272979467206722),(1075,16711999704),(1076,14794766178158820032578),(1077,1121496371095347241),(1078,15089914065743839068194),(1079,12953444519),(1080,12433582936723997425730),(1081,1787985133870800962),(1082,1837524729771876418),(1084,8633945510295266107537),(1085,3449141),(1088,1026930671908069381),(1089,2548009),(1091,3449143),(1094,3547447),(1095,812120101643003631273360564232),(1096,1819510331262394434),(1101,3187007),(1103,129202415255684),(1104,123709823836361),(1105,3252549),(1107,3252551),(1108,3285317),(1109,3318085),(1112,3318087),(1113,3318097),(1117,1531345375045763092),(1118,1053948427959181474),(1119,12885893184),(1121,1878068121400131634),(1122,123709487833241),(1123,9150454355905482080376),(1124,1945622115810689074),(1125,136904701649111),(1126,3318109),(1127,1040453574210543817),(1128,80273342496875),(1131,13208332683068834390054),(1132,309515538334606165947242061853),(1134,12618036865012607475737),(1136,13208364209916567396390),(1138,999899734335545494),(1140,8412535051706494820393),(1142,1071967223843987592),(1143,8634089655173444591813),(1144,3189150858733221330172583010611119795462086660),(1147,756685010740740136),(1149,1026900988382969956),(1152,3514721),(1153,900800198816596040),(1155,954843394345042004),(1156,864771401797632064),(1157,80273342496892),(1158,963850593599782998),(1160,3136194219649335025689),(1161,309521885785468468857410125844),(1162,25691961310803128658108438),(1165,69521536635570077278847113),(1167,3449191),(1168,3481959),(1177,819735405523927094),(1179,1035908187637710950),(1180,12655029431252921384989),(1181,684627416702812184),(1182,1008886589873487968),(1183,810728206269186100),(1184,657604719426961424),(1185,75261388078547860724064278),(1188,31133566489239492302766102),(1192,7221300422609028972431230869250068),(1193,107598382910851808959569961),(1194,1032473428561865710277509947433),(1195,1067447680156934276),(1196,959377232891158676),(1197,1044961021591658672),(1200,3383679),(1201,3434459051264638490172088500874364156452700166),(1202,8486475169635688054937),(1207,5608458756888971116553),(1210,1117012568181407864),(1211,999917878961954969),(1215,7268841412844082880644),(1225,123709958062225),(1232,9150409303414520447096),(1244,12654745688531666354198),(1249,869298644078583836),(1250,574473093641759578005508784260),(1266,711649014467035166),(1277,123709823844557),(1279,12953452605),(1284,13909115278344526905364),(1286,8302025743849005637833),(1297,1693419987324559413),(1300,8302007721203017785480),(1301,1013420428419604628),(1309,3969674219586581375372662935562599130225475618),(1323,8486403092793753395252),(1335,1491011),(1336,8052963392049551181626759792738308),(1348,1013431976714764495),(1360,1026930674525741161),(1362,215420307399721715249061290004),(1363,70125667467947571225632921),(1364,15033761832),(1365,7969961814377993674887),(1366,6752319063033396625460),(1368,8633945524590527922321),(1369,1062977070777794597),(1370,14315051745353585434628),(1372,68916889132202542184505492),(1373,2150145892881844370974053398265860),(1375,28317776298905680239081928889019472716925268705284),(1377,102762421323924269040902169),(1422,12618036868861838114889),(1423,136904768675993),(1424,99517413433477),(1425,1540282755446382614),(1426,227806659411186194648897077268),(1427,3416421),(1428,1860038328989564950),(1429,232759024105024499357919133704),(1430,93090424327065744601137177),(1431,227806659411186194648897060872),(1432,3383639),(1433,1535775307192647702),(1434,29319587378422851043532808),(1435,3383607),(1436,2547993),(1437,10367349423391681953814),(1438,153521491862242315378102550548),(1439,126033652947595385855451156),(1440,3416445),(1441,17614360195764927671581866039235985412),(1442,119988322814686348131360772),(1443,84628017358724685541613588),(1444,84122572750871),(1445,2810137),(1446,1265563178176757782),(1447,8302039248048467902494),(1448,1540282755446104086),(1449,11437260579666835972118),(1450,93694961032856553415680031),(1451,1531274456680013844),(1452,127005875159175),(1453,1013406682913538184),(1454,108202919607636520111366185),(1455,93089501971846011145134105),(1456,945894392933638166542572634174),(1457,12147720312),(1458,8633945526239057166495),(1459,13208364209916567396422),(1460,8006751685094735937600),(1461,1121515614495211592),(1462,1121515614495309896),(1463,977365239832772680),(1464,977347096280104984),(1465,2810197),(1466,2531613),(1467,12654903335411828523040),(1468,1544781406935744532),(1469,3468379745758919294996),(1470,1860053722890649650),(1471,7261949420530040974526888299511846),(1472,2941271),(1473,2548021),(1474,136903694819497),(1475,13134550210373355077668),(1476,3416405),(1477,11363739315200122454036),(1478,1866130252360779871084523250941964),(1479,117658348388447),(1480,1044962120432017577),(1481,8560329699926144901289),(1482,3449173),(1483,1866192158128120523177374324523020),(1484,1121520016703086742),(1485,8006751703237483102272),(1486,16711876809),(1487,12986944727088527310875),(1488,8633945523490613698722),(1489,12953551017),(1490,10957645233750387605542),(1492,972895730301067417),(1493,16711122996),(1494,9150274193224595308596),(1495,2150158270771006118241827568320546),(1496,118209782292615),(1497,16643981409),(1498,136902620020788),(1499,109959216431156),(1500,3088693),(1501,13134550210372348305444),(1502,574473094970082794893887996036),(1504,3416373),(1505,1116972980930379896),(1506,10367340416192292995092),(1507,2793781),(1508,210474592166826171374978236436),(1509,977365239832690760),(1510,1925241),(1511,12581165904211053658180),(1512,257522057164249056065618214932),(1513,1035950523265114246),(1514,3514709),(1515,1044941227764777096),(1516,127554691555464),(1517,3088725),(1518,8302007728899599098006),(1519,3383655),(1520,2941285),(1521,13171443699621292458022),(1522,110512261324936),(1523,968373436358566035),(1524,14905446625006743552034),(1525,11437260579666835718163),(1526,8486475169636828758150),(1527,11437260579666835742739),(1528,1071984268623323333),(1529,127005875314838),(1530,118210453495967),(1531,12953567401),(1532,13208337187768912887846),(1533,36572293687334791498874900),(1534,129756332302511),(1535,689133764974657566),(1536,703187724824897537175839735820),(1537,1335417),(1538,3088681),(1539,11437355158557612761110),(1540,905329639316308104),(1541,3121461),(1542,3121509),(1543,136903559659604),(1544,7969898747490334834833),(1545,972888030699503761),(1546,1866192152083048680727911529127956),(1547,2793769),(1548,2531625),(1549,93393356740225405496377380),(1550,128150748948012475185659933),(1551,136904768757913),(1552,227806659927695028712764522516),(1553,11363568181163262910484),(1554,963857191877664901),(1555,123709555400911),(1556,2150158270771006118228631549427716),(1557,2150098843603384418178676142686212),(1558,11363464596172743024676),(1559,1026918033095172228),(1560,136904701575369),(1561,12581147876616525348872),(1562,11437260579666835972134),(1563,1396151622304178214),(1564,107598235323386771133603881),(1565,2810167),(1566,12544222866021097578525),(1567,10201341976),(1568,107598124629397786098835497),(1569,1053948427959025821),(1570,8412616123095850721344),(1571,106115624206397),(1572,1540282755446382662),(1573,8781704148957202612428),(1574,1400671166997774358),(1575,12654718666383810674710),(1576,3514697),(1577,8633945517992048844957),(1578,12101681162682389569606),(1579,12544240884268099321929),(1580,810733700538114069),(1581,12581242475300793319484),(1582,108202698242201285109932073),(1583,15347943288499343622152),(1584,3579082729299831734292),(1585,106115489980583),(1586,841892317396752659698623479828),(1587,130857723297873),(1588,8781704148957202350252),(1589,99135643779503741924089881),(1590,8412616116498780954676),(1591,8412616117598292582454),(1592,70730683680981960566825122),(1593,11363577185613537116185),(1594,14610298719827390726178),(1595,11437427216151650689062),(1596,99135754459968184181399577),(1597,14610298737421724516418),(1598,8633945525140149616802),(1599,999920078253449373),(1600,227806659927586938473215590408),(1601,2531609),(1602,136351589531748),(1603,7379400237759766667285),(1604,127241508693904909555367944),(1605,864791196093325337),(1606,93090424309049696622772249),(1607,981897982156210240),(1608,3481929),(1609,12138209819673881657352),(1610,1481731012152557588),(1611,756683907134595081),(1612,93694038668630719277031449),(1613,2793753),(1614,11437233557518174904345),(1615,136897519493157),(1616,2810165),(1617,3481897),(1618,2109509262572796317218077564633096),(1619,1265559329550417942),(1620,215427259092119380839597547540),(1621,1540284404713824326),(1622,215426352397754669868924583958),(1624,869298094457454622),(1625,3449113),(1626,12885917793),(1627,6715326459403781218327),(1628,10367322400144314630164),(1629,11437233557519181594646),(1630,1013430327178879174),(1631,123709958062281),(1632,1540278906014556182),(1633,14227873876),(1634,84626873647068671813681157),(1635,732891031327367257607480066056),(1636,812120101569144593535388164121),(1637,732891031327367257607480066073),(1638,3579060210201176481821),(1639,93693817303195486557224967),(1640,7674750854955835465861),(1641,93694038668630720082337817),(1642,136904768561305),(1643,8597223188624259342486),(1644,936841641494454414),(1645,7969898756286629200020),(1646,7084252354570109820981),(1647,102761830983071316857487369),(1648,15200585535083281694788),(1649,11474145060614866092052),(1650,130870057148278909912268836),(1651,2924887),(1652,104465886863513),(1653,3137817),(1654,26297162157928486757777439),(1655,106115489988671),(1656,732891938021731965830582026265),(1657,12148039800),(1658,8302003217603390636168),(1659,13356163207),(1660,16711950537),(1661,124825649627337670324174870),(1662,8633945525689905332369),(1663,12544348967910376710164),(1664,12544348967910376710169),(1665,31133234447846165530722324),(1666,12544348966810663755796),(1667,9150553435095270719608),(1668,841868142865338988141386137620),(1669,1482915),(1670,17613853160286055090968586459025743899),(1671,12080586804),(1672,1044931881915711525),(1673,37480722203628425615786028),(1674,900799093062967305),(1675,869298644079460476),(1676,972895730301067411),(1677,972895730300936327),(1678,136904768757975),(1679,881516070503235676836121051156),(1680,1639378441399271473),(1681,1603340298196131876),(1682,309517654471344368206515503124),(1683,8597155634077945364633),(1684,12281241623),(1685,8633945521841279090845),(1686,13208337187766832357414),(1687,972864940955279495),(1688,2535603289261842429467073706270749),(1689,136904970149960),(1690,968374535333118076),(1691,703177750965524787600768081940),(1692,93693817303195487094300710),(1693,8633945520740827914385),(1694,1053948428294570143),(1695,114852565098902885036040252),(1696,841868142126996347231526092820),(1697,123709958062287),(1698,1013428677844271263),(1699,136904701649049),(1700,1013428677374484637),(1701,123709555318941),(1702,1013431976647655581),(1703,1013430327178879133),(1704,3481957),(1705,118757524684933),(1706,126035128849273411609469005),(1707,1535775307393654806),(1708,8633945524589118611601),(1709,1053948428160475298),(1710,1053948428294742178),(1711,127558852329543),(1712,127558851551271),(1713,10201538584),(1714,3088727),(1715,13208337187768912715823),(1716,855787295844065437),(1717,136349643415576),(1718,16644243480),(1719,103366240837765),(1720,8117414171977157157012),(1721,84627943571740694122012677),(1722,1697907642758479892),(1723,1035937873579024425),(1724,12544348966810663952413),(1725,14228070484),(1726,36573991008493446671826980),(1727,13422764104),(1728,15436030054),(1729,56494340006368608041272482465790869508),(1730,103915929854108),(1731,12214804534),(1732,108202698242201286787850310),(1733,1117021912418426921),(1734,869298644079050780),(1735,12617996332616766644255),(1736,3468402264857574031380),(1737,3394592769461463466004),(1738,7121298995898701807644),(1739,3088665),(1740,36573843218329037118291976),(1741,1639378441399312433),(1742,13134568226422474448964),(1743,13134550210374026240036),(1744,99135754491495030974652441),(1745,84627500849882925092773908),(1746,99135754568056224505602065),(1747,8412417914134711181333),(1748,8634103167071704154212),(1749,732891939054749633958316810245),(1750,3088713),(1751,968378385771577503),(1752,126034354072506568654069837),(1753,1603340298196131908),(1754,579421832775745762476176982148),(1755,12064648055249806393410),(1756,127558852468911),(1757,981902380337037398),(1758,869298094457880751),(1759,972895730502393991),(1760,1531274456948449348),(1761,10367538587771379154952),(1762,99135754586070623149162501),(1763,2109625644955752467122372967956488),(1764,732891939128536614101445804040),(1765,12147687521),(1766,1482849),(1767,106115624304785),(1768,127558852591655),(1769,13208332683068297371689),(1770,16926990787607296603267080),(1771,70126220906306276918108296),(1772,86869740888159),(1773,2941239),(1774,8032705744873831698109764559454240),(1775,15301640289),(1776,122060219670551),(1777,70125667467949770584162437),(1778,8560329690579020873862),(1779,8560262142083443769477),(1780,12885696576),(1781,574473094970082798742581878982),(1782,6288096687799387791154188489515046),(1783,7895918079571503816727),(1784,15053002578593220976646),(1785,107599010100150317097787465),(1786,93695551301644764265496583),(1787,231979223474086450316355096171151171724534633090662404),(1788,9150566960191495512184),(1789,12544240884268098854917),(1790,16711852233),(1791,1013428677307343007),(1792,67102983763327300746215558),(1793,1035950524204638342),(1794,972888032578576517),(1795,11275280424),(1796,16644374568),(1797,8486403086198965608488),(1798,105564391579688),(1799,4381525421418350378097667254435984),(1800,11274821672),(1801,118757524668551),(1802,15827720793143261036564),(1803,63140865368410444705342629295335899156),(1804,972895729294188692),(1805,2028429149014349121198275170451460),(1806,123709823844559),(1807,1121527164670107745),(1808,255046176938135870873455444041),(1809,6752265023136403062824),(1810,130853695758417),(1811,12618036868861838041110),(1812,1035923583082487959),(1813,37480722203628425615786021),(1814,3813571724292565617873350145786860462323998724),(1815,9187523506980571906200),(1816,272378244514564324466885181462),(1817,12654934865557425012774),(1818,257522057164249056065953759252),(1819,12617964804669589348377),(1820,11363464596172743024660),(1821,3394592769461463490580),(1822,1062977070509400240),(1823,267426484283635822124312592404),(1824,11437274090465718059030),(1825,69521425955105635424600198),(1826,29319587378422851043532822),(1827,9187528000683587739782),(1828,84626873647068672082255894),(1829,12544222866020157857817),(1830,1540278905813262361),(1831,1121520017173348505),(1832,12580949705037439189012),(1833,972888031773270166),(1834,1013431976714756297),(1835,8117540287063193264261),(1836,8560302678878136598664),(1837,123709958094993),(1838,1071984270166843593),(1839,1860055372158091314),(1840,1878054926790836274),(1841,93090424327065744601137181),(1842,16711876777),(1843,123709823819977),(1844,1013420428419604630),(1845,1013431976446255249),(1846,2924853),(1847,118761685901462),(1848,1121520012542263444),(1849,302086991293749620346058063892),(1850,93694038664126020943290390),(1851,11437260579116945760281),(1852,15680200877151237996552),(1853,15385134050509878386741),(1854,1396146124611641369),(1855,8560329682331811217544),(1856,122060287959175),(1857,1607851594404503593),(1858,1693419987123232809),(1859,972895727280898183),(1860,9187518998432269648040),(1861,1121523315305422983),(1862,12544168821175362166809),(1863,1531270607046877209),(1864,7674768869354344947848),(1865,84627500849877976820662289),(1866,8560081976655523029127),(1867,93091900048575593386844180),(1868,1693419985244192809),(1869,8302025743848535875743),(1870,210474592166844187422956601364),(1871,1400686560898859058),(1872,972888030699503751),(1873,972888032712794247),(1874,586853704731496090487578239174),(1875,693272719272588296477942743065),(1876,126035018141776923609833493),(1877,136902687924377),(1878,846844682090599971607034511382),(1879,981901280825409620),(1880,7822126636516986896468),(1881,1044962118888398984),(1882,59489605699247644798192750719882567717),(1883,2150158270771006118244576951369762),(1884,7261830578286269596025549368918022),(1885,123615801299355078483943430),(1886,981897982155882520),(1887,8634089656273023344775),(1888,1693419987324543001),(1889,846844682090599974905636642838),(1890,124825059254943575884357657),(1891,8633936517940425097378),(1892,84626873647068122326442006),(1893,1040457421293019305),(1894,1900373798425918812705989290977632890515336705685357477892),(1895,113944468601473584639393799),(1896,12027736547755672788998),(1897,1932095923027615766),(1898,154489504727096),(1899,36573843218329037118291988),(1900,31133566520765789206003734),(1904,107598235323386772274618404),(1906,13909097250749998596104),(1907,7969961814377993781383),(1908,13909097263396060184598),(1910,15385134050510214176818),(1911,84626873538978432130621448),(1913,70126220897290830721892486),(1914,824251650810216583),(1915,574474001590606476477851811974),(1916,8560081978854747472005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677558,get4 s2677558 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677558 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22423eac7d5133d 0x12144394891890a 0x21d6242887490e7 0x1722353c4850d4d) (w 0x39343ea45c98aa2 0x280e74787d4933f 0x31212fc5f704bd 0x1bb45fc40c58c12)) (q (w 0x12ae30484aa940f 0x2e4a507c70d1d65 0x1bb46be4a138e0e 0x28362f78a0c942f) (w 0x332250dc3d91d4d 0x164c1fc4a1f8dfa 0x1f761bb87dc87f3 0xb2a517c6f11b8d))) (q (q (w 0x1bc45ae43f387e6 0x2e4e3208d5496bb 0xfe25d3c53b1b61 0xf45de43f98b46) (w 0x4342f24bbd8a26 0x18bc31b8520977f 0x30e63528c3897f3 0x268a657cd771c15)) (q (w 0x30e24b7cd1512de 0x170a664c6ed1d06 0xfbc5044d159d52 0x202c6154a099d82) (w 0xea41a283fd020a 0x30d41e182d9075a 0xe4444688610fce 0xea2615c25b0536)))) (q (q (q (w 0x1f9c61582d90636 0x30ae14d839110c2 0x359c1a78ba505b1 0x2e965ae829b0de2) (w 0xac40581050fb5 0x2cdc1d686b90786 0x216442b8bc1164e 0x1a941dc8a6f0722)) (q (w 0x96c14d86f104e2 0x30ac01083ac9aab 0xee453783910fce 0x1e4c2d888c89857) (w 0x150c69087db0936 0x1adc51d802509d2 0x12461589190d72 0x24ac6aa82dd05b2))) (q (q (w 0x29bc5f488031156 0x1bc436b8dd30772 0xe445d286a50536 0x96c5ae872d04e2) (w 0x1e6c2db88c88f27 0x126c55d88c88b6f 0x31ec68988a30f2a 0x2ad23cac25b0a86)) (q (w 0x16dc46487cf0b5e 0xc743c987950f36 0x1ae435b84e90a86 0xee45378c2b1232) (w 0xb645ae872d1ba6 0x1bc436b82dd0092 0x16de12d86a50536 0xeb23cac87516f9))))) (q (q (q (q (w 0x30cc2de479b84ee 0x24ae2d684911157 0xec251dc25b1c35 0x3ad435c4ab5978e) (w 0x236c5ef8c911aa2 0x1a942d68c5711aa 0x2cdc5988eac974b 0x16d40af85d49a43)) (q (w 0xda47124d55897a 0xeb473686b89acf 0x1a7c2d186129aef 0x2d2c5914d7d8d3a) (w 0x5ac6814db18366 0xff41ff83be9b8f 0x31de63b86d49c17 0x1b4a70dc347068a))) (q (q (w 0x39363528e25897a 0xf94741c16b0369 0x36a65828da89d1f 0x1a8a753c15f0ba5) (w 0x168c2fd8eb38caa 0x4400481569db7 0x57c2608c289dbb 0x30a612d8b230ba2)) (q (w 0xf0a76fc4bd0ba9 0xf0a771c8d71bb6 0x4d2775c1710732 0x4d612d87cf1012) (w 0x712778c31904f5 0x251277dc183027a 0xf8c0b58e851a42 0x2c8c6b2878a9dfb)))) (q (q (q (w 0x3bfe2ff81c89acb 0x2c42780c7bf15a9 0x1ef457e4f038f7e 0x3c1e3de8afe9e0b) (w 0x1ae435a83230e79 0x644a043238ee6 0x3c264c48015001e 0x3c2e2ce86570d3d)) (q (w 0x251c3f38b2712a1 0xfb40958ec1129e 0xd8419c8ec69e1b 0x8bc11682090416) (w 0xefc025817a8413 0x1942f0417b8782 0x1642f04ec780c2 0x134465e4f0f80aa))) (q (q (w 0x11340ba83c49e23 0x24e25480929e27 0x3c560b2866d0ba5 0x2eba78bc8b50991) (w 0x3c6612d866b0cde 0x6da596c3931659 0x23c278dc165047a 0x96c68648f184b6)) (q (w 0x31e12d80c69a1b 0x258a26fc25b09bd 0x96c5a1496384b6 0x1f3e12d87ce9687) (w 0x1f4a003c25b000d 0x96c55d47d384b6 0x1f7e12d87de9577 0x1f6a3ebc25b0fad)))))) (q (q (q (q (q (w 0x96c5f447db84b6 0x21b612d886c97d3 0x200a63ac25b18e9 0x96c402480384b6) (w 0xc0612d8300900b 0x360a538c25b14e1 0x96c0be4d8384b6 0x2ebe12d8bae82fb)) (q (w 0xdd21b5c25b06d5 0x96c08a437584b6 0x4e612d8138822b 0x37da5a2c25b1689) (w 0x96c7164df784b6 0x3ade12d8eb69c5b 0x3aea06cc25b01b1 0x96c7664ebb84b6))) (q (q (w 0x3b362c1876a84b7 0x3c763ed88530549 0x174a78fc7db17d1 0x1c1c3714f2182e6) (w 0x9c452047078562 0x26c1754f2395d2 0x2b542c5898c9e4b 0x170c75d85209e4f)) (q (w 0x3cae1f387649e53 0x1d9619b832b0ec9 0x2c223f6c7cf0fd9 0x21441514f2d8ef6) (w 0x1a9471a4f2f98ea 0x3cc60b58db09c6b 0x6400780151279 0x1f7c2904f3395f6)))) (q (q (q (w 0x161425c84f69e6b 0x3ce6215847a9e6f 0x34961d786af1a49 0x237c46a87e716fa) (w 0x1dd46924f3b8b8a 0x3a661f68e989a4b 0xbb279ec2710759 0x26da79fc2f30066)) (q (w 0xb2a7a0c23b048a 0x48c4e442c38586 0x28247a2c12b1e87 0x3d262f986a29e8f) (w 0x31c6372826518e1 0x11da0f5c1eb0d69 0x17427a5c33b0662 0x21d27a6c66f0972))) (q (q (w 0x3d3e25e84bf1d76 0x36c2406c7d31019 0x3d4e11e8f5182ca 0x1976330865d18f5) (w 0x3cd27aac41b1cc5 0xc42874f57891a 0xf027acc4a90b96 0x3d6e1c883d902d6)) (q (w 0x3d7633981650ba5 0x3d6c540845913ea 0x237c46a888d1662 0x1dec5824f5f8872) (w 0x3d7c2e184911ec3 0x182c5688ebd0256 0x14cc29785290c0e 0x1e3470f4f5f8b5a))))) (q (q (q (q (w 0x3d7c5774f638e6a 0x3d7e7b18afb0be2 0x299c7af877d15c1 0x26227afc8670efe) (w 0xe2c5254f63871e 0x1f9c5c48c649ecb 0x2c52632c94f128e 0x3d7e7af8f67979a)) (q (w 0x1ccc39a85a30ec1 0x3dae37f8f649ed3 0x3cca7b6c6391631 0x16426d4f6f8f92) (w 0x3dce13882e09ee3 0x1cd437180650dc1 0x3dde17182ba9eeb 0x3de663d88a70991))) (q (q (w 0x3a141f18ce5129d 0x2b844a48ad099cb 0x3dba7bdc6050c1a 0x14a44a48ad10c12) (w 0x3dec58a85330a5e 0x36a4133878515c2 0x14bc29485330516 0x1192145c14b076e)) (q (w 0xa2c6dd8189031e 0x7040e48b1902b2 0xc4c1878d6f0296 0xa2e299852f0a52) (w 0x2bec3c580371495 0x2e243e489470716 0x51c57089d519fe 0x3cca7b7c113029e)))) (q (q (q (w 0x14a47b3860b0f7e 0x3dee58c85330a5e 0xedc0e482e7051d 0xc246d486ed1ede) (w 0xa2c299852f0a52 0x3dec7af8b0d1632 0xb7a147c78308de 0xa6c173c78b180a)) (q (w 0x2a045258caf1b16 0x1a4555808d0116 0x3bec44f818d038e 0x1dfc58a828f1b76) (w 0x14a41b4828b1ef6 0x2c3423785330a5e 0x4340e4428b9ebe 0x220c16f410d838e))) (q (q (w 0xf5c14d8c35051f 0xda403482e91496 0xa3c1e043098dd6 0xa3e1c883d70536) (w 0x220e1e08b830759 0x43444f818508c9 0xc3c1dc8309038e 0x3d7c58684390626)) (q (w 0x2c543c7828b14ce 0x62c44f4313979a 0xba415e4b838302 0x2e0c0e383d100ae) (w 0x2c543c783131502 0xc4e7af830f179a 0x36a413889491a65 0x14a43be877b15c2))))))) (q (q (q (q (q (q (w 0x5647b385330a5e 0x1e3c7b34b839aa6 0x63c5778f651706 0xa2c5338f5f161a) (w 0x2c625c1c3131aa6 0x44c0a289d51d2e 0x22145e083090392 0x5641c883d70782)) (q (w 0xf436043099aa6 0x99c13881c9160a 0x1bd414782d900d2 0x328c184878f162a) (w 0xf5c14d83c11112 0x2a041c8838b1496 0xc4c6a981591706 0x2c3421c873306d2))) (q (q (w 0xf61458a671ebe 0xf5c14d8c1b0759 0xa6c61a428b8722 0xc263e18f32851f) (w 0x14a439a838f0b55 0x183430587330a5e 0x24aa189cf67007a 0x1f46d48f6d0b16)) (q (w 0x1c545708f3315de 0x181430585f91a66 0x3c245258bcd162a 0x14bc294838f0716) (w 0xc4c375803d0a66 0xc4e14d8c98807b 0x2c9c1d887a50d6d 0x4ac17088591782)))) (q (q (q (w 0x299c57083eb04e2 0x292c03c877f0efa 0xda41c7838b1e12 0x14bc299803d1d7a) (w 0x3d7c58686a50a52 0xf65e68b151632 0x2c3401e86f11ec9 0x2f3458a8f611ebe)) (q (w 0x16ae11d81b6807b 0x2a024eac12b0369 0x2e0e149829b079a 0x227a5e6c77b1ecd) (w 0x301608681c7031a 0x3bf25e6cbcd1609 0xa6c16f4c1b8536 0x2e0c16f4c9987c6))) (q (q (w 0x1e47b14efd8de2 0x9c41454f5f9496 0x44c0a58a8114ce 0x71c0e48c05031e) (w 0x1a47af89b10be6 0x2f3452586f106d2 0x328c4a5878a8517 0x2bec01b828b1dfa)) (q (w 0x1bc401e83690f86 0x14bc2998dbb1496 0x1e4a145cbcd0a52 0xa3c1d48447064e) (w 0x2f7c59b8bc10722 0x216459386b710ae 0x252e37886a504e2 0x30161e68e29079d))))) (q (q (q (q (w 0xf4187894b1502 0x38a65e68a4b0d86 0x9c47148b8305b1 0x2f34378803d06d2) (w 0x2c543bf8a671496 0x19415e4b838516 0x17e40c783cb0bca 0xfac1eb89b11502)) (q (w 0x299a714ca4b061e 0x2c545c18e290efe 0x14bc2948dbb0516 0xa2e361803d0a66) (w 0x23825c1c7bf1631 0x2f7c69083c50f72 0x1e416f8857166e 0x38a614d86f102d6))) (q (q (w 0x2b843cc83971dd9 0x2b443eb860318ea 0x1b5c46b874b098a 0x22345ef8eeb11c2) (w 0x251c4a2827304da 0xa6c7428ce5129e 0x1a9455b872907c6 0x191c54047298de2)) (q (w 0x1b0c01e83690e52 0x2c541458a4b179a 0xc3c60247298efe 0xf12672c6c3007a) (w 0x306c0b58b5d0f72 0x2f7c6728a810536 0x1e2c4a78945111a 0x14a43948ebd07ee)))) (q (q (q (w 0x292c37885330a5e 0x2f343bf8b150516 0x38140c2889e8e53 0x27d403481c7021a) (w 0x22344308f131932 0x3a14714894f1362 0xe3c784829b0de2 0x14a41b488d715a2)) (q (w 0xa2c5e685330a5e 0x1dfc6c58729162a 0xa2e5258a810536 0xa2c5ef89450f15) (w 0x2c5452586f11b16 0xc3c6028bcd0efe 0x3bfa145c6c3007a 0x252c16c4729829a))) (q (q (w 0x2a0414d83d7113f 0xa2c533827119ca 0x292c5e686f106d2 0x2f360a681c88517) (w 0x2c32145c38b0515 0x2c32672c28b1862 0xf326c5c28b0e12 0xea2714c2df0526)) (q (w 0x9c41c882e11832 0x136c68e8afa9ddb 0x362c3708f751c3e 0xa2c586852f0e6a) (w 0x2bec3038ce49b17 0x1cd46c5870f1c3e 0xc22672c28b161a 0x14cc6728b151ed2)))))) (q (q (q (q (q (w 0x34826c5c5290a5e 0xe244c44efd82d6 0x368427f8a4b00f6 0x3d7e6728b151ed6) (w 0x1cd414586e11619 0x31446338f5e9ec3 0x1ccc1f2878b129a 0x2c545688f6b0e6a)) (q (w 0xb9a7b2c4b719ca 0xac452583f700fe 0x3d9454086e30526 0x362c5688f6b1ec2) (w 0x1cd41458b0d06d2 0x14cc75e8ce5162a 0x172173c5290a5e 0xaec4fa865b00c2))) (q (q (w 0xa4c1718c9d1a42 0x2c541f2803d061e 0x1ba4540816b19ca 0x1e2c4a7888d128a) (w 0x2c34540805d87ca 0xb9c37587350516 0x14cc75e8ce5162a 0x292a6c5c5290a5e)) (q (w 0x2b4414982e319e2 0x362c6dd85ef0dd2 0x1e2c4a7886106d2 0xa2c5868a8107ca) (w 0x2c5417386eb0e6a 0x14bc2998ebd19ca 0x1f7c78b4cf18a52 0x2c5467883089b17)))) (q (q (q (w 0x14a4297853319ca 0x2b442c58f6299e3 0x16d412281389e2f 0x5ac71b8e8f036e) (w 0x9c457085e915de 0xb7c17084910532 0x36a403d8dab18d6 0xe2c3818f091496)) (q (w 0x14bc2948369071e 0xa2c5868ab70a66 0x339458a83e50dd6 0x2b447af8f1715f6) (w 0x206c67884b70a06 0x2514598894f10c2 0xf943c5894d18a2 0x2c5417386eb1502))) (q (q (w 0x14bc2998ebd19ca 0x1e1453345038a52 0xb84248827115c2 0x292c6d4807b18d6) (w 0xe3c1c587031e12 0x253c430836915a2 0xf943c5894d18a2 0x1bac1458b0d1502)) (q (w 0x3af46728b1505ce 0x1c2c294852f0a66 0xb9c1458b0d096e 0x27d41498c9c956f) (w 0x27d639a867d0dd2 0x1cd4145805d1619 0x2a046728b150dd6 0x1ba47638f7680bb))))) (q (q (q (q (w 0x2adc02e8dbb13ea 0x1e2c4a7888d061e 0xa2c5868a8107ca 0x2c5417386eb0e6a) (w 0x14bc2998ebd19ca 0x2c5418485030a52 0x14a4297853319ca 0x1fc3858ad080bb)) (q (w 0x1e2c4a7886105be 0xa4c1718a4b07ee 0x2c541458b0d06d2 0x1741e686eb19ca) (w 0x14cc75e803d05ce 0x38da01ec5290a5e 0x3cca02ec3c30eee 0x1cd43848c1f1c3e))) (q (q (w 0x3d9c299852f0a52 0xf601e828b161a 0x174a145c1450381 0xdc16542e382e2) (w 0xc2632c869c85cf 0x1182187c06106a5 0x1a7a1a9c06300be 0x301c71b45038caa)) (q (w 0x2cc44a7888d02d6 0x1f0458c4529928a 0x17c430384da8a5f 0xf42978a988a67) (w 0x14be0c381c6807b 0x27d650385cf0789 0x2a6618f83270d6d 0x1bc414d8271113d)))) (q (q (q (w 0xe4c1ca8b42913f 0x2b467408e42956f 0x2c5626387df1169 0x2dfa603c4911871) (w 0x1fb40414b7f897a 0x1fb669683be8107 0x306a635c88d17be 0x253c446829b13ea)) (q (w 0xb824fac94517be 0x19468d4c1b80fe 0x2cc45ef8b7e99cb 0x2e9637b8ba496ff) (w 0x1ccc39a803d0ec5 0x346e5988ede99e3 0x34b675c87db10a5 0x2bba6d5c70919e1))) (q (q (w 0x12f454089b11752 0x13ec5178a1f096e 0x262448b807d18a2 0x160c2d48c3904e2) (w 0x1c843b384911496 0xf439987351a66 0x36ac5868cf10dd6 0x2b843bf878d14ce)) (q (w 0x33c45c18afb0efa 0xf438a8b04807b 0x1efc57d403d99e2 0x33c401e872105ce) (w 0x5240e2403d9632 0x1cd60c485e28e67 0x13723c6c2710751 0xf47b3405f80be)))))))) (q (q (q (q (q (q (q (w 0x26265a28c74807b 0x13fa4d8c15d0365 0x1a46884a4b9b5a 0x2cfa533c5010d72) (w 0x3702540c12b0922 0x2bbe2488ae18c62 0xb8257dcb430dad 0x16321b7c26d06de)) (q (w 0x4640da487190e2 0x126435c4b0582be 0x13145034b0d84e6 0x19bc2904b19853a) (w 0x2ea603f85009707 0x1f5a678c5a50d35 0x1f7a688cc750532 0x136a699c15f02d2))) (q (q (w 0x11c02e4dab80c6 0x75202ec16b0092 0x20144274dad8806 0x116423c4dbb854a) (w 0x246e48d81c69d73 0x172a75ec26912c5 0x160c4554ec7806a 0x3c262d487669157)) (q (w 0x1f5a145c0950515 0xd3c36a4f1782ee 0x1c407434f8692 0x30ac16e417b82f6) (w 0x394a615c2710d4a 0x12445c34f338bee 0x1b40b481b4970f 0x12402782de9ebf)))) (q (q (q (w 0x175445a8f618992 0x3d8e03681a90fbe 0x22bc16f82990fa5 0x2c8c2b38f611ec6) (w 0x5ac71b81290232 0x16f27b0c99f0b5a 0x2df22a3c4970a8e 0xbfe39882ff100e)) (q (w 0x1cb469182c511c1 0x30a42608d88900f 0x1c3eb82ff18f6 0x30a65ef8b310b5a) (w 0x21a643488f50c91 0x34cc30e88f90c91 0x251459885d50ba2 0x17042e1854108fe))) (q (q (w 0x36264a38b890b5a 0x2e0a7b1c51d0c91 0x1fc4474f659a66 0xbfe39782fe911f) (w 0x2e9c6d986170229 0x287c2488c57097e 0x251c5938b890b5a 0x159c094894d18a2)) (q (w 0x148457784c8822b 0x16f2577c7df116a 0x1cb479a4f67892e 0x3da614d8b5d1dd6) (w 0x22bc1628d2310c9 0x3da46c584c91dd6 0x1504248849900ba 0x17042e18e8f0c3a))))) (q (q (q (q (w 0x2e244a7881b111a 0x267c5ef8947164e 0x2c8c2d68e370ace 0x1e2c4a28b3102d6) (w 0x2e9c6d98aee933f 0x362c50f8491022a 0x31444a38b271712 0x4640948567129a)) (q (w 0x2bbe3cb8b7c822b 0x2a747b4c82d13f1 0x1f143de8f6b950a 0xfdc6b2816502b2) (w 0xb841a182a69edb 0x195c6474f6f85ba 0x169434f4f758c9e 0x1a2c3de86489eef))) (q (q (w 0x26347bb8afe9ef7 0x23cc7bd8d0515aa 0x159c345880710c6 0x2c142ea8ed700f2) (w 0x18743168c2902be 0x253c40d839d0b82 0x2c647b6865b1662 0x3144447894517be)) (q (w 0x1a942a38b0d129a 0x1e2c4a38b89164e 0x30a2345c5ad07ee 0x151c34581190cd6) (w 0x16b43528b19161a 0x251c5938b89073a 0xfdc3c5894517be 0x159c431468b9eda)))) (q (q (q (w 0x18743248d8911e6 0x16b42e085c30a82 0x6d2403c9471712 0x34cc3ef888f80da) (w 0x175400284c8960b 0x21946998b05115e 0x2c5a432c66f0a42 0x126443288af8f7a)) (q (w 0x170c30e85410922 0x253c40d85ad0b82 0x251459889471712 0xb72432c3f70f16) (w 0x1b42ea8b19809e 0x6a47b74c2982d2 0x4543e985d5109e 0x253c43085ad1852))) (q (q (w 0x46409489451662 0x36263e288be9a0b 0x44c13387bd0c95 0x1e2c43281251a0a) (w 0x3db43458d8907ee 0x99c4e183b68c97 0x170c35c8113024a 0x2e2423f8485150e)) (q (w 0x1ee45ae4485964e 0x5ac5918bdf13ea 0xfdc3c589451662 0xd142a38f188d17) (w 0x1dd41cb82df04da 0x3b3c0368c29078a 0x223434581150532 0x2c9c5c4894f10c2)))))) (q (q (q (q (q (w 0x16b471b899f128e 0x2514598816b1646 0xf121a2c3f70f16 0x3d8414c836919de) (w 0x2d742488431022a 0x1cb46d98a9713a6 0x267c5918125068a 0x1214325816b1c6e)) (q (w 0x21845938b3117be 0x253c4a38945111a 0x1f142d683f70f16 0xb5c2068206822b) (w 0xf43548431076e 0x8ec6d6810a85af 0x2145f78399048a 0x148441287f10fbe))) (q (q (w 0x1504248849900ba 0x170c5a38e8f0c3a 0x16b471b85670b82 0x381a02ec16b1646) (w 0xbe41cd4115822a 0x18647b78b7d04f6 0x12e4716884f1092 0x1f4c3ed887500fe)) (q (w 0x57c0b58d331476 0x2cc42e8848102d2 0x5ac00382ff0a82 0x1744240816902be) (w 0xbdc15343459662 0x3dbc778827b05be 0xd1425e8a3a8737 0x1744240816902be)))) (q (q (q (w 0x14821a2c5411662 0x28ec17f8da10ac6 0x5ac23f8d33000e 0x2a5a17fc5cf02be) (w 0x21241cd440d8f96 0x12163e987db109e 0x1ef4325c7831611 0x209634d8af88d17)) (q (w 0x219616e8ef105bd 0x28ea08ac1150d15 0x3ca345c02509d2 0x6d42b3802509d2) (w 0x2c8c30e899f8baa 0x16b42e085c30a82 0xe4c54c84269387 0x1f1452982710762))) (q (q (w 0x18646c586a516fa 0x1f6c44c86490a3a 0x1ea41d849f58902 0x33be78682711853) (w 0x1f9c24887bd13e9 0x170c2a08169164e 0x23e44a38b890b82 0x16b42e88481160a)) (q (w 0x35940af89451662 0x7b43c5894f1036 0x36b61a682de9a0b 0x38b26d9c7c51539) (w 0x12e46d98631081a 0x5a40af8d051476 0x2cc42e884811aca 0x17042e18541128a))))) (q (q (q (q (w 0x1e2c4a38b890b5a 0xf3c21c87ba881b 0x9c42b48c8d0ee2 0x2a5c5298a6d0a42) (w 0x1f142d685d10902 0x2c9c3f389f50c66 0x15040b5815912c2 0x2c1447c81690b82)) (q (w 0x251459885d10902 0x253c40d8d6502be 0x2e242d685c30922 0x26f24fac78b128e) (w 0x1f9c4fa8cff19de 0x2e242d685c1129e 0x27d6206878b128e 0x38b2677c7c51381))) (q (q (w 0x12043198247152e 0x33bc2d685d10972 0x27d43458a3b0372 0x57c4a7881b081a) (w 0x17442408d6502d2 0x170c2a089451662 0x251c5c485ad0b82 0xc0444b440d8f16)) (q (w 0xec41c9831b084e 0x225e54b8a53191a 0x225c4fac1f70761 0x253c3f3846b14a6) (w 0x251c5c485ad0b82 0xb843de83430f16 0x940168d7305ba 0x206c2d685c3081a)))) (q (q (q (w 0x251c5c4894f10c2 0x1f14529440d8f16 0xb0c206812b08d7 0x10363c381a7022a) (w 0xc9e1d883270e79 0x1f9c5358f0d04e2 0x1204699892f129e 0x35944a28b310ba2)) (q (w 0x16b42e085c30a82 0x225e3c589471712 0xdb416f834b01d9 0x18645be839317d2) (w 0x192405982570a3e 0x1cb422887ba8167 0x38b4596873105fa 0x9a4059863303ee))) (q (q (w 0x139425c88911ede 0x1a2c51d81b9097a 0x218440d8897068a 0x25844a788010fce) (w 0x1f6c233816502d6 0x213c41e8d3311f2 0x1f3c3f987d3113a 0x2cc42e8848102be)) (q (w 0x15046b28169128a 0x2e242d685c10b86 0x2ce3de878b128e 0x2cc076c12b1a1d) (w 0x233428f86488167 0x109c44988991006 0xec41c981f70636 0x1ef42338a6b191a))))))) (q (q (q (q (q (q (w 0xb416e82e10686 0x35cc2e085c30a82 0x1034059812900e6 0x1f9c430881b0b5a) (w 0x1e2c4a38b89129e 0x1e1c0d381150586 0xe545828b828167 0x3c341388c8d0e56)) (q (w 0x299417f899e83ef 0xbf623f8f5f1662 0x1cc4397839516f9 0x17540da89c30d16) (w 0xd165328f6485ff 0x160c2b188250a41 0x28ec2718da10c26 0x17340af85cf1a66))) (q (q (w 0x11fc7af865b034e 0x2cc42dc82fd05fe 0x11fc316861d1ebe 0x16b42e085c30a82) (w 0x1e47bb897885fb 0x297c6368345036a 0x11fc316861d0cb6 0x16b42e085c30a82)) (q (w 0x253462882fd0d52 0x253c40d89471712 0x7dc3c3878b128a 0x150423f861d0fce) (w 0xbf42d685c10b86 0x251c5c4894d18a2 0x1e2c4a2894f1036 0x69c08a82c30f0e)))) (q (q (q (w 0x2e0a0fbc0b30f0e 0x3b40fb42fd8cd6 0x45468740ed822a 0xbfe54b8f1883ef) (w 0x15b442786d31edd 0xb841a18baf100a 0x188c4f9434585ba 0xc6c17f834514fe)) (q (w 0xec43ba839308d2 0xa4c1a181f7191a 0x5642e782dd05c2 0x6d41098541005a) (w 0x17042e1861d1d1e 0x409480731ae6 0x16b405980ed0006 0x253c3f388611036))) (q (q (w 0x25145ef89471712 0x69c08a82c30f16 0x381c001c7c30f0e 0x1a9472f88068167) (w 0x1f7c2648245072a 0x6d476b8049010a 0x1fc469988a70baa 0x206c337852118f6)) (q (w 0x15044a28b31129e 0x124424c861d0b82 0x2e242d6812b0b86 0x1432042c78b128e) (w 0x242a076c70b0b46 0x71c09e8115811a 0xb543048e05038a 0x35940ac8aff03ef))))) (q (q (q (q (w 0x1e7463642138d52 0x2cc4da821314be 0x10c455c42138d52 0x1ef410942c3828e) (w 0x2e242e185c10c5a 0x84e2d6878b128e 0x31ec42188510735 0xeec43242ff90c6)) (q (w 0x21541cd434596fa 0xd2e35388751086 0xd2c5be861905fd 0xd1217fc4850212) (w 0xd1643a88490c32 0xa6c51d802d05b9 0x3cd21a5c68b097a 0x30421ddc4930972))) (q (q (w 0x1b3c432440d8c12 0x18644568b7d1096 0x28ec079849d0212 0x2962234c04d0a82) (w 0x3654242ca5f0f3a 0x186431987bb0872 0xb6c54244e58c5a 0xda4242847b1a2e)) (q (w 0x11a4242c02d05c2 0x18b44a7886102b2 0x174426084bd1aca 0x16b43c589451662) (w 0xbe417b845088d3 0x1eec1b482d904f6 0x212c36786cb09ca 0x22944568b7d1136)))) (q (q (q (w 0x1274084816f0c32 0x11a4012868b01e6 0x253c43084bd0982 0x1744026854112c2) (w 0x16b43c589451662 0xe6a13dc4671aca 0x2294456884d1096 0xbfa1cdc485093a)) (q (w 0x16b41cd84930972 0x253c4308159128a 0x1342a0862d0f16 0x5bc2338f6a85ff) (w 0x56413d82ff0d16 0x2cc42e8804d0a82 0x35942d6878b128a 0x2b543ce8afe84f7))) (q (q (w 0x1f6c1a242ff8c5a 0x16b424983bb0fbe 0x1340b8834b0d16 0x218413d82ff0a82) (w 0x251459885d1129e 0x1f546b285ad0f16 0x358c6c480b30f7a 0x2e242e085c30166)) (q (w 0x84c2d6878b128e 0x29943c18b0284f7 0x2eba109c21304f6 0x2df213dc4c1052e) (w 0x1f0c10942ff8802 0x27343228afe8427 0x2cc4d4862d0586 0xe6e3e18f06868b)))))) (q (q (q (q (q (w 0x1b9a109c213006e 0x99418a44518572 0xf3c1e8845308ae 0x190c79a4469807a) (w 0xa2097c12f0c66 0x1cbc5be40298042 0x213c7b744858e62 0x27643c182c289cb)) (q (w 0x2cc6b1862d0f7a 0x182456a451f9b12 0x2c5c09781c50972 0x147c3228aff136a) (w 0x41459885d1009a 0x1e2c6b2894502b2 0x44c05987d50b5a 0xd1228fc39d0426))) (q (q (w 0xdc1f98a910f06 0x1d3c3dd43458a3e 0x147e28e83f38f2e 0xb521b6c36d18e9) (w 0x71430487bd0f06 0x2e242de8f0702b2 0x251c6b285ad1ac6 0x84c08980b30f16)) (q (w 0x3c1a109c345073a 0x11ac109c213006e 0x9a418d83b0868b 0x15b63e28a9688d7) (w 0xeec17d84470a3d 0x24d451d834b157e 0x2e2c3ef827104d2 0x2184446839102e2)))) (q (q (q (w 0x1344b0894f0fce 0x35944a28b310ba2 0x16b42e085c30a82 0xd2e3c589471712) (w 0x12341dd8f4f15dd 0x1a9e08f85ad0922 0x9c435e8d9b05c1 0x192430c8b7d1e9e)) (q (w 0x1a9c2de85010a76 0x7140e08b9b00d2 0x23e409881130b5a 0xe443e28ebb125e) (w 0x21840ac80b30faa 0x251c5938b89129e 0x1744026894d18a2 0x15b46b285ad1662))) (q (q (w 0xd161a2878b128a 0x1eec14d85690e9d 0x111c1cb8799077e 0x1c5c286456d85f6) (w 0x2542369c6090b46 0xd2a193c271064e 0x36b21a5cb8b04de 0x31d422787bb068e)) (q (w 0x18641348b7d0726 0x12f41dd8f6f10ea 0x21841938a3b0d16 0x2584593894f0fce) (w 0x2e242e085c30a82 0x1f7c49787d7128e 0x174402687d3109e 0x16b43c589451662))))) (q (q (q (q (w 0x1343ea880d1aca 0x1e2c4a28b310ba2 0x3dba193cd650b5a 0x3bc0414347897a) (w 0x1f5418d832505c2 0x111c3cc87ba8107 0x15a42b58083084e 0x1f5c44a8ed11b16)) (q (w 0x20c1d440ef8faa 0x111c63a80cd04d2 0x14e46c5828f0896 0x22b4353849d0a32) (w 0x4cc3eb87f91d76 0xe4424287d5023e 0x9a455f43258b5a 0x343a30cc2710722))) (q (q (w 0x1ef4193468b8426 0x1ef46588a84864f 0xe540b783ab0822 0x1ef431984268e5b) (w 0x21444498f6f04f6 0xd0c2358c751006 0xec416e82e10726 0x21841378025075a)) (q (w 0x1744026894f0fce 0x15046b289451662 0x2e242d685c10b86 0xc9a13dc78b128e) (w 0x3624233827b0e5a 0x253c3f38d650faa 0x31ea13dc78b115e 0x14045be853b0f2e)))) (q (q (q (w 0x12e43538f4f0b7a 0x704304806915aa 0x16b457f89b5038a 0x4cc08f87d70226) (w 0x9c41d087bd0faa 0x25346288b8902b2 0x174413d804d115e 0x1e2c4a389451662)) (q (w 0x2b52193c5ad1aca 0x7043048069068e 0x1ef457f89b5038a 0x47c3e9884f064e) (w 0x1f5413d81130266 0x1344a7886102b2 0x35942d68b310ba2 0xd2a13dc78b128a))) (q (q (w 0xc9e3c5894f0fce 0x9ec19383451369 0x2cc3ea868b115e 0x242c0678066868b) (w 0x82c10681db016a 0x1f42de898d0c5a 0xa4c14d80ef09d2 0xc6c17082d900d2)) (q (w 0xd142338255084e 0x10443de89f913b2 0x22542b686190752 0x1f5c45a8935107e) (w 0x44c09881331d76 0x363c1c88171064e 0x13434588af04f6 0x2cc44b085d1096e))))))))) (q (q (q (q (q (q (q (q (w 0x21843f388011712 0x251c4a28159111a 0x16b43c58d65129e 0x297a033c0b30faa) (w 0x84c033803707da 0x12e424e40678f86 0x23cc47a88631152 0x2b5205ac5410c92)) (q (w 0x18c463d40ef8f3a 0xdc41b642138c82 0x2a545cd80ec84f7 0xc6e548899d1516) (w 0x1632193c5191ec5 0x150451d43459166 0x2e2a1a3c5c10b86 0xeea1a5c13304de))) (q (q (w 0x3aea1b6c48d097e 0xdb429085d502e6 0xeee08f85ad091a 0xeea235c609197d) (w 0x2c621ddc6710cda 0x11416e45198092 0x146628c85d50096 0x16a42c9805b0465)) (q (w 0x27e434f8459030e 0x2a744da8a8515fe 0xf2a2b6c5c10c5a 0x61c22c8c4304ca) (w 0x26d454289f913b2 0x19cc2b68131153a 0xf432d85ad0cc6 0x2e2403380b30f8a)))) (q (q (q (w 0x15b61f6878b128e 0x1b5201cc0390669 0x107c1d843359686 0x5c43e7466d84d2) (w 0x192405a88f30baa 0x5c408540b58a82 0x253420a81f50c32 0x2514242834b111a)) (q (w 0x17041c883ab1d9e 0x2e2c4a38b890b5a 0xfb43c5894f0fce 0x42c33180b48217) (w 0x2e242e085c30c3a 0x1f9c1a58b31128e 0x3b3c4a28485129e 0xfb42d6878b0722))) (q (q (w 0xf0c14d8d8a816b 0x5d433883bb0baa 0x42e08f83910b5a 0x2afc2238799080d) (w 0xe9e1c88269074e 0xa6c14787b90db1 0xbdc06680828777 0x21d45be8401084e)) (q (w 0xe9c1d480838776 0x74c290848d0a72 0x954192866b0cde 0x12145ef8b310216) (w 0x3aec09885ad0722 0x20843e788931076 0x47c3e987f7000e 0x1edc3ca40cd8faa))))) (q (q (q (q (w 0x42e1e183c10536 0x42c2e784f70105 0x9540e983a70752 0x1924193853b0ce6) (w 0x1f1406685bd0c2e 0x2e244008861111a 0x25346288bdf128e 0x23e40988945090a)) (q (w 0x1f3c449883b1d76 0x1f4c3fb80071042 0xd2c03380b5023e 0xe44767894f0fce) (w 0x15b41f685ad0f16 0x19c33180b30faa 0x367c30b86488107 0x16f424b82fc816b))) (q (q (w 0x16b41c88485016a 0x3aec47c813104e2 0x2fe47b340b58faa 0x1f5c05a86610cba) (w 0x9c45c5811f1d76 0xd2c2428ecf0106 0x1f542d6856d0722 0x1f9c4a280670166)) (q (w 0x251c5938b89129e 0x20e3de83ed0f16 0x159c33881790ba9 0x3aec0038521101e) (w 0x47c09987d50b5a 0x12fc03884fc816b 0x42e14d86d8819b 0x19a0bccd7d1351)))) (q (q (q (w 0x116467441d38cc6 0xbf60c5890a84ab 0x29aa08ec11d025d 0x5c45f5412f8c96) (w 0xc9e0108500864b 0x23ba18ac03d0629 0xf45b2434b807a 0xeee01e8c52874f)) (q (w 0x10d2200c03d18d1 0xf463e4427807a 0x10ae01e842a886b 0x34aa2b6c03d1895) (w 0xf469e4661807a 0x1a2e01e88bc8ce3 0x3562396c03d1ab9 0xf40d14795807a))) (q (q (w 0x1e6601e8cfc8347 0x2ac2007c03d001d 0xf41c247b7807a 0x5601e8014870b) (w 0xfe200cc03d0031 0xf469d43f9807a 0x1fde01e8d5a8fe3 0x36d23fcc03d1885)) (q (w 0xf443c4805807a 0x203e01e8ba0900f 0x822412c03d1d7d 0xf479c4209807a) (w 0xf601e8c709077 0x21a409a853b064d 0x4d63ea80cd023a 0x74a17fc39705fd)))))) (q (q (q (q (q (w 0x41440641d38582 0x1ef409741058faa 0x24fa097c2c10106 0x10f45f44327801e) (w 0x20363358f78887b 0x2a145c781871ed5 0x61c0e2484b936a 0x1734339884a90ab)) (q (w 0x1ef4160800300ce 0xa6c2b3880c9097 0x140b88eeb0baa 0x161f187d50b5a) (w 0x9b4406c44b1e31 0xa6428c8397078a 0x1f5c28cc1771d9e 0x14335866f18f6))) (q (q (w 0x315c2de8499092e 0x22344308b891662 0x3a144a78947128a 0x19c2d6884b07c6) (w 0x4bc16080030faa 0x242c3048e04800b 0x21e608e85c290c7 0xb540bf818510c5)) (q (w 0x146408e41f783ee 0x276432181f70b86 0x26d457f8b8f0586 0x1aa43ea85ad0b9a) (w 0xf8c002862d0f7a 0x2e244a78861111a 0x3a144a28b31128e 0x19c337812f1096)))) (q (q (q (w 0x7de160800303a6 0x3bac43482c51b3d 0x14046a08135023a 0x160c52c8c6d019a) (w 0x266434e869f0c12 0x1f5404181f714be 0x1ef4354865b0006 0xf8c00286170c5a)) (q (w 0x2c9c5c4894f111a 0x3a144a68c51128e 0x19bc0e9812f1096 0x1ef454e82c100ce) (w 0x3c00c89328007 0xe3e28002800b 0x3c033c0191215 0x20e2cc858f104a))) (q (q (w 0x3c00c8015126d 0x1ef458b8002819b 0xc05989968007 0x4be1c58eb8823b) (w 0x3b0209ac4311745 0x3b3a0e9c12b1aea 0x3aec0fbc39107b6 0xe2c16781a28587)) (q (w 0x212e5b98ede8a33 0x218e05087231cb1 0x64193c015064d 0x224e04582be9123) (w 0x1c6414087410d81 0xa143ee8434912b 0x122c03488aa912f 0x226644a82f50ed6))))) (q (q (q (q (w 0x226e257809505e9 0x22761d3880f08e1 0x22a6007801911ed 0x11ec23a8453101d) (w 0x22b635286b69157 0x22ce528812b1335 0x19a161c5ad0585 0x336a033c00f002a)) (q (w 0x10645f448b58c12 0x4ac52f48bd8826 0x28451448cd9352 0x12fc2ea48ef8c12) (w 0x218e304886291eb 0x31524a8c6a50d71 0x4c44cc499f8b06 0x26aa514cc59131e))) (q (q (w 0x5dc47a4ab18256 0x2ae63918e3c91eb 0x2bbe4df8e37131d 0x293c57f8a2b15a9) (w 0x209404b88f6960b 0x2096304869b0386 0x2c661c6872305e5 0x17602e816b1385)) (q (w 0x3b5a596c1651d91 0x2d961f78165046a 0xc525b9c60919e1 0x4125c1c45f08ba) (w 0xf946b241058266 0x76c1044b9b82d6 0x2fae2c185009743 0x2fe62d187230ed1)))) (q (q (q (w 0x21e217ec2fd1509 0x18cc2d684b906da 0xd1e016834686db 0x106443cc2750751) (w 0x310e7658b109823 0x22a2625cbf31529 0x39a456a48a9802a 0x1600a800498a7)) (q (w 0xa9262ac4530629 0xc7034c698692 0x31f615883cc98e3 0x17244ec1dd1139) (w 0x2274105405d87ca 0x15641c480be8417 0xe9c105820708e2 0xa0c4ec8b8f113a))) (q (q (w 0x36341db826304fa 0x2fc09289b4817f 0x17205fca9d0226 0x223440d8b891662) (w 0x253c4a38945129a 0xee41f28a6f0f16 0x82e518868a840f 0x81c44ec7bd150a)) (q (w 0x1ef405f8003136a 0x1ef454e85cd18e2 0x26d205fc7bd14d6 0x2fc3de889d1736) (w 0x2e3a05fcd0f117e 0x28c43de85cd0a32 0x2e82103cc710f7a 0x81c45f489d82fe))))))) (q (q (q (q (q (q (w 0x2e861c083a6840f 0x343a646c47508f6 0x115c62a4207840e 0x2c444a48b0898ab) (w 0xbac5078267050a 0x8dc0f8864a9963 0x7f4658809b131a 0x68c21c835b13f2)) (q (w 0x2c14407820b08f2 0x10bc2148d171462 0x1f0c3de8ba31b1a 0x31c405f8003040e) (w 0xaac04582ea83e3 0xecc518890b101e 0x1ef45d184291a2e 0x31c40f8813d0296))) (q (q (w 0x2fe68788bf017e 0x3a8a0f8c34d0549 0x8427e42078c12 0x3d5a105c4930b86) (w 0x4a43ef464b8926 0x12444e148bf8232 0x11427e4b058b86 0x251459884bf0baa)) (q (w 0x2bfa638c94d18a2 0x2e241054cb198a6 0x82e4a68c51128e 0x151a66dc8751cc1) (w 0x151e5938b890d4a 0x33a633c867f1121 0x2c4205fc7c5017d 0x61c3de8cef97e6)))) (q (q (q (w 0x1b64025810499e3 0x2e245ef8cfb0b86 0x160c27b88b9116e 0x2bfc678869f097a) (w 0x69c3de87b113f2 0x198c32d80bf0b5a 0x5e2082c62d0ce6 0x5e2678c5b90256)) (q (w 0x170c5c489471d82 0x16b42e685b919e2 0x198c32d80bf0f0e 0x361a67ec62d02f3) (w 0x33ba082ccfd020a 0x61c5f94cef897a 0xa4c3118d8899fb 0x33bc67e8b110db2))) (q (q (w 0x1ef433989f9030e 0x2f7c0e989b50f62 0x16f43de80bf11aa 0x1ef454285ad020a) (w 0x27e40c38cb0820b 0x4143de86730cc6 0x32c608981c08c47 0x2e244a38ec11369)) (q (w 0x188c0bc4cfd8b86 0x2f6c76041798c5a 0x74c6b14bdb8b86 0x2fc2d6862302f2) (w 0x29e432d846a82f3 0x22cc5ed462394e6 0x4140bc86231336 0x198c05f839d0b5a))))) (q (q (q (q (w 0x5e603481c0820b 0x2d429d86238a02 0x77c4128a3d18e2 0x18b44dd889d0412) (w 0x170c2de81130262 0x25345c48b3118a2 0x1e2c0c38947128a 0x47451a8a4313ba)) (q (w 0x41405982cb13fa 0x196c05f80030b5a 0x2ce33586730cc6 0xf3a05aca310ff1) (w 0x225451881059706 0x1ef424582d5030e 0x82605981871cd2 0x824412c7bd13f1))) (q (q (w 0x8263318f070ce6 0x361a44ec38b0775 0x27d466242098412 0x270c6998025005a) (w 0x2fc00183ef010a 0x150429085bb0cc6 0x206c23f866f0cd6 0x251c5c4894f0fce)) (q (w 0x2fc76089451662 0x198c2a08869136a 0x2cc23f866f0cd6 0x26d2042c7bd0412) (w 0x16b405f808503a6 0xc70387bd0412 0x2ce0a185d0810b 0x7040348c5319de)))) (q (q (q (w 0x2fdc6c44209830e 0x1cf417b851f0872 0x1e5c46188750d7a 0x3aec434892f126a) (w 0x16b425f84b9097a 0x35941cf83a50262 0x25ac4718b27017e 0x87217bcb230fc6)) (q (w 0x20430d80e701c2 0x1f4c47c87ef0c92 0x4c408f87d51d76 0x96411140818266) (w 0x23cc47c881d1082 0x210412c40e18c92 0x186c2c6821d11a6 0x1ac02180e10a3a))) (q (q (w 0xbdc27e84f70102 0x47c3e287d50006 0x23ac41c80bf0262 0x10e59188e71922) (w 0x2c2425b84bd1885 0x10c29d8d9f09ee 0x2fc6b283a50f7a 0x239c64888e3164e)) (q (w 0x56456a80851646 0x8244fc8a2b034e 0x1ef42d680850226 0x2d44ec40438d12) (w 0x2ca040cc4b00d7 0x20462980b3897a 0x4c402181c100d2 0x21405f85ad0226)))))) (q (q (q (q (q (w 0x33ba021c7c50f7a 0x2060ac8c5302b2 0x2dec46a8b311646 0x2142d680430b86) (w 0x1f0c57f40438f7a 0x2a143de8043016b 0x4ac4da40438f7a 0x2fc2d68cfd01c3)) (q (w 0x3622021c0430f7a 0x114c21b40e780d6 0x7b41c5889508f2 0x2c2451888ab00d6) (w 0x3bc24584911b12 0x18b43de80bf073a 0x4bc4fc40438086 0x26d2077c16500d7))) (q (q (w 0x26d2104cd6507de 0x2a7407787bd0086 0x2fc02187c50412 0x1ef405a87bd010a) (w 0x1742021c7bd150a 0x23545988b230102 0x2063de80850b5a 0x2042e0813101cd)) (q (w 0x16b405f80430f7a 0x74c6b187bd016a 0x2a142d680bf0086 0xc7c13c40438f7a) (w 0xc0218e068103 0x192c3ef8cda8087 0x2b52042c4930922 0x16e44da860f116a)))) (q (q (q (w 0x14ec29040e78226 0x192c10584f70fbe 0x28ea077c94d18a2 0xeb42a0802d0d62) (w 0x1e7452141d38b86 0x33c40738209947a 0x173431680ef03a6 0x29bc0fb80030f0e)) (q (w 0x1ef45c487e70772 0x19bc335865b0f86 0x251c2d687ad1186 0x173c0ac8f5b064a) (w 0xe441ed87b50782 0x10c511894f111a 0x39c52740ef817e 0x16f42e0864b0417))) (q (q (w 0xf047ad815901de 0x19ac33787b5064a 0xf6c00187870b9a 0x29bc2d681f70722) (w 0x22344a38b890772 0x10c05f8a23129e 0x7c43dd40ef8f7a 0x104443c41f1986a)) (q (w 0x112c223847518ea 0x230c0f888750872 0x140429d88690f2e 0x213c6c48cb100d2) (w 0xb0c2dd87d70fa6 0x1f9c1c880030266 0x1ef44a68c5112c2 0xdb425e8f4d02b2))))) (q (q (q (q (w 0x2cc462489471712 0x5c42d681f7128a 0x29bc1ed80ef1aca 0x253c44687c30772) (w 0x26d402180bf1446 0x3d3425e80850b86 0x29bc2d681f70722 0x1ef44a38b890772)) (q (w 0x25145988c491736 0x3bc6b281711446 0x21602180bf07b6 0x30d414f8ba30635) (w 0xbfc3eb87af18ea 0xb4208831f1186 0xeb41d581d30916 0x16b42e680e70b86))) (q (q (w 0x2e241dc8a6f0722 0x82408e40e7896e 0x1e1c316808501ce 0x251c2d681f70006) (w 0x1f144a7888d0fce 0x31245cd87c30f7a 0x56451189451662 0xf6c0778d6502e2)) (q (w 0x82a042c043017e 0x2142de85c10d4e 0x2e6c6248d6502b2 0x2e2459887bd01de) (w 0x7dc5378947128a 0xee41ed83911446 0x16b42e680bf0086 0xe45780030f0e)))) (q (q (q (w 0x10aa021c1471455 0x216455866106ee 0x35e4322842318b5 0x39e6798a00817f) (w 0x3be0cb81911785 0x47676f8b8111ad 0x1c440e9cef30dcd 0x7de45c84fc83e3)) (q (w 0x8264eb81251365 0x82e0f88cf70dcd 0x2c6a10ec6071709 0x60448542238f82) (w 0x129428742598316 0x183472942c38b32 0xc6e04f8b1885ef 0xdb60bf81851785))) (q (q (w 0x25d21cfc7530dc5 0x1a427e43a58c9e 0x170c64d8b468a3f 0x38cc71b458d8b5a) (w 0x2dc4702836c8c1f 0x192656986891366 0x39a2353c5a90d45 0x25d2324cad30c92)) (q (w 0x69c32446bd8cfe 0x16b44258c568c93 0x20643f189c28f2f 0x1ebe442888b1712) (w 0x242a0bfc17f1265 0x19723f7c0950116 0xa4c178465d8fae 0x13dc3a38c66903b)))))))) (q (q (q (q (q (q (w 0x1632425c4bd1c9a 0x163609283df048e 0x21e60d1833308f5 0xcac0f880090521) (w 0x295c0a18ede8657 0x207245aca5914c6 0x16b44a4811d04ce 0xbc419582f2823b)) (q (w 0x193c32b80188657 0x234e5e785bc903b 0x25d2479c9c505e5 0x50c71b48f983be) (w 0x24d66e181b68287 0x2d824e2cc9109fd 0x239c3f1892112d6 0x130433787490ba2))) (q (q (w 0x1f044638a9a93eb 0x2a0c5b18003145a 0x182c73248c78006 0x231e3bf88c69457) (w 0x19140ba8b330b79 0x275c24584b713ee 0x10c43188ef0c92 0x234a021c4e30b5a)) (q (w 0x1244352884b0e6e 0x236c64888d517be 0x225a324c5ad18ae 0x2e2462b8b070e32) (w 0x19cc0ba8b2311c6 0x2b4c5d1851913ee 0x191451685ad0086 0x27da021c13513ae)))) (q (q (q (w 0x225e54d8a2d0a32 0x26cc104816b1b25 0x4d44eb86450086 0x23bc2d1834a8087) (w 0x10c44b48d390c6 0x231c3e08a9b15fa 0x10e0018b630006 0x1b021d2c6570749)) (q (w 0x10a44bc73f0946 0x472021c0031b96 0x12f458482d50a3e 0x2b5476f88e71922) (w 0x1e8c35a451f8b5a 0x10e3bf8042918f 0x82a477c2451841 0x19143248a630562))) (q (q (w 0x2143bd89bd14c2 0x29643908a010b9a 0x82e0018a69043a 0x10ac23c835b073d) (w 0x1a42c1892a94af 0x21e419d82f50ed6 0x191433989df0346 0x280452b89bd1286)) (q (w 0x5ac10e8a590716 0x307c4cc820b14a2 0x2c660018a690e42 0x298c45a80690239) (w 0x31b45308a590b5a 0x47458c847a823b 0x5ac10e838b14c2 0x307c4cc820b14a2))))) (q (q (q (q (w 0x1dec0018a690e42 0x1efc3e08a5f14a6 0xc9a08ec00314d2 0x29aa105c64f103a) (w 0x3452021c043023a 0x3b7c4a488e31712 0x47635284910b5a 0x230c2e183a10d71)) (q (w 0x38d2193cb89164e 0xbc429082671d76 0x202c03485650526 0x247427e84f711ae) (w 0x47425e83271172 0x124402185ad0d4a 0x22d603781b4864f 0x17344fc8b8f1ea5))) (q (q (w 0x19bc2608e309633 0x2d1e2cc89749667 0x2cc440c8bd51385 0x7c24e1c87710fe) (w 0x6140bf4b7b8562 0x1c443928acc82ff 0x2e0664181b2830b 0x38825cdc4411eb5)) (q (w 0x2de458e4bcf8b5a 0x3d6a5edc5ad0922 0x18c45d74c43911a 0x1ac42e14baf8c82) (w 0xc11146b198e6 0x1e5c3cf86b49897 0x2c9c3528491023a 0x4762d68edf11c6)))) (q (q (q (w 0x1ad60018c4b1535 0x226222fc45f07a5 0xebc3578b070e32 0x237c46a8b7d0fce) (w 0x35e432280bf0722 0x275c541833b0262 0x227475c81a310f2 0xe2c23d8411145a)) (q (w 0x12f45f98b0e9133 0x364459881590ba2 0x4c46bc864511aa 0x28b42d687f913ae) (w 0x1da42c98f709897 0x2c3c3868a0f007a 0x25ac1e387bb0d9a 0x238c3f1888d1186))) (q (q (w 0xc0c1b18b2311d6 0x2a0c232839102ea 0x22644fb86731896 0xc2d685cd0f22) (w 0x10e423d840909c6 0x2bf21e3c38b08f2 0xf1e1e388998f7e 0x2dc44694c4b8006)) (q (w 0x1efc56989b315fa 0x2c6c35a80031896 0x10a625c0030086 0x2c1a1e3c003078e) (w 0x1f9c5c488c30d62 0x25d447588e30e7e 0x196c33c867f1646 0x5ac1c8812b0b5a)))))) (q (q (q (q (w 0x237c3da8c428d63 0x18b4621c5c11b22 0x2a0c0b586b11afa 0x69c2e685b91d72) (w 0x16b43c8838b0256 0x314e21c84788d63 0x2c8c3f1896b0f76 0x1ac44fb81650ce6)) (q (w 0x35e2358c38b0f22 0x1ac262dc87f17aa 0xe2c5fc8e3d0e8e 0x166c3b546b18e46) (w 0x2c6c358889898cf 0xc58d83c715a6 0xf1e0218c4b0d6a 0x2a52358c7c11339))) (q (q (w 0xc9e5438a93064e 0x1ad65f9819716f5 0x190431887c1064e 0x8743bd87210b9a) (w 0x2a52193c791078e 0x173454986490d6a 0xc9c3e0877b0e42 0x2a2a193c3c7043a)) (q (w 0x8741938c4b8f82 0x20345914327878e 0x2cc420b84211eb6 0x237c46a8e9d111a) (w 0x4ac2d68d09188a 0xf1c3bd816b0722 0x310a406c04309c6 0x29b40b5880d0c82)))) (q (q (q (w 0x4ac53785ad0f82 0x1ac4021839d1916 0x203619383c71456 0x1a8c32d862d1b21) (w 0x181c2d1816b0d42 0x20343e08a8b14da 0x28ac02186b10256 0x355a193c327078e)) (q (w 0x1f044f18d0902ca 0x10c358812b0b5a 0xf1c515877b043a 0x12444e14327864e) (w 0x32fa406c85f1d3a 0x16b440649c38c0e 0x20360b583910256 0x1a9442587371c7d))) (q (q (w 0x324435a8b111097 0x170c46a88db17be 0x1dec10e8ad505aa 0x1c842d685cd1e5a) (w 0x1a425b85108d6b 0x16a424582d51887 0x26342e181b51c6e 0x2e2440c87e30d52)) (q (w 0x221444587af049e 0x5ac2208f5b122a 0x16b458c86b5150a 0x4ac1f48ac10e42) (w 0x10c1e38a2b136a 0x193c327153a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,981897982156128310),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,89464347826474012186419205),(23,62871669684270893469147278),(27,15099961385),(28,98967322140813),(30,71939646596761015184359593),(31,108312969494662),(33,761165517469425716),(40,128450951049373550557331463),(45,7600914342913118437519),(46,321047155025504792638101754159215139189909801022988308),(47,1035941177416278159),(51,119860593524860),(53,869295344738861086),(64,10773348932546904498180),(65,1013429776953188476),(66,869295344739172509),(68,7674750854955969683591),(73,65289853509024612403519621),(84,12953510063),(89,257522661479593917990119702536),(90,15033401465),(91,7674638263315883761806),(94,544759511306613043529272934533),(95,37783433354946641343717405),(96,104465886920727),(98,1040455222470844551),(99,38365811920806453636391324482660539411576364630033),(102,1035947774888738918),(108,419245489656327940694835022079388746301444),(112,684615318785925141),(115,10939727924),(118,8523409190730717511876),(119,9150409306713055330424),(121,2150183033198643116711202311913476),(122,869299191419101321),(124,7674534665130284777605),(130,824253300681728150),(133,108202919607636518030991401),(134,118757524660360),(135,7010478902823754031246),(138,7416280248647771259004),(141,1906761925468508367274303178326035),(142,2535558723118196651330077731495958),(151,106115154387103),(154,106115020169373),(156,207993875794555023565875363844),(161,2109586025132282222282367259844616),(170,136902620119112),(188,84122707066889),(189,3456732573873856003056359062939966033562222596),(190,212945636025492529259076435972),(191,6715330999293802741814),(194,1121524411662123080),(207,963870386419859607),(209,869291496649801887),(210,963870386419851397),(214,2109586026038976586993339275091988),(221,1071982620496699568),(222,99135754491495030840434705),(233,8560329699376321839238),(245,267426484283635815526437519368),(248,75264155630653002701127814),(251,15348159483824466067464),(254,819742001922236439),(259,1013420429359128711),(260,9150287705672744869909),(261,68010231742057156204273716),(264,9150620954450769551431),(265,119688268305299409180672066),(270,136904298799273),(271,1906700024235119248655621244010518),(273,16643981377),(298,106115154305177),(300,824242854582845564),(301,231979223440663917566649083371293077455485437705601028),(302,972870438513442949),(303,1040449724912705683),(304,1062977070844739758),(316,10773348923201055662084),(317,14610298719827592028177),(324,1540278907021221919),(325,761194658957279365),(326,810742502202318980),(327,93695551328666912121331753),(328,1026919682631049348),(337,10846928735012546469894),(338,10847144907794660253702),(339,10847144912193109417990),(349,819750800968704134),(350,1035923583082487942),(351,1035927981531652230),(353,68010047270111171421732997),(356,136901277941812),(357,11274756136),(359,12953493677),(360,1116976274297233449),(362,1026930674525446213),(363,7121258456353955020901),(365,106115154436246),(369,12617996332616565317651),(371,15100870713),(379,1121506819476496534),(382,5645383810372063952950),(383,15237452002731642806327),(384,1806001728584532012),(388,68010268689595098369458332),(391,118758464233607),(393,767553956484439344097144332313),(394,102266259734690),(397,110512261349521),(400,123709823844433),(401,901327947572963502295234478148),(402,11437373172956122243091),(403,68009161664213813666963541),(405,41376927459830768549340353820429172872),(407,12544240884268099248148),(410,3991983132392807325053001755931206494487461892),(418,14942295089804420415504),(419,462800636086631481998646253099472864296966),(421,1013428677374435525),(423,13208337187768711503919),(425,67102725657544451289243783),(437,14905446628855839596585),(438,9150301217023463555192),(439,732891939054790170753278222344),(442,32038895664264827462058000),(447,936844940431990924),(450,869296994543485073),(461,1835129),(463,127558852403366),(466,9150598491985956544632),(467,869299742987010207),(474,136352327770232),(477,869291495978688669),(483,1116985623300464725),(494,113260906021007),(499,131407076245678),(505,945896810490084448027151941678),(508,1013429776952918153),(512,1071984269965263020),(514,1270082716897075218),(515,124826092160020613624643610),(518,8301940140817106763921),(530,127008962560166),(531,851279847053607069),(533,869298643609600157),(538,869298644079460514),(542,122105418783589787358388268),(552,1044962120432017543),(559,824254950217605270),(560,67102467358087024028598414),(564,106115154411670),(565,123709957939353),(566,89765140462371964467937312),(574,80273342496835),(578,227056332455986),(579,887298196832829572),(580,896305396087570564),(589,11953868503918762827780),(590,11953940561512800755716),(591,11953940565911115702276),(597,1031448023216103557),(599,954875284611965060),(600,1026932878649892996),(601,1026937276696404100),(602,1026937276964839556),(611,12027664488512367419398),(612,12027736546106405347334),(613,12027736550504854511622),(621,963883583378350214),(622,1035941177416278150),(623,33551491928950896100589612),(624,1035945575865442438),(626,65138175644225916512769857740842532870),(641,1013431976244936861),(651,591805464962424588981524570308),(652,869294245227544735),(655,38552236762379290300358854035607560214),(656,15053020595190753755202),(658,923326993851793540),(660,113944468547433687712981017),(661,932334193106534532),(663,972878135497531528),(664,986377388634980484),(665,9187491977934352736390),(666,119860593524899),(675,126034354081518715711144013),(679,130857454641328),(690,13208337187768711651407),(694,1071984269965525196),(697,1013428677843869841),(698,68010268680582949835628694),(710,26297272829391227653955609),(715,932341890560434316),(725,84626873547985631519580168),(731,487333532955966191557898434356806246760452),(735,28413151353713249686683668),(740,125359158239381),(775,2109625644049759195788039638269977),(780,3456759796463128548495021636956875970997960708),(782,1531276106215890964),(784,1040450275608436886),(785,812134912718499531937448271940),(788,123709756735643),(803,8486358058452787724441),(804,574435614100210621241642098761),(805,2150158272886700121074969509773318),(814,2150175607069896720337864199553028),(815,14610298741271156064322),(816,869295345208934557),(818,255044967753976253774043537433),(822,93089354384378223936118804),(824,106115489874079),(834,1121523314164293729),(837,106115154485410),(840,1013428127551529110),(851,123709823844497),(856,105563317837848),(862,74961702855362755492569208),(873,8449622206189340754073),(877,1062976519612530855),(879,131404995559591),(899,1071983720276615337),(915,9150634525732254580777),(916,1013427024415490181),(918,106115490046114),(921,972894628037730454),(922,999917878961758361),(926,1639378441399271468),(930,130307430383788),(935,1648378493358686254),(939,131407076188334),(940,1121523316177813670),(942,12952526909),(943,1035941177416278153),(946,1071984268623061157),(956,1927607717301207090),(966,93091014622876103306788905),(969,7261357684282907819923501408944169),(970,869298093048455313),(971,31133566511758590756855830),(972,869299193835176081),(973,93091014604860055328292869),(974,123709823721625),(976,11364045558875070693396),(983,51675888519170896766096871935443124244),(987,869298094457766033),(999,1751936540138848260),(1000,118757524684821),(1001,1769950938648330244),(1002,548888),(1003,1787965337157812228),(1004,124824616366432827151122451),(1005,1823994134176776196),(1006,1044941228167471268),(1007,1842008532686258180),(1008,126034501659974905484714052),(1009,3514711),(1010,3514653),(1011,3547445),(1012,130869356172006858332340249),(1013,126033542186047456325828627),(1014,7261870192367526602089158662348838),(1015,761192459464155260),(1016,869294244757758097),(1019,106115355779234),(1020,106115154329757),(1021,127558852092039),(1022,257517220870620737397615394824),(1023,3481873),(1024,3547409),(1025,1751958533056086060),(1026,65894390187793823386845316),(1027,869283799195951249),(1029,13208337187768711176199),(1030,17614035724257525021265405172185997337),(1031,869296994543542434),(1034,3088695),(1036,3514649),(1037,3547417),(1038,1013431426018943123),(1041,3318043),(1042,10604191774),(1044,84930433299070833855250452),(1046,106115154305174),(1047,3547421),(1048,99135754586077220420763656),(1049,2941225),(1050,16040517807),(1051,3514655),(1052,3547423),(1053,869291496784019613),(1056,3350817),(1058,3219749),(1059,3252517),(1061,3992279879552103317006474286073428346273300500),(1062,3186983),(1064,3252519),(1066,972878135497531540),(1069,16710639668),(1070,118209782243481),(1071,11363577188362450542617),(1072,3547433),(1073,1013420430231675033),(1074,49187358565167906968323662714765377540),(1075,16711999704),(1076,2515281263158786803703400460992540),(1077,1121496371095347241),(1078,1842030525603495980),(1079,12953444519),(1080,262472305868950137102397882384),(1081,218259904036963),(1082,224307217989731),(1084,869291496180039839),(1085,3449141),(1088,1026930671908069381),(1089,153521491862242325274445398036),(1091,3449143),(1094,3547447),(1095,84626873593021627793309703),(1096,981897982156111924),(1097,69519950026403262925840521),(1098,125907236135081),(1099,1044961021390299300),(1100,136354475253880),(1101,4706043976286440924873786215661721),(1102,869287647687991453),(1103,31133566349611409837785129),(1104,123709823836361),(1105,3252549),(1107,3252551),(1108,981897982156013608),(1109,869298094457823394),(1110,13134568226422474448932),(1111,991339),(1112,3318087),(1113,6715425574331791884309),(1114,84627500849874128328622087),(1117,1531345375045763092),(1118,14905446628856040955950),(1119,15089819494548301324294),(1121,1878068121400131634),(1122,123709487833241),(1123,107599010100150317097918532),(1124,1945622115810689074),(1125,136904701649111),(1126,8264952076524132671509),(1127,1040453574210543817),(1128,80273342496875),(1129,1013428676904427673),(1131,13208332683068834390054),(1132,309515538334606165947242061853),(1134,12618036865012607475737),(1136,13208364209916567396390),(1138,999899734335545494),(1140,8412535051706494820393),(1142,1071967223843987592),(1143,1866192158127677661704168086339601),(1144,389300641935207681905832873525591345864708),(1145,70126110063686956488917124),(1146,12617964804669790674951),(1147,756685010740740136),(1148,74961001793487122862399608),(1149,1026900988382969956),(1152,3514721),(1153,900800198816596040),(1155,954843394345042004),(1156,864771401797632064),(1157,80273342496892),(1158,963850593599782998),(1160,3136194219649335025689),(1161,309521885785468468857410125844),(1165,69521536635570077278871702),(1167,3449191),(1168,3481959),(1173,257522056942897136030431387656),(1177,819735405523927094),(1178,2109568691251464602314677927723016),(1179,1035908187637710950),(1180,12655029431252921384989),(1181,684627416702812184),(1182,1008886589873487968),(1183,810728206269186100),(1184,657604719426961424),(1185,75261388078547860724064278),(1188,31133566489239492302766102),(1189,89766542590559752770986025),(1192,13134550211474074664996),(1193,107598382910851808959569961),(1194,1032473428561865710277509947433),(1195,1067447680156934276),(1196,959377232891158676),(1197,1044961021591658672),(1200,3383679),(1201,419245489656327940694835022079390155702278),(1202,8486475169635688054937),(1207,900803498021822473),(1210,1117012568181407864),(1211,999917878961954969),(1215,7268841412844082880644),(1220,2150098843603716468584700197396484),(1225,123709958062225),(1231,12102005439999112716358),(1232,9150409303414520447096),(1240,84626873656075871068520467),(1244,12654745688531666354198),(1249,136904298971337),(1250,15680200880999730036744),(1258,84627943571747290721992712),(1266,711649014467035166),(1274,3837386685927465279550),(1277,123709823844557),(1279,12953452605),(1281,186922681524277),(1283,13208413748962578186278),(1284,36573843236354982177611796),(1286,1013430876867518665),(1287,127005338443912),(1289,8523427204579471057065),(1291,4464598511229094789156),(1293,84628017489329076144701465),(1295,99135643833552435346219033),(1297,1693419987324559413),(1300,810733705034899477),(1301,136904298537113),(1303,255046175978743031858834210824),(1309,247610980104290664207699984388),(1317,13909313449923613081608),(1323,70126220802709189689622685),(1331,484616593549198387544603745687694238883908),(1335,1491011),(1336,983027757818548728225922727940),(1344,1032472521277227706945060118553),(1348,1013431976714764495),(1356,13134550210374361653293),(1360,1026930674525741161),(1362,215420307399721715249061290004),(1363,70125667467947571225632921),(1364,15033761832),(1365,7969961814377993674887),(1366,6752319063033396625460),(1368,8412399899736201928725),(1369,1062977070777794597),(1370,12580949705037439074324),(1371,2150190453584401461496005454520324),(1372,1062973220607885481),(1373,262468981064678267941168398340),(1375,28317776298905680239081928889019472716925268705284),(1377,102762421323924269040902169),(1384,8486502191785355886792),(1392,1531292598890307652),(1399,846805998752061319633449828380),(1405,3991977687542609296293890848450006720660520964),(1410,31243389005765665069713163695759101066897485119508),(1414,107598235323386772274356229),(1418,212949263467218831024366600196),(1422,12618036868861838114889),(1423,136904768675993),(1424,99517413433477),(1425,1540282755446382614),(1426,227806659411186194648897077268),(1427,3416421),(1428,1860038328989564950),(1429,232759024105024499357919133704),(1430,84628017358723585962909721),(1431,227806659411186194648897060872),(1432,3383639),(1433,33249297426094277419196438),(1434,29319587378422851043532808),(1435,3383607),(1436,2547993),(1437,10367349423391681953814),(1438,153521491862242315378102550548),(1439,126033652947595385855451156),(1440,3416445),(1441,2150190453584585897409895756611588),(1442,14647012062339038109700),(1443,74961702832839809687953528),(1444,84122572750871),(1445,2810137),(1446,1265563178176757782),(1447,8302039248048467902494),(1448,1540282755446104086),(1449,11437260579666835972118),(1450,93694961032856553415680031),(1451,1531274456680013844),(1452,127005875159175),(1453,1013406682913538184),(1454,13208364209366676987945),(1455,93089501971846011145134105),(1456,945894392933638166542572634174),(1457,12147720312),(1458,299612924788344183534219632660),(1459,13208364209916567396422),(1460,8006751685094735937600),(1461,1121515614495211592),(1462,1121515614495309896),(1463,977365239832772680),(1464,977347096280104984),(1465,8302034753246343667857),(1466,2531613),(1467,12654903335411828523040),(1468,1544781406935744532),(1469,75264155630653003640676486),(1470,1860053722890649650),(1471,124825428261900238379884582),(1472,11400340056725499592724),(1473,860288145685758111),(1474,136903694819497),(1475,107598235323379625314820132),(1476,3416405),(1477,11363739315200122454036),(1478,1866130252360779871084523250941964),(1479,117658348388447),(1480,1044962120432017577),(1481,15385147564608570695757),(1482,3449173),(1483,1866192158128120523177374324523020),(1484,1121520016703086742),(1485,11437373174605322559513),(1486,16711876809),(1487,12986944727088527310875),(1488,7121303497298836471967),(1489,12953551017),(1490,255046176864326375480163336233),(1491,15385052987366054699085),(1492,99135754491495030840434713),(1493,16711122996),(1494,9150274193224595308596),(1495,2535563671855448907461402672087084),(1496,118209782292615),(1497,16643981409),(1498,136902620020788),(1499,109959216431156),(1500,3088693),(1501,13134550210372348305444),(1502,574473094970082794893888102536),(1503,972895730300788883),(1504,3416373),(1505,1116972980930379896),(1506,10367340416192292995092),(1507,2793781),(1508,210474592166826171374978236436),(1509,977365239832690760),(1510,972894627769155717),(1511,31133566520768538924982345),(1512,257522057164249056065618214932),(1513,1035950523265114246),(1514,3514709),(1515,1044941227764777096),(1516,127554691555464),(1517,31133566520765790011596820),(1518,8302007728899599098006),(1519,3383655),(1520,2941285),(1521,13171443699621292458022),(1522,110512261324936),(1523,968373436358566035),(1524,1819512527466643500),(1525,12102005421855090442248),(1526,8486475169636828758150),(1527,11437260579666835742739),(1528,1071984268623323333),(1529,127005875314838),(1530,118210453495967),(1531,12953567401),(1532,1071980419862626473),(1533,36572293687334791498874900),(1534,129756332302511),(1535,689133764974657566),(1536,703187724824897537175839735820),(1537,1335417),(1538,1035932380182200488),(1539,881444743842984925567394422825),(1540,905329639316308104),(1541,3121461),(1542,3121509),(1543,136903559659604),(1544,93091014645394101443641389),(1545,972888030699503761),(1546,1866192152083048680727911529127956),(1547,2793769),(1548,2531625),(1549,732891938021731965830582009881),(1550,128150748948012475185659933),(1551,136904768757913),(1552,227806659927695028712764522516),(1553,11363568181163262910484),(1554,963857191877664901),(1555,123709555400911),(1556,762608847153466280123480440852),(1557,4828598669014896731004698670680720785988198438),(1558,11363464596172743024676),(1559,1026918033095172228),(1560,136904701575369),(1561,12581147876616525348872),(1562,11437260579666835972134),(1563,1396151622304178214),(1564,107598235332395619655786537),(1565,2810167),(1566,12544222866021097578525),(1567,10201341976),(1568,107598124629397786098835497),(1569,8560226109437797523465),(1570,8412616123095850721344),(1571,106115624206397),(1572,1540282755446382662),(1573,109964048703560),(1574,1400671166997774358),(1575,12654718666383810674710),(1576,3514697),(1577,12953452607),(1578,869299743725289634),(1579,12544240884268099321929),(1580,810733700538114069),(1581,11400650834240671752221),(1582,108202698242201285109932073),(1583,15347943288499343622152),(1584,3579082729299831734292),(1585,106115489980583),(1586,113944653082425120482689044),(1587,1062977069167222960),(1588,10847144917140509089798),(1589,8783305928289494672221831728390182),(1590,8412616116498780954676),(1591,8412616117598292582454),(1593,11363577185613537116185),(1594,1783483730447679532),(1595,7261870194180952373618037546737702),(1596,99135754459968184181399577),(1597,14610298737421724516418),(1598,127006345191593),(1599,999920078253449373),(1600,227806659927586938473215590408),(1601,2531609),(1602,136351589531748),(1603,7379400237759766667285),(1604,127241508693904909555367944),(1605,864791196093325337),(1606,869298093518241951),(1607,981897982156210240),(1608,3481929),(1609,12138209819673881657352),(1610,1481731012152557588),(1611,756683907134595081),(1612,732897077100375133605813624840),(1613,2793753),(1614,11437233557518174904345),(1615,136897519493157),(1616,2810165),(1617,3481897),(1618,2109509262572796317218077564633096),(1619,1265559329550417942),(1620,215427259092119380839597547540),(1621,1540284404713824326),(1622,215426352397754669868924583958),(1623,1035937876733272169),(1624,84122706968597),(1625,3449113),(1626,12885917793),(1627,6715326459403781218327),(1628,10367322400144314630164),(1629,11437233557519181594646),(1630,1013430327178879174),(1631,123709958062281),(1632,1540278906014556182),(1633,14227873876),(1635,732891031327367257607480066056),(1636,4464575992129231691817),(1637,732891031327367257607480066073),(1638,3579060210201176481821),(1639,93693817303195486557224967),(1640,7674750854955835465861),(1641,93694038668630720082337817),(1642,136904768561305),(1643,8597223188624259342486),(1644,936841641494454414),(1646,7084252354570109820981),(1647,102761830983071316857487369),(1648,15200585535083281694788),(1649,11474145060614866092052),(1650,118761685573767),(1651,2924887),(1652,8302039248048468779060),(1653,3137817),(1654,26297162157928486757777439),(1658,8302003217603390636168),(1659,13356163207),(1660,16711950537),(1661,124825649627337670324174870),(1663,12544348967910376710164),(1664,12544348967910376710169),(1665,31133234447846165530722324),(1667,9150553435095270719608),(1668,841868142865338988141386137620),(1669,1482915),(1670,2150128559605231334346751075393563),(1671,12080586804),(1672,17613609726801645310645872814238875652),(1673,37480722203628425615786028),(1676,972895730301067411),(1677,15237474523479968129046),(1678,136904768757975),(1679,881516070503235676836121051156),(1680,124825059254940277282226198),(1681,1603340298196131876),(1682,51177813389013529809865595747207389204),(1683,8597155634077945364633),(1684,12281241623),(1686,487301631484059930168359232224634370834436),(1687,972864940955279495),(1688,2535603289261842429467073706270749),(1689,15089828501747556081668),(1690,968374535333118076),(1691,703177750965524787600768081940),(1692,93693817303195487094300710),(1695,114852565098902885036040252),(1697,123709958062287),(1698,1013428677844271263),(1699,136904701649049),(1700,1013428677374484637),(1701,123709555318941),(1702,1013431976647655581),(1703,1013430327178879133),(1704,3481957),(1705,118757524684933),(1706,12618036865012607426579),(1711,127558852329543),(1712,127558851551271),(1713,10201538584),(1715,130849199235121),(1716,855787295844065437),(1717,136349643415576),(1718,16644243480),(1719,103366240837765),(1720,8117414171977157157012),(1723,2109620692288900960889202582781972),(1724,12544348966810663952413),(1725,14228070484),(1726,74961702850860256048349336),(1727,13422764104),(1728,15436030054),(1729,6896281739058667973788143892611076),(1730,103915929854108),(1731,12214804534),(1732,1572985),(1733,252563344724350999821138575364),(1734,869298644079050780),(1736,3468402264857574031380),(1739,3088665),(1740,36573843218329037118291976),(1742,13134568226422474448964),(1743,13134550210374026240036),(1744,99135754491495030974652441),(1745,84627500849882925092773908),(1746,99135754568056224505602065),(1747,8412417914134711181333),(1748,1026940575633997924),(1749,963883583378350231),(1751,968378385771577503),(1752,232759024658426821569205682196),(1753,12885917817),(1755,12064648055249806393410),(1756,127558852468911),(1757,262474118076930293647676858374),(1758,869298094457880751),(1759,972895730502393991),(1760,1531274456948449348),(1762,99135754586070623149162501),(1763,255043456596755788029891911700),(1764,732891939128536614101445804040),(1766,1482849),(1767,106115624304785),(1768,127558852591655),(1769,13208332683068297371689),(1770,16926990787607296603267080),(1771,70126220906306276918108296),(1772,86869740888159),(1773,2941239),(1774,8032705744873831698109764559454240),(1775,15301640289),(1776,122060219670551),(1777,70125667467949770584162437),(1778,8560329690579020873862),(1779,8560262142083443769477),(1780,12885696576),(1781,574473094970082798742581878982),(1782,6288096687799387791154188489515046),(1783,7895918079571503816727),(1784,15053002578593220976646),(1785,107599010100150317097787465),(1786,93695551301644764265496583),(1787,28317776302989068642133190450579977017154502541316),(1788,9150566960191495512184),(1789,12544240884268098854917),(1790,16711852233),(1791,1013428677307343007),(1792,67102983763327300746215558),(1793,1035950524204638342),(1794,972888032578576517),(1796,16644374568),(1797,11437256077716543168550),(1798,105564391579688),(1799,4381525421418350378097667254435984),(1800,11274821672),(1801,118757524668551),(1802,15827720793143261036564),(1803,63140865368410444705342629295335899156),(1804,972895729294188692),(1805,7261870192367526539034915118637094),(1806,123709823844559),(1807,1121527164670107745),(1809,6752265023136403062824),(1810,108202919607636519910301769),(1811,12618036868861838041110),(1812,732917933985353553754569646088),(1813,37480722203628425615786021),(1814,465523892125557326400555437718122614956036),(1815,9187523506980571906200),(1816,272378244514564324466885181462),(1817,12654934865557425012774),(1819,12617964804669589348377),(1820,11363464596172743024660),(1821,3394592769461463490580),(1822,1062977070509400240),(1823,267426484283635822124312592404),(1824,11437274090465718059030),(1825,69521425955105635424600198),(1826,29319587378422851043532822),(1827,9187528000683587739782),(1828,84626873647068672082255894),(1829,12544222866020157857817),(1830,108202919607636520111628361),(1831,1121520017173348505),(1832,12580949705037439189012),(1834,1013431976714756297),(1835,8117540287063193264261),(1836,8560302678878136598664),(1837,123709958094993),(1838,1071984270166843593),(1841,93090424327065744601137181),(1842,16711876777),(1843,123709823819977),(1844,1013420428419604630),(1845,1013431976446255249),(1846,2924853),(1847,118761685901462),(1848,1121520012542263444),(1849,302086991293749620346058063892),(1850,93694038664126020943290390),(1851,11437260579116945760281),(1852,15680200877151237996552),(1853,15385134050509878386741),(1854,1396146124611641369),(1855,8560329682331811217544),(1856,122060287959175),(1857,84628017358724685071810568),(1859,972895727280898183),(1860,9187518998432269648040),(1861,1121523315305422983),(1862,12544168821175362166809),(1863,84629271876933285769805832),(1864,7674768869354344947848),(1865,84627500849877976820662289),(1866,8560081976655523029127),(1867,93091900048575593386844180),(1868,1693419985244168233),(1869,8302025743848535875743),(1870,210474592166844187422956601364),(1871,1400686560898859058),(1872,972888030699503751),(1874,586853704731496090487578239174),(1875,12617996332616565071891),(1876,126035018141776923609833493),(1877,136902687924377),(1878,846844682090599971607034511382),(1879,981901280825409620),(1880,7822126636516986896468),(1881,1013428677710053533),(1882,59489605699247644798192750719882567717),(1883,262470492037476332793527459884),(1884,106115154444447),(1885,15089819494550180372486),(1886,419245489656327940694835022077740619825158),(1888,1693419987324543001),(1889,846844682090599974905636642838),(1890,124825059254943575884357657),(1891,8117540287059636330629),(1893,1040457421293019305),(1894,129757942775889),(1897,1932095923027615766),(1898,154489504727096),(1900,31133566520765789206003734),(1901,123709353959581),(1902,954862087519248519),(1903,12618036865013211799574),(1904,107598235323386772274618404),(1905,2089338279360887753966861708214294),(1906,13909097250749998596104),(1907,7969961814377993781383),(1908,13909097263396060184598),(1909,11437373169657520111635),(1910,2109620680803662948188856632287240),(1911,84626873538978432130621448),(1914,824251650810216583),(1915,574474001590606476477851811974),(1916,8560081978854747472005),(1917,972895729159970963),(1918,124825059254940277282226201),(1919,1013427024415588488),(1920,13422567496),(1921,15435874401),(1922,136354475253856),(1924,1071986468787191953),(1925,123709957972125),(1927,999917878961578119),(1928,8523409192380991725769),(1929,11437373169657520111647),(1930,12617982821817683009561),(1931,119989097627488584571437060),(1933,84628017399257631876653064),(1934,252559716987521837668862312452),(1935,262463237744553761983627837444),(1936,12617996332616565121031),(1937,8412679160296561352741),(1938,6494015113553259995281),(1939,900799098633592913),(1940,462801633109047799366691630839095225655302),(1941,71335183682455599869984942),(1942,16711123044),(1943,262460819745340580137078677510),(1944,232759024658426834214059188244),(1945,968384432145899670),(1946,262470492037476332790507159556),(1947,99135754568063921825587268),(1949,170161456236156128327495548679529095905300),(1950,93091014604860055328464916),(1951,1044931881915957381),(1952,711654505246302225),(1953,7822122094977765023765),(1954,954848886466486293),(1955,524933729228546680282906247193),(1956,1013430876867526809),(1957,130305081458861),(1960,232759024658426821569608359956),(1962,93090424349583742737989661),(1964,66498890031625530464845957),(1965,11437373172956055117849),(1966,1540278906819698713),(1967,84628017358716988490416135),(1972,869295343463792670),(1975,49187399129987718734583325122975825926),(1976,963883583378350217),(1977,732891939054749636707565772808),(1978,8302030241949530955840),(1980,2150187984958800258232302042628102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677558 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4235ac7110f1d 0x1a465842e585ca 0xcaa48ace3f03d6 0x1c441588b7b0ff6) (w 0xf0c6b08e368657 0x1dec1954b199662 0x1f043df8a908657 0x1daa658c32718e3)) (q (w 0x1f1c57f4cc58e82 0x32c454e832719b7 0x2bdc51589ac864f 0x182c17281c69963) (w 0x1c8432442e5983e 0x2144c78cef8c8a 0x4740ac82e5132a 0x287404289cc85cb))) (q (q (w 0x3992172c2e519de 0xcac6584cef96e2 0x173467784e305ca 0x11ea172c39d0006) (w 0x108c79d4a5794ae 0x28a44c78cef8c8a 0xe2c52b4cf1873a 0x12442d6879119e2)) (q (w 0x307c4cd8391132a 0xd8c2004cf18e22 0x11e423d84330856 0x287409889cd19e7) (w 0x33cc67789cc99fb 0x2874354838b19fa 0x12442d6879119df 0xb946788a790722)))) (q (q (q (w 0x307c4cd4cf18e22 0x32c66788cb099fb 0x32c45b881850f1d 0x1a43fe41858006) (w 0x182c73881c70226 0x32c6322898e8ffb 0x26443908649113a 0x1ff44ca899b02ea)) (q (w 0x12f424882e50b5a 0x1ff60c2811d02b2 0x33ba48ac4911229 0x245439086490f3e) (w 0x1ff44d48a790722 0x124425e811d02b2 0x61435282e50b5a 0x2dc473283c6823b))) (q (q (w 0xc9c0218003023a 0x1cdc766411d878e 0x472172ca67030b 0x142c476411d8f7e) (w 0x299a324c7690802 0x349417247fd9d9a 0x1f9c3228423017e 0x236c6a88c9111be)) (q (w 0x2742172c4910b86 0x23b61958a25010a 0x12dc48acdd10785 0x2bbc1c8816b07b2) (w 0x22340d389bf13a2 0x299e46a8b3111be 0x2bbe131826505d9 0x1e4417288ed14cd))))) (q (q (q (q (w 0x16b424885c3073a 0x1734390838b0256 0x2bbc679884b09c6 0x2f7c35487210716) (w 0x170c46d8c9111aa 0xb9609585ad0922 0xc9a425cf3f0521 0x10c08e83c705ca)) (q (w 0x23b62c983e685cb 0x299e3b1876b106a 0x33be3c880bf0e6e 0x33ba678c65b1645) (w 0x1f9c42f8a730656 0x271c6bc842311be 0x16b42e68ac919e6 0x1c841c58aef073a))) (q (q (w 0x2e4428282f299e7 0x1ab47394d058562 0x273421180bf1d3a 0x29e41c883d91076) (w 0x16b43a987911a0a 0xe2c577878f0256 0x1cb268ac21d0e42 0x16443b587450676)) (q (w 0x2bbc35483e70a46 0x192468a88350716 0x1aa41c587210f1e 0x16b44ff8e729a2f) (w 0x1e441ec83910256 0x2bdc3528d1714f2 0x33cc10e86491a2a 0xc9c390838b0f1e)))) (q (q (q (w 0x10c08e86a9078e 0x26aa08ec7bf05ca 0x1efc3bd8af51456 0x26aa172c11d078e) (w 0x33ba679caf5183e 0x2144e787210716 0xe742d685cd0656 0x1d741e04cef9442)) (q (w 0x5ac1ec87af101a 0x2abc6778a7b0722 0x1dec271812b15ea 0xb9408e83c7064e) (w 0x87456542e58086 0xf1c172877b15ea 0x276208ec7bf023a 0x2c4425e8ccd010a))) (q (q (w 0x28c41ce85cd0656 0x2d22172ceab15aa 0x2cc28f811300d2 0x124435485ad17b6) (w 0x1db43fe40b395aa 0x10e41d387bb0676 0x35440fe8c8d08f2 0x236c6c889611922)) (q (w 0x4c461e863b11aa 0x1d1c3a9883b13b2 0xe2c0598b111c3e 0x198c51885ad0e42) (w 0x12445158aff05ca 0x26d47968eab15aa 0x4741e383270086 0x2c4446e806a8167)))))) (q (q (q (q (q (w 0x87456a85cd0656 0x3d6c3ae885e85cb 0x1f9c59882e5150a 0xe7446f88d5111a) (w 0x147e3bd82d485cb 0x16b410e82e50b86 0x4ac08e83c7064e 0x3992172c0430166)) (q (w 0x17342dc84e30c22 0x248c0b28ed28edb 0xa4c22c88e113f2 0xcdc19d82ed08e6) (w 0x148c2c8876b0e8a 0x1d1c41a83e71622 0x1aa41c586491a0a 0x19265c287250cc6))) (q (q (w 0x27644c6880713f1 0x36c431d8251047e 0x28c40b583d91b22 0x192458447fd8256) (w 0x2b543fe8a850ef6 0xb9457f86630eda 0xc9c02180b3034e 0x2762059c11d078e)) (q (w 0x130479a411d8856 0xb42e142e5898a 0xf1e4dc8b22864f 0x32b2260c8f9045d) (w 0x3902324c2a1098a 0x1ba23b6c39107aa 0x10ec21e46e989b6 0x10f65c183d28877)))) (q (q (q (w 0x2e2459f83470761 0x10e462343479782 0x75e0eb82248ffb 0x21d2112c60b0d41) (w 0xe9c23a48078fbe 0xeec5d08474901b 0x23e65ef85b6906b 0xeb46bb88770932)) (q (w 0xe4413886a51296 0x9bc30c49b987ae 0x2abe62785d28c33 0x1862324c1770c91) (w 0x237c46a888d05fe 0xeb4137880707ae 0xe4446f87e70756 0x12fc656480787ae))) (q (q (w 0x162c0de4ba18532 0x1c2438a8b0097b7 0x313e38a8a7a988f 0x2464487886111f1) (w 0xe4435282710d6e 0x183438d878e91f3 0x33361f582ca8e37 0x192a677c77517a1)) (q (w 0x8d46d8464b88fe 0xf1a68ac1650ce6 0x301268bc673089a 0x258a631c3cd18c6) (w 0x1d443724d258cda 0x29e43038a729a57 0x34f664181b49a77 0x350652f8cf914b1))))) (q (q (q (q (w 0x1fda6abc7510ed1 0x345a6acc4771ad2 0xa645574d1782ea 0xe4468b4d5b82ee) (w 0x35960468bc29abb 0xf32030c0610dcd 0x203c1794d6998aa 0x2845ec480f97b2)) (q (w 0xf3a5ecc9951422 0x16da6b9cc550302 0x2c9c6518921161a 0x9c435288851112) (w 0x1bcc0014d758722 0x196c3168d7c9b1f 0x365622c89f69b27 0x6400780151205))) (q (q (w 0x36b61c58aee9b37 0x20442f4db193fa 0x39ec532408198e6 0x370e64183b09b6b) (w 0x121440c8bd500b9 0x21dc43f8b371662 0x1762d6839110be 0x172242c67f0ae9)) (q (w 0x17609583b914de 0xec22bac4cf1a55 0x238c3f38b3f0d66 0xf6c71c46b391d6) (w 0x355e2c88d569a57 0x372e384870b15a5 0x39726b2c0971ac9 0xd543b14dd18ea2)))) (q (q (q (w 0x387e6ba828e9c0f 0x381a456c6f11159 0xe4c57d4e0786be 0x1bc44dc4afb872a) (w 0x1e41278ca49373 0x38863ed88bc994b 0x6da61dcc3b0ba5 0x182c3514e3580da)) (q (w 0x21fc5ea8b569c73 0x117e15a845e9c7f 0xea2720c61f03a9 0x1c416f4e5384d2) (w 0x2e860bb8ba080e3 0x35c06a83650dd1 0x35e0a48eb081ab 0x25da374c5ef1e21))) (q (q (w 0x61c0bf4e5d8bda 0x225e38b889682ff 0x30e22bac70b0ae9 0x1c2c6e84c398de2) (w 0x2aee2418aba9ba3 0x28ea72fc5b31e29 0x1bd464c4a3b88fe 0x301e37e8c069933)) (q (w 0x227a189c3e10625 0x12046c5489f87ae 0x21e613188789b17 0x35ca469c60911a5) (w 0xf5c3c94d73802e 0x3ce23f80f28f27 0x3de24a5c3d71295 0x1c4c6824e618902))))))) (q (q (q (q (q (q (w 0xb9624082e49a0b 0x3526bac3d71ae9 0xa7c70d40d586ba 0x2d960918b6486bb) (w 0x3ad247cc6f111f1 0x9c42db4e1b8dde 0x18661eb86188b6f 0xa3a726c6ef1c99)) (q (w 0x12445d2428f87ae 0x34560928d14974b 0x16da6bac6f11ae9 0x1fc74145b787ae) (w 0x3a1624885c29d07 0x1da230bc61710d1 0x16da2c8c5910eaa 0x1b5a434cbdf1946))) (q (q (w 0x19e435e4e9d85ca 0x2fcc2bc8daa8d7b 0xf1a383c7071d96 0xe4421f817507aa) (w 0x16642c7800e878f 0x237c63588d487ab 0x31ae6ed86d68b33 0xeb26d5c2470365)) (q (w 0x17242874ea384de 0x1dd465645c98392 0x268a307c16b0c1e 0x30ec7894c87990e) (w 0x296261dc67302ea 0x1af2755c9c70262 0x1a8c34e8eb18b3a 0x3afe35e869e9d6b)))) (q (q (q (w 0x239c44689210fd9 0x22343b647ed91d6 0x163c74d4ec991d6 0x28843768a248b1f) (w 0x1be43768acc9d37 0x2b2c3798b009d97 0x3dc401e4ecb9d96 0xf61868753141e)) (q (w 0x241a507c66f1b15 0x1bf45304d8b8efa 0x2d340d94ecd9466 0x57c5c083ac969b) (w 0x1d4c3b44b81872a 0xdae209836a9d9f 0x3f2209c26507a1 0x9bc7b74385870a))) (q (q (w 0x19fc06982329da3 0x3b4e2b880fe81a7 0x1c445bd80631721 0x3cfc19b829096f7) (w 0xd5c18a4ed785da 0x3bc61588ef686af 0x35f24e2c9c5102d 0x12245c84ef38cf2)) (q (w 0x2e0c13f8e7e9723 0x9fe0cb81911722 0x2fa25c8c3330629 0x2eea77bc415083e) (w 0x1e6e13b879b092a 0x3c725ddc3930755 0x34842e9844b0b6a 0xee45378b311d8a))))) (q (q (q (q (w 0xe3c3b44f0782d6 0x13963e984e49e1b 0x96a71ac1691c69 0x175a12dc27104d2) (w 0x5ac6908f07009e 0x9144bc4f079662 0x29bc1c8825a9e23 0x5ac65b425b8772)) (q (w 0x19ac2d985d2996f 0x1f3c40481369e2b 0x5cc53841378faa 0x16d417148098fae) (w 0x112c14a8c3485c7 0x333e0bb8cce9e33 0xec279acc55079d 0x44c1708c199832))) (q (q (w 0x3ce60e381c500d2 0x1e4a79dc3910f19 0x4b42db479397c2 0x2f0465189211e7a) (w 0xf5c1c888851112 0xa6c7748ec09e9b 0x3ba61ed83910dea 0x34aa5eccbd913f9)) (q (w 0x2f140d94f4f8226 0x2cc45a883aa978b 0x6cc40988111782 0x5d46268b549ea7) (w 0x2cc47614c4d889a 0x1e2c4a78945111a 0x262c03d8ad29d87 0xc0c18384649eaf)))) (q (q (q (w 0x3d8e1eb82ca9ec3 0x3d960ba816b1321 0x21843f380291e79 0x9c447c88ad1232) (w 0xa614d83910de2 0x331a47cc9c50371 0x6e2419c8d71066 0x324c27f49c59b86)) (q (w 0xf0c3b98c6a9927 0x183c3bb8c6b995a 0x370e73683b08c1f 0x1d9a525ca4b0f15) (w 0xa6c46b4e6d8afa 0x19cc2268ec29ecf 0x8d45a64f6b82ea 0x125435c4b4d8ce6))) (q (q (w 0x3dc637e8f6d84e6 0x2f7c2eb8d2911ad 0x3d6a694c4bd1662 0x9147494f778f66) (w 0x31363398c4c9d27 0x38927bccb3111b9 0x183a7bdcb1d0ee6 0x3df614d860f82d6)) (q (w 0x183e14d84bd0c1d 0x3c6a671cce31eb5 0x3a0a78dcec51022 0x18143c74cb99972) (w 0x3df61f08f7c9eff 0x3c6a7c0c3e70ecd 0xbca7c1c4410ce6 0x1bdc3074f85871a)))))) (q (q (q (q (q (w 0x218414d8c2a8c1f 0x3e1e2238be89857 0x348e1388d231855 0xba6abc70b1aad) (w 0x17427c4c0fd0672 0x2022241c4810906 0x34ca0b7ca7102de 0x3c944a0480980e6)) (q (w 0x34009826304ca 0x5c478b4d33802e 0x12dc2e789149e2f 0x39260b58e48922b) (w 0x3c9609381170fbd 0x175a458c8b110a5 0x34865988d210d92 0xf4a63cc4bd18f1))) (q (q (w 0xf940d94f8b832e 0x1d46e24f8d82d6 0x3a9e2da8ea69b8b 0x34b625e8d551a59) (w 0x2f7c67d83bd0db1 0x33ec3dc85d6877b 0x175450785d28db3 0x59411a81b68f73)) (q (w 0x33ee229840e941f 0x26627c5c2b91f15 0x3e3e16583e11ec6 0x34b65988bdf1a59) (w 0x12446bb877717a1 0x2c0c7c8c2710dfa 0x3e562f485de9f27 0x179467285771c8d)))) (q (q (q (w 0x63c3c78d270bc6 0x391e0c783d10bf2 0x391c457c8af1625 0x3e4c5324e4794fe) (w 0x29241738a290e2a 0x1e3c3bf8adf159e 0x1df467c8e650ff2 0x1efc54b8af90be2)) (q (w 0x1cbc5138b170f82 0x3b96772878a9f27 0x1b82457cf93115d 0x391c4574f938ea2) (w 0x1702457ca7f15da 0x1efc56c4aed9846 0x33e47cbcae51c8f 0x166c1f387649f33))) (q (q (w 0x34423b2c3030a46 0x18d409b4d11852a 0x1f543eb8c7b0426 0x3e6e2a480b0826f) (w 0x15942b187730ba1 0x3e7631580188ac7 0x178c2f2868309b9 0x176c67b84da9f3f)) (q (w 0x1b8c37383d10ea2 0x34445a283c28bb7 0xf641c88117024e 0xeac60587aa9f43) (w 0x302e21181310c8a 0x19c40d184290fed 0x1bf446342cf859e 0x3214463c49118ae))))) (q (q (q (q (w 0x357468b8a690eea 0x2c6c3df8afd006e 0x238c5938b890b5a 0x39ec5344c858512) (w 0x100458782850d8a 0xcec2c9803d0fba 0x10243b1876908ca 0x2cc23c847b0dd6)) (q (w 0x1d1c6428a4d0716 0x1f8c54d896b0f76 0x19cc14487c111c6 0x16b458989f7089a) (w 0x2bf43c885cd09c6 0x1b1658d8a830f7e 0x20645ea87e31609 0x39446bc4b058b5a))) (q (q (w 0x124c5e44c858262 0xf6c4cd4e5184de 0xe541a34fa387de 0x3cfc17343478eee) (w 0x93c11e89729e7f 0x278c11d897c847b 0x1941e9423d847a 0x260c03d8ac480cb)) (q (w 0x25f60b28b4c92e7 0xb825a6c4cd0bbd 0x9c403f8cc70686 0x3e960ca84688687) (w 0x2d327d3c4911b39 0x1a7a5a6c67b0bde 0x25bc51e4fa98cfa 0x1e42d54c97992e)))) (q (q (q (w 0x121c40280ec8b57 0x5400c800f019a 0x205461a4fab8bde 0x23ec09889b89f5b) (w 0x24cc49f801b126e 0x3ebe0c1818d11ee 0x3ec633d84d70bbd 0x3d22735c67b1cd5)) (q (w 0x6542434fb38b3a 0x840d94fb58336 0x1146c14fb7836e 0x3ee66fd81b30372) (w 0x16b47d38ce71639 0x394e2108e5299cf 0x170402280251575 0x3eee0d981b90b8e))) (q (q (w 0x3e5a7dec7c11211 0x2b927dfc8670c16 0x11b41704fc18f82 0x101a236c37300fa) (w 0xa5c5a187491a1a 0x354436b8b671be6 0x1e3443b887d17be 0x2d0e35284230f22)) (q (w 0x1ddc55b8e330bb1 0x10e462a83171686 0x1a941388c050236 0x1cb42118adb1b0a) (w 0x27243758715147e 0x1fe460f8a2b05ce 0x56450a8adf1546 0x6040c58907003a)))))))) (q (q (q (q (q (q (q (w 0x3e6456284bd151a 0x296c7df8add1f82 0x63c56b86730efe 0x2b94723818713d2) (w 0xd6c18782bc8237 0x182c51583cf07a2 0x3efc08d8f97061f 0x1e347b68ab68237)) (q (w 0x215c43b890f06de 0x11d25a1c6ef0d4a 0x1dfc1954d0d8856 0x108c60c8cc69be7) (w 0x176c4e482930246 0x2a3438487f910ce 0x2b9452d82711f82 0x1fc2718a150efe))) (q (q (w 0x2b6401b811b134a 0x359a719cadb1986 0xb846d088ad0e8e 0x328c6488d511c9a) (w 0xec443b887d17be 0x1fc13881230846 0x359e25e86fd006e 0x359c7ccc77f14b5)) (q (w 0x2b744d28adb1392 0x330c56c8ae51c66 0x359e50a87f90236 0x3efe2d9866b1639) (w 0x123c3ef87490a42 0x30e47b68d551c9a 0x215c5938b3117be 0x3f0e35286fd10b2)))) (q (q (q (w 0x1e346aacd551c41 0x243c55b87e71662 0x7ac45684951232 0x9c425e86a50dfa) (w 0x1fc4198297053a 0x2d0c7b68d549c43 0x248c5ef8b270fc6 0x1d9c3a38e4d123a)) (q (w 0x260c2d48e210e6e 0xdbc170836906e6 0x20cc14e82971f86 0x1fc56f8aa304e2) (w 0x3e6435286fd006e 0x38cc56e8d67151a 0x2b6408d89a515b6 0x1c4473f42e19986))) (q (q (w 0xa4c39082f09247 0x6da178cadd1db2 0x260c4b983e9049e 0x2d0e1c5838d151a) (w 0x4bc661c7c11519 0x1734612812f95ca 0x1c841794d558236 0x19cc17882910706)) (q (w 0xabc0cb805513d2 0x28fc56d8d55120e 0x37cc0ac877f05c2 0xb8451f85cd09c6) (w 0x4be09789e8832f 0xf441498ed90ce6 0x59409742f195ba 0x2b6c0cb8bf305e2))))) (q (q (q (q (w 0xb8451f811b134a 0x20b47e08a8c825f 0x3b5c3b141978322 0xa4c3a388111686) (w 0x3b647188d290e42 0x65c4f481650ce6 0x2b6c27186a5097a 0xb8451f811b134a)) (q (w 0x4be097877f14b6 0x4ba0cbc5cd1be5 0x28fc0cb8add0dde 0x4be56d84e305c2) (w 0x3caa0cbc5f11cc9 0x338a170c5230a96 0x1c845eb42f18722 0x3e443b98e849687))) (q (q (w 0x134413286e699c7 0x1c845774d559432 0x335638f8cd49acf 0x9b4456831d05b1) (w 0x251c593894f10c2 0x1240848b149c43 0xd3c64c83c5077e 0x223414d83e306ba)) (q (w 0x5c7de410990c2 0x28821a7c013001a 0xd3c518435d8e3a 0x1c766ed8f66869f) (w 0x74a58accd51421 0x24220e9c2650026 0x4c00680170f96 0x39745e985e48f97)))) (q (q (q (w 0x13da5e9c5ed031e 0x5ea2b2c5650976 0x5ee1c8811f0266 0x188e2c586231329) (w 0x55a6edc5b10b81 0x13742068b73040a 0x8bc2f0857b01b6 0x5c2f9867d0466)) (q (w 0x8161858013001a 0x11d410180f50455 0xd3c0e28157038e 0x3400b85b9132a) (w 0x1a0c06d40f5873a 0xc2c009822b045e 0x10341018474881b 0x17e40e2815701ea))) (q (q (w 0x81450e87c3145a 0x276c1ce86c30872 0x4c00b890d069e 0x16e44ca800d17fe) (w 0x103623a834e840b 0x178a341c6f31495 0x55c101840d0452 0x80e00680170b72)) (q (w 0x28c43df8b991439 0x4c00b890d13b6 0x8a64ca800d17fe 0x1784700857b0459) (w 0x19f43e18a1c881b 0x80c1148bc3081a 0x26545ff89db121a 0xe7400680170026)))))) (q (q (q (q (q (w 0x6fc1c582ea8407 0xd3c13282630406 0xbfc40141bf932a 0x124413c8abb1086) (w 0x188c18f8493091a 0x31443678d2b075a 0x25144a686830fce 0x1bcc3c5858b129e)) (q (w 0x17cc0348bc3143a 0x6fc0e281c10bf2 0xa841c88a271282 0x27f47998903053e) (w 0x344ca8bff121a 0x34ca0dfc0170026 0x5ec0df80df0712 0xa3c61a89fd0542))) (q (q (w 0xd3c4ca8a0b040a 0x359c174878e82f7 0x3d8c51685f9038e 0xd3a0dfc99507b6) (w 0x359c51642038716 0x80c57786eb0f16 0x81637a878a8407 0x814114c77b1459)) (q (w 0x80c47b8d751442 0x6fc0bd8b37128a 0x2ffc0098017121a 0x3a6a0bdc995001a) (w 0x3e7a0dfc6c30f02 0x23ec69189fd1e66 0x25145938bdf0f02 0x17b43c5894f128e)))) (q (q (q (w 0x1b0c3be8bc3037e 0x4c00b800d132a 0x241c3be8bc307b6 0x5c4868bff02f6) (w 0x276c4ca8013001a 0x6e74b801a82f7 0x5c0e287330226 0x80e4ca8013001a)) (q (w 0x80c2ff87c91439 0x1f9c51889950722 0x80e0df878b129e 0x5c08980d70035) (w 0x28c200dc013001a 0xa3c47b40d78f7e 0x21dc21c82e9166e 0x10dc00d847508f6))) (q (q (w 0x35c50e8c1f1462 0x181439981c5038e 0x5c1828203145a 0xe741888013001a) (w 0x16e41a789950722 0x28b43908dac8407 0xd3c10183db1ec6 0x1c846d6834e8407)) (q (w 0xf6c7b18a2d0543 0x240c25e86d885d3 0x6c14d89fd12b2 0x1f9c59883c10786) (w 0x28c44a78945111a 0x5c3be8bc30f16 0x16e41c88013001a 0x5ec101815905d2))))) (q (q (q (q (w 0x36c200dc6eb132a 0x253c44683c30536 0x6fe1a781bf0f16 0x6c0df8f7f1459) (w 0xe44101815905d2 0x1c6c508401b932a 0x32b46ba84bd1442 0x16b41c889950786)) (q (w 0x1efc50e41bf8536 0x28c44ca8c1f0407 0x3d421c859885d3 0x39443eb82130b82) (w 0x182c0e38113014e 0x28c45138a0b1ce2 0xa6c2d683910c92 0x56417486eb02e2))) (q (q (w 0x6c50a88f7037e 0x240c25e899513b6 0x5ec00b8013001a 0xba438f8a310406) (w 0x2f6207ac2a11ec6 0xc37586f30dea 0x80c07a8a2c8407 0x6e0bd801b142a)) (q (w 0x5c47b8f63037d 0x5d41508013001a 0x26542fc8e6481eb 0x3400d80f5121a) (w 0x1e4a07ac013002e 0x1bdc70f8c07088a 0x23ec014873b162a 0x3d447b8f630ef6)))) (q (q (q (w 0x4c00680171462 0x5c6c589950036 0x2f0a00dc013001a 0x3400d80f59806) (w 0xa3a00dc013002e 0x15bc26e417b889a 0x80e08981c8837f 0x23ec47b86a5118d)) (q (w 0x28543bd82a10b5a 0x3400b82590efa 0x238c5938b890026 0xc1423481590bae) (w 0xd3c42e8a19097a 0x27943398b15132a 0x2864182846902fe 0x34499834f10ba))) (q (q (w 0x5fe4ca80170026 0x3400b801b01ea 0x342c500401b8026 0x1f44a0401b8036) (w 0xda41c7829b05be 0x28ac23c88f705ce 0x21844b487bb0872 0x3400b89251242)) (q (w 0x265460f86eb0026 0x1e4400d8749069e 0x96606b8a1d1462 0x42c5b3835d13f9) (w 0x2ffc2f042a18dd6 0x196c3378675121a 0xba6009800d002e 0x12ec60f82590541))))))) (q (q (q (q (q (q (w 0x138c26e82e90e92 0x182c36180130abe 0x265400d80d7143a 0x33e4508401b82fe) (w 0x3d406b8a1d0036 0x6e009800d002e 0x2d4a06bc12b19c5 0x36dc26340f587b6)) (q (w 0x21f20bfca271416 0x9661c8887710d2 0x31ca150cca11c6d 0xba613880d7178e) (w 0x105c09381171e3d 0x30b479e8e530532 0x21843f38343198e 0x1fc1388a271416))) (q (q (w 0x19542e542eb8722 0xc162a6869c85ff 0x19dc188c64d0d39 0xd3e2268cd28687) (w 0xd76329864d0a69 0x10362f9818917b9 0x1f6a222c7bd1215 0x35a25dc1190252)) (q (w 0x1fc6668cc7182e 0x157e03f89d4898f 0xeaa2f6c3911ce9 0x2cc42e08b510f4e) (w 0x204c4088bc11712 0x16b401b807f036a 0x326c74246058256 0x157a311c5ad1d06)))) (q (q (q (w 0x17fc17f455f87d6 0x19d633b8e8085ff 0x2432341c2231535 0x2432367c13d0296) (w 0x243236cc1810316 0x1f4a399c091010e 0x3d6c09c4793822e 0x4e61dc8a6f064a)) (q (w 0xc962d682a110bd 0x2e02434c4231909 0x45e08b8ccd04e2 0x2e245938b870b79) (w 0x1d40378d2c91ef 0x25a626b8f9292b3 0x32e2505c29b1975 0xdec2154a218722))) (q (q (w 0x292e34085e2944f 0x2bbe14d84bd18d5 0xe2423c8333074d 0x1fc6e44b158f2a) (w 0x1860308de496a7 0x35da5b9c07f1dc9 0x194c4fd4b818d4a 0x48c21183b0970f)) (q (w 0x2f6620b8d10978f 0x306a5eec5671cc1 0x14e424f4bff8dfe 0x305e38a878e893f) (w 0x178a5c0c2711701 0xe2c1764c1b8cee 0x321626880ec98d7 0x2f8a09dc13b0221))))) (q (q (q (q (w 0x1bc43528c390536 0x2f8c24a825897c7 0xbfa5f1c3910f1a 0x1ddc05f42ff8292) (w 0x1d0c6334cb98ee2 0x2014266800e98cf 0x15c42a68890900b 0x35842eb45718c4a)) (q (w 0x32ee0b58b311dfa 0x1a742c9864d1121 0x182c5c38ce9044a 0x1a8c2ce8b4e998f) (w 0x24ac52e4b4f8d3a 0x305c4628a611d9a 0x2d3c3168cc714b6 0x1f42c1860b041e))) (q (q (w 0x168c52c85a912f2 0x298a671ca2b1466 0x35046a38a61174a 0x338c6a28a5d182e) (w 0x2d3c5198a5b0c5a 0x182c3448a2b198e 0x1f045294b4f841e 0x149c32b80bc998f)) (q (w 0xd961b280dc817b 0x2c0a280bd0415 0x3e44788978817b 0x2ff444580dd106e) (w 0x15642ab83c51a62 0x224414d844d137a 0x259433d8a51017a 0x740048a6514aa)))) (q (q (q (w 0x354c0ac8c1f0dd6 0x294c5a789df0c16 0x1a9451582e71466 0x1dec5308d4714c6) (w 0x2eac316885b0f22 0x2f631285710cb6 0x3e652e8ba50591 0x390a0a2c77b14c2)) (q (w 0x298c0a28c27017a 0x245158d471466 0x2f63058a590c5a 0x2f20a2c40908c9) (w 0x307a05ecc1f0e3e 0x339c52d45718e3e 0x196c33b877d14ba 0x294e4fd889090b7))) (q (q (w 0x196c6738a5d0cf6 0x29643848a6310b6 0x307c37580bd0ae2 0xb24305877b14c2) (w 0x29843d18ba490b7 0x28ac5198a591756 0x216c60f870914c6 0x1dec2b8877d14b6)) (q (w 0x19ec33b8a528ae3 0x182c2b88a5d0f47 0x2f605e8e4f017a 0x29622b8c04314b5) (w 0x1c2438f8a63174a 0x1bac52d80431466 0x3c4c38e8d4090b7 0x1c7634480370536)))))) (q (q (q (q (q (w 0x1dec530877d10b5 0x246a42dcc1f0c5a 0x28ac384871f1f5e 0x296c05e83b90c16) (w 0x195c3bd878f0ca6 0x182c312867b1122 0x246a529c85b14ba 0x63c6938cd705ee)) (q (w 0x29743c78a5314a2 0x298a17bc60b10b6 0x19dc52e8d470e3a 0x1a8c70e859d1122) (w 0x28ac519877b14c2 0x182c17b8b4f13be 0x1c766a3830e85ef 0x2f417b8a51155a))) (q (q (w 0x216e305869d05ef 0x178c7408183127d 0x3e417b80bd0c16 0x351c531885b0c5a) (w 0x1dec53086891a82 0x3a7a05eca2b1466 0x3e61cc8eeb0b6a 0x224217bc3630629)) (q (w 0x82c34e485b8cae 0x1a72105cc271e16 0x191416447a38f46 0x25e2164c9bd1756) (w 0x8d412289df0ae6 0x1e8c33b885a8ae7 0x2cba105cc270416 0xb24514807f0ae6)))) (q (q (q (w 0x28cc1738c6d137a 0x65c38f820b1a82 0x17c405e89990d12 0x1e3c3be8a5b0ef6) (w 0x1fe44de420b8be2 0x183c5d28a510c8a 0x28cc1738cf914b2 0x2f44cc8bab1402)) (q (w 0x2962164ca6114b6 0x296c10e80430dde 0x15ce3bd8a610efa 0xb223d1c7f914a1) (w 0x298c3be877b0ae6 0xbda105c20b14ba 0x10243b587690676 0x82c6878a688593))) (q (q (w 0x1d841be83e685ef 0x216e10e82e68ae7 0x17c42fe857114b9 0x246e35a820a8ae3) (w 0x6c449fc5a91e21 0x38dc23c84ed0592 0x277c40d8b31191a 0x340433988df11aa)) (q (w 0x295c4de8c591286 0x82c1958a5102d6 0x296c37585ad0716 0x17c42fe857114ba) (w 0xb9c05e89991236 0xcae2718bab1402 0x297c276c7bf1755 0xcae534832b0ae3))))) (q (q (q (q (w 0x364248dc38f1d71 0x216c2b84a538cc6 0xcae534832b14b2 0x34422b8c42b08ed) (w 0x15cc3b5485b872e 0x42e25b810a8ae7 0x100252bc1990bc5 0x10ce21584330ea6)) (q (w 0xeec338837d0855 0x13b62768a6894c7 0x289e3308a270f6d 0x2e2468083bb1379) (w 0x26645008b2311c6 0x2eac3be8a5b017a 0x2ab62768a5f14d2 0x2ab40b58eb914a1))) (q (q (w 0x13b452f80bd1332 0x28043d14aad94d2 0xa4c3a386e28f47 0x1e8c2268c9d0f76) (w 0x23ac3f1888d12d6 0x34540b289bd1646 0x1e441958aad13be 0x1df452d80bd1332)) (q (w 0x29a41058bab0e12 0x2242556c4ed14be 0x10ac33848918ea2 0x16ac0da89df1452) (w 0x5ac59188eb1036 0xdf43be8a5b0656 0xe3c4bc80791402 0x13b452f80bd1332)))) (q (q (q (w 0x29a4556838b1466 0xf3c0ac894292f3 0x25e452887a308a6 0x26645008aad0fee) (w 0x29a42768a5f017a 0x297c465820a9287 0x30c2465ca6909da 0x22442b649798c0e)) (q (w 0x6d45148f0b0c9e 0x206c64884fd0b9e 0x160c46f88db0d3e 0x16b432d892b18ae) (w 0x266403f8a610dfa 0x50c25f88be8b9f 0x26f429087a30c46 0x1fc2e786450c82))) (q (q (w 0x2eac5328a550dfa 0x19bc33589990656 0x29842d68a59017a 0x250c32d89c318da) (w 0x1df452d88cb14ba 0x297c534820b0e12 0x24fc59245cf89da 0x3164164816b0c8a)) (q (w 0x227423c8a51137a 0x28cc646838b1d72 0x2eac5008c6d0b9e 0x270c05e89990656) (w 0x250c32d867313be 0x1df452d88cb14ba 0x297c534820b0e12 0x326c5ab40bd89da))))))))) (q (q (q (q (q (q (q (q (w 0x1dec05e420b9d06 0x166c4ad40bd94d2 0x13b60cc85e68657 0x1f5a1b2c58106c9) (w 0x12c22cdc07500de 0x152c28484b18f02 0x2f466345098b96 0x173e2fc8734817b)) (q (w 0x37d239ac723154d 0x3447c447a39016 0x151c715480b86f6 0x22465938ee11f4e) (w 0x16f2465c70312d1 0xf4249fc1291576 0xe3c7844943832a 0x29ac3de80bc92b7))) (q (q (w 0x25a60a68ec6817b 0x70a4ccc38f0201 0x194463f41c38292 0x26f66118c3c8ca3) (w 0x2e2448287e70262 0x155425749c391fe 0x49c3c9403b8076 0x158e2b085628aab)) (q (w 0xd5e204832d06ad 0x39bc2f285070ebd 0xf4c1ee822a8a0f 0x325c0da475f83ba) (w 0x277e04d8f848f27 0x7c4004808b11e5 0x1c4430685f90efe 0x23ce012849a83e3)))) (q (q (q (w 0x163c500c67900cd 0x56c0b087d68b1f 0x17042a08a3a82b7 0x13542284a338b86) (w 0x29563df89a894a3 0x242c52cc7bd1785 0x297e3df893c94b7 0x2d62228c4d908a1)) (q (w 0x16b44344a618316 0xe601c855c94cb 0x157609f814d0a55 0x22c626488b118d1) (w 0x4e2534c1231ddd 0x3e341e28fb7009e 0x206c446816b0a52 0x31a41e14139929e))) (q (q (w 0x13742f245298782 0x2752553cbb117e6 0x24fc2e349d587de 0x19343298974927f) (w 0x2c961948f9a955b 0x173a36cc18f0db1 0x18246ff45cf8d02 0xa61eb80288d03)) (q (w 0x3e4a307c3e10c1d 0x1c5c1954b2f8e06 0x2d3e2f78c848657 0x277a0e1c5ff0385) (w 0xf5c78c49df8e42 0x20c637c88309763 0x35a174c3e105d1 0x98c58a40d787d6))))) (q (q (q (q (w 0x131e16084c6962b 0xb22611c6f718f1 0xfdc5ff42c986ae 0x31b60c58ee697ff) (w 0x16da458c04f1161 0x1d2459945b78722 0x31e61f08e829667 0x3e0a63fc3d71dd9)) (q (w 0xf647244c8587be 0xbc61ec82f0992f 0xb8264dc5351f55 0x1bc471042e18aa6) (w 0x2f8e1eb8be2998f 0x23da5a9c6f716a5 0x1bc45c048f78922 0x188e1f086229703))) (q (q (w 0x3292538c48314e1 0xc0c01e4ca586e6 0x5be241816e807b 0x1e4a241c6f715dd) (w 0x1bc46154793834e 0x30ae0998e5095df 0x2562175c3eb05d5 0xf5c12d495980fe)) (q (w 0x2b543798b1084b7 0x2c443768b0899af 0x1e263c480028ddb 0x2256140889b1129) (w 0x29fa44dc5671d6d 0x1cc6398872f1b6a 0x39ea458c5671161 0x4ac5354ce38f22)))) (q (q (q (w 0xb344584ce9936a 0x238c7478e371646 0x5ac2d680031026 0x275462185d49163) (w 0x204c00186eb0b5a 0x234c6b14c4391c6 0x1ed44588efc9a17 0x31cc5fd88771782)) (q (w 0x361c458c12b02d6 0x31f25fdc6c31a1e 0x138c5fd8d8918aa 0x1e2413182670502) (w 0x14a2691cd0b0f06 0x9e458b80010f5e 0x1741c8831f0f7a 0x2fec6c3812b02d6))) (q (q (w 0x21143c48a6f1a1e 0x1c04493884d1252 0x138c00186a90582 0x9e668587830d86) (w 0x9e41588c6b1b11 0x9e600186eb1a46 0x11ac6be8ce91175 0x16b42dc85cd0cb6)) (q (w 0x1c063fc89d8863f 0x21165358a310262 0xe639f8039112d 0xf4c20781e51849) (w 0xa3462a84110956 0x99c1c387f70762 0x35a21e9c6c11c7a 0xe403383d30e82)))))) (q (q (q (q (q (w 0x170c2e0848b0c5a 0x16b42e68bc11712 0x29ac51885a30dd6 0xe1c66243d3908a) (w 0x17440ac8b8f087a 0x28c41e988e30baa 0x1b9c25b8d890f7a 0x168c3c485ad0b9a)) (q (w 0xc375878304f2 0x102c11843d39ba2 0x2c8c32d8b8f101a 0x173447183cf02b2) (w 0x28a21ec26518aa 0x1b4c28886c10066 0x10f45c485c30916 0xe1c1c787f701b6))) (q (q (w 0x1d8436d88450dbe 0x36e42d185ad1b12 0x374400186eb14a2 0x1e0c13c83d304ca) (w 0x1b6e77989f8887b 0x78e21581e319f5 0x32c4fc817300a1 0x18ac40188e70cf2)) (q (w 0x127426188a50ba2 0x9bc169834701e6 0x103c20883b10756 0x18545608b170d52) (w 0x15043168bc107f6 0x2e242d685c30b82 0x345425589b48197 0x7940f389f91216)))) (q (q (q (w 0x78c4ec866d0196 0x36244228c55063e 0x1e243c38bc11712 0x293c1498a5109c6) (w 0x19c3c18a6b04f2 0x1d0418a8dd10e7e 0xc3758db9087a 0x14c2065c3d304ca)) (q (w 0x310a079c4ab1ae6 0x79411781590d7e 0x26d459689f90cf2 0x31540f189d901e6) (w 0xc5406588131b12 0x10f439f874100ce 0x1e0c2d1878914d6 0xc3758a511b72))) (q (q (w 0x1ef41e982651ba2 0x3ce2c7869a8197 0x16f4674862d0f39 0xb1c77541e38b86) (w 0x333c3f38b8b100e 0x7961c888df111a 0x33a43408a0108d5 0x122c25181e303ca)) (q (w 0x2c5c35485ad0006 0x29ac3c48d5d13f2 0x1a8c40e890a83c7 0x12ac06289d91bfe) (w 0x79467481310c12 0x1aa42d185ad0006 0x9e45278a6f0d86 0x2a146ae89f9162e))))) (q (q (q (q (w 0x1ef453587890196 0x207401c80f283cb 0x1b4c4ec890b099e 0x4c430484ab018a) (w 0x27e453585a319d2 0x1ebc16383c283cf 0xe44001816b1162 0x26d430480f2858f)) (q (w 0x17043168039058e 0x27e40f181e503ce 0x2c5c5428a6b1aba 0x1e242d687bd149e) (w 0x1b0c35485a309c6 0xe60658a6f04f2 0x26343a3838f0375 0x20444b585ab0f76))) (q (q (w 0x2c8c3b88ec50fc6 0x19cc68b844d153a 0x32e0b587890f8a 0x21a201cc7830071) (w 0x18943ce40f39972 0x19e434f41bb88d6 0x1bd458841e38c9e 0x234c3de8a4f03cb)) (q (w 0x79e01c80031ac6 0x3624527828518d5 0x3574065829314d6 0x1bac2d687bd1876) (w 0x3642065c7890006 0x18b43d783c10f6a 0xbdc36d8a290722 0x17346c481e30a32)))) (q (q (q (w 0x168c3c487870b72 0x28c40b581a70d52 0x293c06589f9162e 0xc01c8b110dea) (w 0x29bc0f38d870f7a 0x9e6327869e83cf 0x293c39a897f1cd1 0x26d437a86090956)) (q (w 0x1ef42d18a311622 0xb1e001803903ce 0x2140358d1513b1 0x1f14035ca31153a) (w 0x2c4437a8a4f05a7 0xe43c480030f7a 0x26d20f3c2c703ce 0x293c3c488d305a6))) (q (q (w 0xc01c8b110dea 0xcac33f8066858f 0x27e46c4838b0d3e 0x122c43189b50196) (w 0x16b42e085c30c5a 0x1bd452781e70b46 0x2a1400180391622 0x4d46c440cb858e)) (q (w 0xc37a8a4f19d2 0xc37a8a4f11a6 0xe4436483c285a7 0x26d4535816b1c6e) (w 0x2cc46c488d3026a 0x32c46f88d5111a 0x293c3c485ad05a6 0xc01c8b110dea))))))) (q (q (q (q (q (q (w 0x1a7a065c2c7150a 0x2fe403386590afa 0x16e46c4838b0656 0x1bd452781e70b46) (w 0x32c00180391622 0x32e29186588073 0x4d63a083831c79 0x1bb201cc7bd0071)) (q (w 0x79e01c80030f7a 0x1743d787fd0781 0x293a163c16b0722 0x15b2169cb090df6) (w 0x234c16942f797e2 0xe40018d630f7a 0x2142328f4a863f 0x1a1a0f1c30703c6))) (q (q (w 0x10cc34f8477074e 0x1dac2ab87430a4e 0x11dc208805c8657 0x27e428c83a714d6) (w 0xcac4ec812512fa 0x28c42d685cd0e86 0x1bac3b58b090df6 0x36241c58d570b46)) (q (w 0x1f140358a8503ce 0xc01c82d3063e 0x2df2195c7bd0f12 0xe4446a87ad0d56) (w 0x29ac2e08d911162 0x27e436d85190c5a 0x78c4ec812512fa 0x5ac19580670e8a)))) (q (q (q (w 0x2fe46ab8a850ea6 0xb4c1c5806b0ed6 0x36243e28a311612 0x1e1c2dc85cd0f7a) (w 0x1e2400186eb0b5a 0x1b0c01c85a309c6 0xe618f81a703ce 0x1ae6c385cd0e0d)) (q (w 0x78e3d787fd1eb5 0x3a5467482c71369 0x1ef458b8d890716 0x1e0c15982c10d52) (w 0xee453780030dd6 0x1ae3c4803900d6 0x5ac02e812b03c5 0x1e0c0358d0e80bb))) (q (q (w 0x2b5437f8a4e80d7 0xe403587bd03c7 0x1ef4550406b8006 0xe4001806b03cf) (w 0xe40f3800280d7 0xb242ce889483cf 0x26d464684790346 0x29ac6ae89f900ba)) (q (w 0x2a146c487830716 0x2b540f186ff1de2 0x1ef45188b171582 0x173403581e70d52) (w 0xe400186eb0b72 0x1ef466b405d8f12 0xc01c805d00d7 0x1ba42518c9a80bb))))) (q (q (q (q (w 0x79e3618b4f1196 0xb1e2ce85931b51 0x6e40db8167117d 0x1f7c45f89b0863f) (w 0xc7e18f807500de 0xcae1c883d90755 0x2a6c546805d151d 0xf4e69c82d8868f)) (q (w 0xf02207c42316bd 0x35da1fec3ff07fa 0xb7412c80250042 0xe4414d894b185a) (w 0x3082010c2710d4a 0x7b43228c870b5a 0x226c2e943ff9346 0x2cdc5988e371eb6))) (q (q (w 0xa6c5ee443d82d6 0x38dc2e986410c62 0x2cc42e08ccf0786 0x204c4088b89166e) (w 0x4ac1c8816b0b5a 0x2f541098d8288cb 0x1d6443f88a71596 0x159c5668c730992)) (q (w 0xa4c14d82c5096e 0x2cc41e18e370ba6 0xe442d68a9f166e 0x11940da80731ebe) (w 0x4ac0b58acf15aa 0xb143d78eea893b 0x23546398f3d1466 0x6d4039849d10ee)))) (q (q (q (w 0xe4409584651ebe 0x5ac2d68a9f159e 0x2f742e9449d95aa 0x6d2261c16b1c6e) (w 0x2eda264c0730252 0x2b4c51e83e1093a 0x8d41ff449d80ba 0xffe0d38ad502ca)) (q (w 0xc1633e83051a89 0x17cc572805d15e5 0x1d741d545198bfe 0xc42298c3910782) (w 0x19f44fc43118cf2 0x159e5cd8e7d15e6 0x2c8c2c7c77d15c9 0x222c3f1865b02d6))) (q (q (w 0x159c2338d891636 0x1a822b3c9b514d6 0x3b7a2a6c69d0a9a 0x71a30ac5ad16f2) (w 0x307c67446818a0e 0x1df4572878716c6 0x2bca34dca4f0e42 0x1dec16a8615032e)) (q (w 0x8743be8ae515aa 0x31f235fc69b149e 0x2c61281a104fe 0x1b262f886b484ff) (w 0x2cc465d89151c6d 0xf6446f88d5111a 0x16b45428e850722 0x2b543648af316f6)))))) (q (q (q (q (q (w 0x1dec5848bab043a 0x1b4e390877d15ca 0x1ad236dc5ad1d09 0x1b4c4da86df8c16) (w 0x293c34d86bf1622 0x1afe0cb8a4e8d37 0x2cc377821d15a9 0x1dec5848b17043b)) (q (w 0x2bcc527877d15ca 0x181c35a46d38d7e 0x222c58c88d48d6b 0x33a41ec8b050db6) (w 0x2c5c56a8c1f136a 0x2c243c38b631582 0x2b942d687210ef6 0x2bcc5d583910efa))) (q (q (w 0x2c445f98a850d6a 0x293c34d86bf0da6 0x2fcc10e8b108d37 0x28ac4da816b150a) (w 0x1a6c0ac8d1d15e6 0x1df45848ae50e42 0x8765278b170ef6 0x3c6a34dc07b1319)) (q (w 0x2eaa21fc43f00fe 0x27e43be8ae5078e 0x1bf463f43c78cb6 0xa4c25b87591612) (w 0x2ec461b85d1117a 0x1f458b8b371662 0x1bf47b946b586e6 0x1ad442b8f2d0d7f)))) (q (q (q (w 0x87401b807d06e6 0xdce5d585ad0cb6 0x3d544ec86570d4d 0x263410e803710ee) (w 0x12e41f98c7a8d6b 0x2cc44b08bb10ba2 0x2c441b986b5166e 0x14dc3058441162e)) (q (w 0xf1c33c867f00ce 0x196c6ad81710fb6 0x30ac5608f171262 0xdc2d68bab0722) (w 0x1fb458e4373843a 0x16b414d86f7097a 0xdcc7648b22878f 0x87401b8bab078e))) (q (q (w 0xdce2c784410cb6 0x195c106837f084d 0x26344ec859f0172 0x44c127824700ce) (w 0x31e40db86790cfe 0x3b1421f881113f2 0x26d42b3816b00fe 0x28c432d844106e6)) (q (w 0x185a1b9c21d006e 0x2c2416a8c570b1a 0x16b42718ac1162e 0xf1e1ce8baa86ff) (w 0x1a721f9c24713b1 0x4ac3d744278caa 0x5ac5d582e91eb6 0x87401b8ac1162e))))) (q (q (q (q (w 0x367c39e42e98882 0x2c9c47b8c1112a6 0x1bf41c888851782 0x71221fc49104e2) (w 0x24bc21f876d02b2 0x12445e481131d76 0xe445d08f2d04e2 0xba44da83c714d6)) (q (w 0x87401b8ac10b5a 0xadc23042e98b1e 0x37940308759019e 0x38dc12784b7131a) (w 0xee440c87e3036e 0x186382816b08ce 0x15e426d839f06a5 0xf1414987590dc6))) (q (q (w 0x173438280611116 0x5ac22084670772 0x3b82030cc8513f2 0xdbc1368859164e) (w 0xf143ba83971a22 0xdfa067c6fd0782 0x315c50f8b230a76 0x222c5c48c910fc6)) (q (w 0x12e406788851112 0x188c0a181290232 0x18458482d50dfa 0x183c03f85ad1622) (w 0x17f44da8ae502d6 0x2c5c22082e90c16 0xdc16086891582 0x1861b984e3043a)))) (q (q (q (w 0x33e7c887751791 0xc146a2856f00cd 0x466305840d0b9e 0x18b403e892b1e59) (w 0x19c2ca8e1d131a 0x1e3c572859d0dd6 0x8740418ad50efa 0x160c08c8af30c16)) (q (w 0x305c4958b088107 0x160c10e898d00fa 0x38fc1d5424f95aa 0x29ac20883910262) (w 0x1bac12787f10f2a 0x2b54030878f153a 0x2bcc10e80371462 0x2b946a689d90232))) (q (q (w 0x19e434e862d0622 0x1862d1860b0106 0x8b476e80f701b5 0x1dfc42a852f11ca) (w 0xc440308a85030e 0x14b433c8d4d0c52 0x1c72030c60b0106 0x26e45884083830e)) (q (w 0x87438d89791612 0x36440ac8e0e81ef 0xb04535813101ee 0x196c08c8af3043a) (w 0x27643298ae50c5a 0x19e433f80670cae 0x182c03086a3044a 0x1e1c5b18083150a)))))))) (q (q (q (q (q (q (w 0x3de3848b108107 0x2d5c46a8b31163a 0x2764316865b0262 0x2bcc57285ad0cae) (w 0x194c08c8ad50f1e 0x89433c867f00ce 0x2eac30580610d46 0x27470185c8849f)) (q (w 0x34bc127871b12f2 0x18411286a30106 0x1a1a030c60b0232 0x89435186250196) (w 0xb5406740838c16 0x16b43bd8c9f1612 0x2b9410e803715e6 0x32e67c8ad50efa))) (q (q (w 0x21fc067c7731c29 0x1a8c79e8d770c5a 0x2c2416a859f0722 0x1dec64f8067150a) (w 0x32c7358c1b1a4e 0x714089813d14d6 0xb040058011014e 0x1df4572821d006e)) (q (w 0x33e4305878f0dd6 0x13646a9890a8233 0x182c3c785070bca 0x1f4406541198232) (w 0x46630581191756 0x2c244a48d471621 0x874579877b193e 0x33e456a877d15ca)))) (q (q (q (w 0x3da127c11902b2 0x2a1458482d5145e 0x93c0c7877b193e 0x87401b80690232) (w 0x182c3c7877d15ca 0x44c44140f799f2 0xe440e381c902b2 0x327c6938a85089a)) (q (w 0x87401b82c11756 0x182c3c7806113f2 0x80c065406181ee 0x182c07b80611756) (w 0x14342a88dea80c3 0x1cc49085b68197 0x252c1e182dd1112 0x16da07bc6f104e2))) (q (q (w 0x22145e08f3d024e 0x46644489211946 0x16b476f8b4b0abd 0x16b464a8c228407) (w 0x19ac337864a849f 0x237c3ba87e8856f 0x4ac13880d71f22 0x2e245938d1e81af)) (q (w 0xdc06b8baa85d3 0x1844da821d15aa 0x16a475940619612 0x1dec030858e86a7) (w 0xd2e1a58e5880c3 0x2f22030ccf900c1 0x5947b4436f99de 0x195472b437382b2))))) (q (q (q (q (w 0x77c327862a86ff 0x10fe3c08ae4878f 0x2aba230c44d13f1 0x26477c44d98cc6) (w 0xac468285da8a0f 0x18402e8b1a8a5f 0x159e58d80b50a77 0x163657f87c31635)) (q (w 0x16560a5813d1215 0x336a2e7c28705e9 0x1bf479645d18a76 0x1acc208872c8c2f) (w 0x1dec58483731646 0x1dfc5358ce907d6 0x185c56a8cd5136a 0x28c454285d1153a))) (q (q (w 0x2bfc3318a4f0ace 0x328479e46178a76 0x3e3c0b583911646 0x1dfc4da8a6b19d2) (w 0x14ec57f866319aa 0x293c37e8ad50c2e 0x185e2b38f2d0ace 0x1f9c0da82c518e5)) (q (w 0x2c8c55788eb1036 0xe442d6816b0256 0x18a624c8258858b 0x3bac16e80251465) (w 0x21fc59b8ca317aa 0x2f241d6887710fa 0x16b41c886490536 0x2bfc2d684d88d67)))) (q (q (q (w 0x159a35ac29b0a76 0x2a72369ca4f193e 0x2d2435a436b86d6 0xb744da811300d2) (w 0x2f046518c73075a 0xa6c30b88851112 0x29ac1c88f63149e 0x106421d46b58da6)) (q (w 0x2c5c2088671153a 0x5e416e44199462 0x1064616887d1946 0x2b0408981330fb6) (w 0x123432e8b7e82f3 0x942db44198926 0x328c20c82dd0d66 0xeb443b887d17be))) (q (q (w 0x7f44da81791792 0xa3c1e1815902d6 0x185c5608b170d6a 0x1924527829b0772) (w 0x2bfc53583911ec6 0x106636985ad0a76 0x47c2418d750d65 0x1b4c20c81711dd6)) (q (w 0x3d8c30b8a4f0536 0xb8a20cca6b0722 0xeb443b8b310cc6 0xe4429d8aff023e) (w 0x14ec3318afe8cbb 0x2cc46af8c488d67 0xe441d688770d6b 0x2c4435985670e12)))))) (q (q (q (q (q (w 0x159c38486b48da7 0x19c454e46b58d66 0x21dc1d48411117a 0x28c458b81fd0d6a) (w 0x1ad614983910772 0x104445e84751539 0x1f9c1e083a90872 0x1ad459188eb111a)) (q (w 0xa5436981330fb6 0x2b0458b82930532 0x2c4432e86b30722 0x19c41b546b594d6) (w 0x328c1d482d90822 0xefc44288891782 0x2c5c09981790fb6 0x5e61c88a311582))) (q (q (w 0x13a456a860d0a25 0x328c62482dd00d2 0x21dc43e86851662 0x2f241d686d30916) (w 0x2abc0ac81fd02f2 0xee430b865d0d6a 0x16b46ad85670e12 0x1acc16289b50722)) (q (w 0x29ac7b184191622 0x327c29d8aff149e 0x159c3bf8a4f0ace 0x45604b811482f3) (w 0x26343ba87a10f6d 0x327c5ed8c410262 0x1f9c6488d511756 0x18ec62b88df11b6)))) (q (q (q (w 0x1fe456a82d513b2 0x2bfc2d68a3119aa 0x2c2430b8a4f0a76 0x159c0bc8a850ef6) (w 0x9c455a42d9953a 0x104431d85c107d6 0x1cb44ec8a2914d6 0x2c2451887f90d16)) (q (w 0x2a7416c89b50ef6 0x159c5278179150a 0x17442d6853b15fe 0xb660958f5082f3) (w 0x22dc4718f371121 0x34a458e86ef0c5e 0xb5458886a5179e 0x2b043bd8df31612))) (q (q (w 0x14ec57f85ad0b9a 0xdae56a856702f2 0x2ce0bc8b170165 0x23fc65584eb0d1d) (w 0x198c46a8b891662 0x13bc5bb8caa8833 0x16b420c85bd09ce 0x16ec27c44198cc6)) (q (w 0x99c40783af00d2 0x104420487dd10de 0xe2c5fb847b1076 0x276451887c7153a) (w 0x324447587e70c76 0x5dc02844e991ce 0x277c0618ebb0526 0x3c9c66c85210b86))))) (q (q (q (q (w 0x160c2c284f509de 0x16b45608b1709d2 0x106431b862f0e42 0xdac54283910166) (w 0x5e466a8ad50cc6 0x14ec57f89b50ace 0x1464718b8911ce 0x12fc25c84e71e51)) (q (w 0x2c5c4718b8900a2 0x18dc31785ad1582 0x335456a80b30832 0x14ec57f89b50ace) (w 0x242c0ed813a80a3 0xa2c3bd81f10566 0x2c740ac81fd1622 0x18ec4ec80511646))) (q (q (w 0x198c1b580b30832 0x1e3c29d8aff0b5a 0x5e466a8ad50e42 0x159a028c9b50ace) (w 0xbd2059c1790e42 0x26c1c480b3162a 0x92c54e89f9131a 0x26d4028824d0472)) (q (w 0x26e29d8aff02f2 0x21bc12189df1319 0xe2c44e883b13f2 0x2bfc51885d1153a) (w 0x159c0bc89b50a76 0x14604d89d900a2 0x28c46c8863b0e01 0x2a74095837315fe)))) (q (q (w 0x198c028853b0ba2 0x263204dc53b15fe 0x2abc12882930636 0x5ac1ec86b31e62) (w 0x184404d8a850722 0x69c09580b30f1e 0x16b42dc85cd00a2 0x5e42b3853b15fe)) (w 0xa3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,981897982156128310),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,10939588632),(16,257522661737726723537255178281),(20,3984960646211910934569),(23,62871669684270893469147278),(27,15099961385),(28,1013420425197838421),(29,116561655931021),(30,70126220897294129323958441),(31,108312969494662),(33,761165517469425716),(40,68175560089653),(45,7600914342913118437519),(46,123703179010133),(47,1035941177416278159),(48,16711950460),(50,896320791733518471),(51,119860593524860),(53,126457259958377),(56,732891938021731965830582026247),(64,6247705145133938837241673724141572),(65,616562149537634040819345490073),(66,869295344739172509),(68,7674750854955969683591),(73,65289853509024612403519621),(84,12953510063),(90,15033401465),(91,7674638263315883761806),(94,1474612),(95,37783433354946641343717405),(96,104465886920727),(98,1040455222470844551),(99,38365811920806453636391324482660539411576364630033),(101,574473095154568256077478568134),(102,1035947774888738918),(103,15827752322189144653844),(105,8301967182756440096913),(106,8523359642336978264207),(107,30528513220555479965835289),(108,419245489656327940694835022079388746301444),(112,684615318785925141),(115,10939727924),(118,8523409190730717511876),(119,9150409306713055330424),(121,37782916742528135034478621),(122,11437526295343385714710),(123,17115859107766669767911700850463154198),(124,36875853451928594498764819),(130,824253300681728150),(132,2654550175237601619135848983813537964417168734711540162564),(133,108206203155103788065808425),(134,118757524660360),(135,7010478902823754031246),(138,905307647540011132),(139,415978381786805223900615745555),(140,6308084432911205518516986419945497),(141,1121512867729973332),(142,7121294488449844215836),(151,75264044941172009836642377),(154,8560320698224448217257),(155,20771337599837721755763337266649415684),(156,62642323688353158928229777336067915801),(161,2109586025132282222282367259844616),(162,860291444891828382),(170,136902620119112),(173,14647012049144898576388),(183,119998505593084561550729220),(188,92367298945109),(189,11437445226701668032543),(190,212945636025492529259076435972),(191,403595656811166602008797437958),(194,127555160875089),(203,136904298913961),(207,963870386419859607),(209,869291496649801887),(210,963870386419851397),(214,2109586026038976586993339275091988),(221,123709756612761),(222,99135754491495030840434705),(223,1035942826683719814),(225,8301994186211859808392),(233,1044962121505898659),(235,389329884951174371177438964367626783047694),(241,900812292773322857),(242,1035896092137168937),(243,1040457423105220809),(245,267426484283635815526437519368),(248,75264155693712743333150873),(251,15348159483824466067464),(257,255041945365640239257001074710),(258,1693419987257458729),(259,1013420429359128711),(260,9150287705672744869909),(261,1866197110795156478848429577150484),(264,9150620954450769551431),(265,119688268305299409180672066),(270,136904298168360),(271,1906700024235119248655621244010518),(273,16643981377),(274,1121520017173250201),(276,15369265272),(286,864777999537676313),(295,255041945365640247503338283028),(298,106115154305177),(300,93393320049403090404974596),(301,421967749017621098016838501415330152333316),(302,972870438513442949),(303,1040449724912705683),(304,1062977070844739758),(316,1013431976647590045),(317,14610298719827592028177),(319,38552297644270423757529522350144405637),(324,1540278907021221919),(326,810742502202318980),(327,11437445230550093045801),(328,1026919682631049348),(336,11400479695804758941721),(337,10846928735012546469894),(338,10847144907794660253702),(339,10847144912193109417990),(347,262472003526832780652107153414),(349,819750800968704134),(350,1035923583082487942),(351,1035927981531652230),(353,68010047270111171421732997),(354,232759024658426834215468605465),(355,1026944424730042468),(356,1044949475578585250),(357,11274756136),(359,106115020112031),(360,1116976274297233449),(361,1026913082339696745),(362,1026930674525446213),(363,7121258456353955020901),(364,232759024658426833114547609625),(365,106115154436246),(368,8560325190828690899118),(369,1540282755446136851),(370,262474421489161483201370275844),(371,15100870713),(372,126034354072502719557697556),(373,71947771614140412462423805525211029529),(376,26296424243129542303227924),(379,1071984269965525189),(382,5645383810372063952950),(383,1013427027301343385),(384,1806001728584532012),(386,1013428677844246687),(388,68010268689595098369458332),(391,9187514500328992219286),(392,1013430327178862751),(393,93695551328666361425813529),(394,102266259734690),(399,8296198800007900205062366265868313),(400,123709823844433),(401,901327947572963502295234478148),(402,26297272838395678129823769),(403,12544168821173281521669),(405,11363464595622852763668),(407,12544240884268099248148),(410,3991983132392807325053001755931206494487461892),(417,1013430327178879189),(418,14942295089804420415504),(419,9150598488138068787264),(421,70125999545373543643013256),(423,11437233557518980210713),(425,1013428677709635729),(427,105016045478050),(430,1013431426489106595),(434,131402243891334),(438,9150301217023463555192),(439,2109620688360408610020566629646356),(442,32038895664264827462058000),(447,8302007727800288780421),(450,62871263900931769836355724),(461,1835129),(463,127558852403366),(466,9150598491985956544632),(467,869299742987010207),(474,136352327770232),(477,869291495978688669),(478,1022571721747150195295640870967),(483,1013431976647188637),(489,51513588687416626131668767890401968164),(490,1013429776953188485),(494,113260906021007),(499,131407076245678),(505,702629715953066009),(508,1013429776952918153),(510,11437256077716543168534),(511,495202312986999510636400189465),(512,1071984269965263020),(514,1270082716897075218),(515,124826092160020613624643610),(518,1013428126947205273),(519,93091900048575593386844185),(521,12282257558),(530,127008962560166),(531,1013431976446304413),(533,869298643609600157),(537,574474002107083788643332276381),(538,869298644079460514),(541,14905446628856175190060),(542,562164084249966782458080325710832329916441),(543,15368945748),(546,80273342496889),(552,1044962121572868231),(559,1040432130981879958),(560,86869740609591),(562,382498151756719817489590152034168831549465),(564,106115154411670),(565,123709957939353),(566,17281444722055918590855415388765945873),(574,80273342496835),(577,255041944922841821394422276118),(578,8302007724501015715990),(579,887298196832829572),(580,896305396087570564),(589,11953868503918762827780),(590,557133470167899723831408255001),(591,11953940565911451246596),(597,1031448023216103557),(599,954875284611965060),(600,959378884239335556),(601,1026937276696404100),(602,1026937276964839556),(605,14942245541958624911366),(608,5030587289350263811487800436637816),(609,465523892287816603229916375061739807645702),(611,30528513220553829893062681),(612,84627943571740693652226053),(613,12027736550504854511622),(620,240186664783458651422404689942),(621,963883583378350214),(622,1035941177416278150),(623,33551491928950896100589612),(624,1035945575865442438),(626,3300651863796167059305211869282711465090924548),(630,999917328065290399),(641,1013431976244936861),(643,8560194570494967881861),(644,66498890031626076663390340),(651,591805464962424588981524570308),(652,1013429223438647417),(655,1121506266700226629),(656,15053020595190753755202),(658,923326993851793540),(660,6288274916704792318260057989103622),(661,932334193106534532),(663,8560329701024448512169),(664,767615918765741541155055779860),(665,9187491977934352736390),(666,119860593524899),(675,126034354081518715711144013),(678,123709958062285),(679,130857454641328),(682,14499438108649850052614),(686,7859245309593845407878),(687,84627943648308485461057558),(689,108211478896886720404004943),(690,886464203882927368394676707396),(691,136347764056149),(694,1071984269965525196),(696,7121298993149788831901),(697,8707908164362255843521),(698,127007486189734),(710,16644833404),(711,16711123028),(712,1044948926493753519),(714,815235655193903228),(715,932341890560434316),(716,844306542664283893086447656998),(717,14647043593583743614985),(725,84626873593024926529536017),(731,886454532439467932373360123908),(735,28413151353713249686683668),(740,564567459035597412695129923720),(743,8560320671284265549957),(749,8560329701025589420198),(758,11437260579116945711126),(770,37387072915410240042725961285612281878),(775,3800421132487614603289),(778,31133049971391631775154196),(780,51509734935509093791522631834990166022),(782,1531276106215890964),(784,1040450275608436886),(785,250090185208498719256916205588),(788,765078077844845233383405953065),(803,8486358058452787724441),(804,31133049957871486172020743),(805,262470492295739760873408970758),(808,999919528094982301),(815,14610298741271156064322),(816,869295345208934557),(818,255044967753976253774043537433),(822,93089354384378223936118804),(824,106115489874079),(826,1013430327178879111),(832,8597218685024631726230),(833,16644571256),(837,106115154485410),(840,1013428127551529110),(845,648586520961425417),(851,123709823844497),(856,105563317837848),(862,9150598493085333971064),(863,732891031327367257607949852680),(866,74960116142584556769943625),(868,1121523315909517481),(871,7896021699202881994838),(876,824242854582845526),(877,12544240881519320178708),(879,1121523315909140633),(884,1040455223679312073),(886,1035953266943271017),(896,869295344269099036),(899,8523427204029648134313),(910,1121520014555553942),(915,9150634525732254580777),(916,1013427024415490181),(918,106115490046114),(920,1878101112252096594),(921,7895895594564756512854),(926,1639378441399271468),(930,130307430383788),(935,1648378493358686254),(939,131407076188334),(943,510088727061914897865130557584),(946,8560325190828959309989),(956,1927607717301207090),(966,93091014622876103306788905),(969,693306874489548243302999048212),(970,869298093048455313),(971,31133566511758590756855830),(972,869299193835176081),(973,7221300421399992346251369870688261),(974,123709823721625),(977,7261870192367526728186649626689543),(983,51675888519170896766096871935443124244),(987,869298094457766033),(988,6936836650514047669483581284073476),(997,105564056035449),(999,1751936540138848260),(1000,118757524684821),(1001,1769950938648330244),(1002,548888),(1003,1787965337157812228),(1004,124824616366432827151122451),(1005,1823994134176776196),(1007,1842008532686258180),(1008,126034501659974905484714052),(1009,3514711),(1010,3514653),(1011,3547445),(1013,126033542186047456325828627),(1015,761192459464155260),(1019,106115355779234),(1020,106115154329757),(1021,127558852092039),(1022,106114683756605),(1023,3481873),(1024,3547409),(1026,8043748802220925706402),(1028,123615875086324775648419849),(1029,515044718680813029445344657553),(1034,3088695),(1036,3514649),(1037,3547417),(1041,3318043),(1042,10604191774),(1044,84930433299070833855250452),(1046,106115154305174),(1047,3547421),(1048,99136381775375726545518600),(1049,2089338279360887753965761592606728),(1050,7121289982101438062749),(1051,3514655),(1052,3547423),(1053,869291496784019613),(1056,3350817),(1059,3252517),(1061,574473093641755076055350427813),(1064,3252519),(1066,972878135497531540),(1069,2150098842696874520912291057254404),(1070,118209782243481),(1071,11363577188362450542617),(1072,3547433),(1073,1013420430231675033),(1074,49187358565167906968323662714765377540),(1075,16711999704),(1076,37782068178775651660480541),(1077,1121496371095347241),(1078,1842030525603495980),(1080,262472305868950137102397882384),(1081,218259904036963),(1082,224307217989731),(1084,106114684592287),(1085,3449141),(1088,1026930671908069381),(1091,3449143),(1094,3547447),(1095,84626873593021627793309703),(1097,69519950026403262925840521),(1099,125907840344228),(1100,136354475253880),(1102,869287647687991453),(1103,3800484172986658979881),(1104,123709823836361),(1105,3252549),(1107,3252551),(1108,981897982156013608),(1109,869298094457823394),(1110,13134568225872583925796),(1111,7181353014),(1113,6715425574331791884309),(1114,84627500849874128328622087),(1119,15089819494548301324294),(1121,1878068121400131634),(1122,123709487833241),(1123,7221379655909367276171702131302441),(1124,1945622115810689074),(1125,127008962699471),(1126,8264952076524132671509),(1127,1040453574210543817),(1128,80273342496875),(1129,123708548391065),(1131,13208332683068834390054),(1132,309515538334606165947242061853),(1134,12618036865012607475737),(1136,13208364209916567396390),(1140,8412535051706494820393),(1142,1076486769879949486),(1143,1866192158127677661704168086339601),(1144,389300641935207681905832873525591345864708),(1145,11953868503918762827785),(1146,12617964804669790674951),(1148,2109568691251538389290972765913096),(1149,1026900988382969956),(1152,3514721),(1153,900800198816596040),(1155,954843394345042004),(1156,864771401797632064),(1157,80273342496892),(1158,963850593599782998),(1160,3136194219649335025689),(1161,309521885785468468857410125844),(1165,106115154305169),(1167,3449191),(1168,3481959),(1169,9187518980837935972488),(1173,257522056942897136030431387656),(1177,819735405523927094),(1178,2109568691251464602314677927723016),(1179,1035908187637710950),(1180,12655029431252921384989),(1181,684627416702812184),(1182,1008886589873487968),(1183,6896281736338326593711902633959430),(1184,657604719426961424),(1185,118209782268051),(1188,31133566489239492302766102),(1189,10957829906074121445417),(1192,13134550211474074664996),(1194,1032473428561865710277509947433),(1195,1067447680156934276),(1196,68623504908040331697814292930874253321),(1197,1071986468787331217),(1200,3383679),(1201,419245489656327940694835022079390155702278),(1202,8486475169635688054937),(1204,8117540287059971874949),(1207,900803498021822473),(1209,7822320286348798533641),(1210,1117012568181407864),(1211,999917878961954969),(1214,26297162094864896425664532),(1220,2150098843603716468584700197396484),(1225,123709958062225),(1228,936854835097075848),(1231,12102005439999112716358),(1232,9150409303414520447096),(1244,31133566480215799031472148),(1246,6896781865625355080785458932981780),(1249,106691282632180281754689565),(1250,148569731631237256790002532360),(1258,84629271867924987003453448),(1266,711649014467035166),(1274,3837386685927465279550),(1277,123709823844557),(1279,12953452605),(1280,8302039249149591019644),(1281,186922681524277),(1283,13208413748962578186278),(1284,36573843236354982177611796),(1285,93695551301644764466978838),(1286,1013430876867518665),(1287,84628017358711491200753672),(1289,8523427204579471057065),(1291,4464598511229094789156),(1293,84628017489329076144701465),(1295,99135643833552435346219033),(1296,1764750391690421847569785285713940),(1297,1693419987324559413),(1299,869295344269369489),(1300,810733705034899477),(1301,136904298537113),(1303,255046175978743031858834210824),(1309,30225949719762040749342724),(1317,986407080079646870),(1321,3579082729299831341076),(1322,123155503882264),(1323,999917878961954975),(1324,1116972980930379901),(1325,136349240836228),(1327,1008886589873487997),(1328,127005875183751),(1329,106113745019037),(1330,37782141979262745380798493),(1331,8707908164363396505776),(1332,84626873647067022546313224),(1335,1491011),(1336,119998505593084561550655492),(1344,1032472521277227706945060118553),(1348,1013431976714764495),(1356,13134550210374361653293),(1360,1026930674525741161),(1362,215420307399721715249061290004),(1363,65289927286993157224734870),(1364,15033761832),(1365,7969961814377993674887),(1366,9150598491986426708088),(1367,232759024547746369773009944598),(1368,8412399899736201928725),(1369,1062977070777794597),(1371,2150190453584401461496005454520324),(1372,1062973220607885481),(1373,32039670540121858879045636),(1375,28317776298905680239081928889019472716925268705284),(1377,102762421323924269040902169),(1384,8486502191785355886792),(1392,1531292598890307652),(1398,841892317396752661897848201236),(1399,8783169755489636329807197258555433),(1405,3991977687542609296293890848427492571015880708),(1410,71282001424811359964376473843584385044),(1414,107598235323386772274356229),(1422,12618036868861838114889),(1423,136904768675993),(1424,99517413433477),(1425,1540282755446382614),(1426,1207024624592855044),(1427,3416421),(1428,1860038328989564950),(1429,232759024105024499357919133704),(1430,84628017358723585962909721),(1431,127008962633926),(1432,3383639),(1433,3837386691975114776598),(1434,29319587378422851043532808),(1435,3383607),(1436,2547993),(1437,10367349423391681953814),(1438,153521491862242315378102550548),(1439,126033652947595385855451156),(1440,3416445),(1441,1121502421430075528),(1442,14647012062339038109700),(1443,74961702832839809687953528),(1446,123709488226505),(1447,1040455223410761924),(1448,1540282755446104086),(1449,732891635790277066021579030553),(1450,93694961032856553415680031),(1451,1531274456680013844),(1452,127005875159175),(1453,1013406682913538184),(1454,13208364209366676987945),(1456,945894392933638166542572634174),(1457,12147720312),(1458,36573843357952170841579545),(1459,13208364209916567396422),(1460,8006751685094735937600),(1461,1121515614495211592),(1462,1121515614495309896),(1463,977365239832772680),(1464,977347096280104984),(1465,299612924271848865766993764372),(1466,2531613),(1469,75264155630653003640676503),(1470,1860053722890649650),(1472,255046175978743030759926603796),(1473,860288145685758111),(1474,136903694819497),(1475,123709555384525),(1476,3416405),(1477,11363739315200122454036),(1478,1866130252360779871084523250941964),(1480,851282595832701090),(1481,15385147564608570695757),(1482,3449173),(1483,1866192158128120523177374324523020),(1484,1121520016703086742),(1485,11437373174605322559513),(1486,16711876809),(1487,12986944727088527310875),(1488,215426352508435134311181918215),(1489,12953551017),(1490,31133566511758590756855849),(1491,15385052987366054699085),(1492,99135754491495030840434713),(1493,16711122996),(1494,9150274193224595308596),(1495,2535563671855448907461402672087084),(1496,1396146124611772457),(1497,16643981409),(1498,136902620020788),(1499,109959216431156),(1500,3088693),(1501,11363464597822077575188),(1502,574473094970082794893888102536),(1503,972895730300788883),(1504,3416373),(1505,1116972980930379896),(1506,148569731631300307184785735700),(1507,93091900048575592447320089),(1508,210474592166826171374978236436),(1509,977365239832690760),(1510,972894627769155717),(1512,257522057164249056065618214932),(1513,69521167687169556727668870),(1514,3514709),(1515,1044941227764777096),(1516,170158797070203461017491916287379673071620),(1519,3383655),(1520,2941285),(1521,255046176163273525740431646761),(1522,110512261324936),(1523,968373436358566035),(1524,1819512527466643500),(1525,12102005421855090442248),(1526,8486475169636828758150),(1527,11437260579666835742739),(1529,127005875314838),(1530,118210453495967),(1531,12953567401),(1532,1071980419862626473),(1534,129756332302511),(1535,89464975092337560468619289),(1536,703187724824897537175839735820),(1537,1335417),(1538,1035932380182200488),(1539,107598198429891477224464425),(1540,905329639316308104),(1541,309521886043722871594081992733),(1542,3121509),(1543,136903559659604),(1545,972888030699503761),(1546,1866192152083048680727911529127956),(1547,16711983320),(1548,10957636226550998532116),(1549,1013430327178879126),(1550,128150748948012475185659933),(1551,136904768757913),(1552,227806659927695028712764522516),(1553,99135717629532080812924953),(1555,123709555400911),(1556,762608847153466280123480440852),(1557,210474592351293612112073793541),(1559,1026918033095172228),(1560,136904701575369),(1561,12581147876616525348872),(1562,11437260579666835972134),(1564,13134545706772720951337),(1565,3210102794784923238431),(1566,12544222866021097578525),(1567,10201341976),(1568,107598124629397786098835497),(1570,8412616123095850721344),(1571,136904834859108),(1573,109964048703560),(1574,3210048751589394915359),(1575,1121524412534521910),(1576,3514697),(1577,12953452607),(1578,869299743725289634),(1579,12544240884268099321929),(1580,810733700538114069),(1581,11400650834240671752221),(1582,108202698242201285109932073),(1583,15347943288499343622152),(1584,3579082729299831734292),(1585,8486371573100698853544),(1586,113944653082425120482689044),(1587,1044947826982125741),(1588,10847144917140509089798),(1589,1044941227764793508),(1590,972895729294188679),(1591,8412616117598292582454),(1592,15033958525),(1593,11363577185613537116185),(1594,1783483730447679532),(1595,7261870194180952373618037546737702),(1596,84628017435285879810891796),(1597,14610298737421724516418),(1600,227806659927586938473215590408),(1601,2531609),(1604,127241508693904909555367944),(1605,864791196093325337),(1606,869298093518241951),(1607,981897982156210240),(1608,3481929),(1609,2109568691251538389290972765929480),(1611,84628017354219986402648089),(1612,89464975227449398050234376),(1614,11437233557518174904345),(1617,3481897),(1618,257511175282147838536185970705),(1619,1265559329550417942),(1620,215427259092119380839597547540),(1622,215426352397754669868924583958),(1623,1035937876733272169),(1624,5756068766866458976280),(1625,3449113),(1626,12885917793),(1627,819741999438700567),(1630,1013430327178879174),(1631,123709958062281),(1632,1540278906014556182),(1633,116561118470228),(1635,113945058982852335593922598),(1636,4464575992129231691817),(1637,732891031327367257607480066073),(1638,92362802372633),(1639,93694961005834405560000519),(1640,7674750854955835465861),(1641,93694038668630720082337817),(1642,16711753881),(1643,1035937873780482153),(1646,7084252354570109820981),(1647,102761830983071316857487369),(1648,15200585535083281694788),(1649,15385147561308760498229),(1650,118761685573767),(1651,267426484357436314166170918985),(1653,3137817),(1654,26297162157928486757777439),(1656,1540353673946374166),(1657,9187523509171943899160),(1658,8302003217603390636168),(1659,13356163207),(1660,16711950537),(1662,9187523507528179040280),(1663,12544348967910376710164),(1664,12544348967910376710169),(1665,31133234447846165530722324),(1667,9150553435095270719608),(1668,841868142865338988141386137620),(1670,869299193365414045),(1672,2150098843603716459575852614696964),(1673,37480722203628425615786028),(1674,3210116305582194663449),(1675,3210116305583805448223),(1676,972895730301067411),(1677,15237474523479968129046),(1678,136904768757975),(1680,1022570210552941656464167460886),(1682,419245489656327940694835022077740082954246),(1684,124828342847467733249613897),(1688,2535603289261842429467073706270749),(1690,968374535333118076),(1691,703177750965524787600768081940),(1693,9187455929888497270838),(1694,11400340052877007552520),(1695,114852565098902885036040252),(1697,123709958062287),(1698,1013428677844271263),(1699,136904701649049),(1700,1013428677374484637),(1701,123709555318941),(1702,1013431976647655581),(1703,1013430327178879133),(1704,3481957),(1705,118757524684933),(1706,1044962120633180246),(1707,127007486189744),(1708,7121298999746053267613),(1710,3210116305583805472799),(1711,127558852329543),(1713,10201538584),(1714,9150490368207477612664),(1716,869295344940531874),(1717,136349643415576),(1718,16644243480),(1719,103366240837765),(1720,8117414171977157157012),(1722,93997782959226897801060393),(1723,2109620692288900960889202582781972),(1724,12544348966810663952413),(1725,14228070484),(1726,74961702850860256048349336),(1727,13422764104),(1728,15436030054),(1729,6896281739058667973788143892611076),(1730,103915929854108),(1731,12214804534),(1732,1572985),(1733,1121476580557750356),(1734,869298644079050780),(1735,544992185599828041),(1736,3468402264857574031380),(1737,74961702814827056821166173),(1738,9150454360303662465054),(1739,3088665),(1740,36573843218329037118291976),(1741,981897982156275784),(1742,13134568226422474448964),(1744,99135754491495030974652441),(1745,84627500849882925092773908),(1746,99135754568056224505602065),(1747,8412417914134711181333),(1748,1026940575633997924),(1749,84627205701971148200394772),(1750,127556302217379),(1751,968378385771577503),(1753,12885917817),(1756,127558852468911),(1757,262474118076930293647676858374),(1758,869298094457880751),(1759,972895730502393991),(1760,1531274456948449348),(1761,13171245515396144726036),(1762,99135754586070623149301765),(1763,255043456596755788029891911700),(1765,128108607766600),(1766,1482849),(1767,106115624304785),(1769,13208332683068297371689),(1770,16926990787607296603267080),(1771,70126220906306276918108296),(1772,86869740888159),(1773,1531274456545263635),(1774,8032705744873831698109764559454240),(1775,15301640289),(1776,122060219670551),(1777,70125667467949770584162437),(1778,8560329690579020873862),(1779,8560262142083443769477),(1780,12885696576),(1781,574473094970082798742581878982),(1782,6288096687799387791154188489515046),(1783,7895918079571503816727),(1784,15053002578593220976646),(1785,9187518997882446733481),(1787,28317776302989068642133190450579977017154502541316),(1788,9150566960191495512184),(1789,12544240884268098854917),(1790,16711852233),(1791,1013428677307343007),(1792,67102983763327300746215558),(1793,1035950524204638342),(1794,972888032578576517),(1795,129757942767783),(1796,16644374568),(1797,11437256077716543168550),(1798,105564391579688),(1800,11274821672),(1801,118757524668551),(1803,63140865368410444705342629295335899156),(1804,972895729294188692),(1805,7261914757906635710466344683380773),(1806,123709823844559),(1809,6752265023136403062824),(1810,108202919607636519910301769),(1811,12618036868861838041110),(1812,732917933985353553754569646088),(1813,37480722203628425615786021),(1814,465523892125557326400555437718122614956036),(1815,9187523506980571906200),(1816,272378244514564324466885181462),(1818,84628017358716988960219143),(1820,1121520017039032473),(1821,3394592769461463490580),(1822,1062977070509400240),(1824,10404391531424638009371),(1826,29319587378422851043532822),(1827,123159530414164),(1829,12544222866020157857817),(1830,13208364209366677250121),(1833,93091900048575593386975273),(1834,1013431976714756297),(1836,8560302678878136598664),(1837,123709958094993),(1839,1540281106178498585),(1841,93090424327065744601137181),(1842,16711876777),(1843,123709823819977),(1845,1013428677844263057),(1846,1062972121566273712),(1847,118761685901462),(1848,1121520012542263444),(1849,302086991293749620346058063892),(1851,11437260579116945760281),(1852,15680200877151237996552),(1853,15385134050509878386741),(1854,1396146124611641369),(1858,12544240880419607224340),(1859,972895727280898183),(1860,9187518998432269648040),(1861,1121523315305422983),(1862,12544168821175362166809),(1864,7674768869354344947848),(1865,84627500849876327553220625),(1868,1693419985244168233),(1870,487301963811353673864738312059618219671556),(1872,972888030699503751),(1873,93089354384380972715114501),(1874,586853704731496090487578239174),(1875,1540282755445891091),(1876,126035018141776923609833493),(1877,7379508363184359145493),(1878,846844682090599971607034511382),(1879,981901280825409620),(1880,9150598493085669515384),(1882,9150598491436871835768),(1883,262470492037476332793527459884),(1885,15089819494550180372486),(1886,419245489656327940694835022077740619825158),(1887,74961702841846459052318840),(1888,1693419987324543001),(1889,299612925046751739997726367766),(1890,124825059254943575884357657),(1893,1035953272043544681),(1895,1044962121103048879),(1896,402943173672859391873706653453362273501189),(1897,8228180198764080906376),(1898,154489504727096),(1900,31133566520765789206003734),(1901,123709353959581),(1902,954862087519248519),(1903,12618036865013211799574),(1904,107598235323386772274618404),(1905,2089338279360887753966861708214294),(1906,36573843218329037118275592),(1908,36573806320348836017676310),(1914,824251650810216583),(1915,14905446626656480772125),(1917,972895729159970963),(1919,1013427024415588488),(1920,13422567496),(1921,15435874401),(1922,136354475253856),(1923,8376887734489120849310723657113604),(1925,123709957972125),(1926,1071984268623224977),(1927,999917878961578119),(1930,188022595969046),(1931,14647106643980540108804),(1934,252559716987521837668862312452),(1936,12617996332616565121031),(1937,8412679160296561352741),(1938,15089733919008555704326),(1941,71335183682455599869984942),(1943,262460819745340580137078677510),(1946,869295344940499094),(1948,35892259466275533344763236949854330916),(1949,93091014622876103441031209),(1950,93091014604860055328464916),(1951,8560302656885554716729),(1952,711654505246302225),(1953,7822122094977765023765),(1954,954848886466486293),(1955,524933729228546680282906247193),(1956,1013430876867526809),(1958,93997782959210404992327709),(1959,11363865452274042462261),(1961,1906761922446046244282941273456660),(1962,93090424349583742737989661),(1963,9150485859658302169097),(1964,66498890031625530464845957),(1965,11437373172956055117849),(1966,1540278906819698713),(1967,84628017358716988490416135),(1968,105015575683230),(1969,92362802389045),(1970,711652309847171095),(1971,108202661339699891323461673),(1973,4464580488031472377887),(1975,49187399129987718734583325122975825926),(1976,13134536697924534214661),(1978,8302030241949530955840),(1979,11437481273091007356953),(1980,15237474523479363805209),(1981,886468435344661454830715985993),(1982,31435871731111196889522201),(1984,8707899145068238733486),(1987,14905446627756126617644),(1989,1040435979809448071),(1992,250093509754502660037707898900),(1994,1013431976379195590),(1995,15034122324),(1998,8191345273908451557523),(2000,540419908405385789073630399235132445892629),(2001,819738703185780789),(2002,968380035039068307),(2003,107598382910852910686052425),(2004,1013430876867526815),(2006,13909124285543915888678),(2008,1040455223477985487),(2009,1013430876867502233),(2010,7932987261437885997188),(2012,462830544142514292049183960048813889232916),(2013,462830544142492007012598375454033460797460),(2014,864771401797632125),(2015,1540287703517159497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677558 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1460288bab0acd 0x71204dc18105f9 0x156407e40b38a32 0x4ee38584e08187) (w 0x242a04dc09b1509 0x2d2048c091010e 0x10fa0edcaf303ce 0x2c440ed82d300a2)) (q (w 0x293c16981e30dea 0x6340c1890a83b7 0x72477d87ee8307 0x1e14572805115e6) (w 0x2d62f980b483c7 0x2b940288af303c6 0x192a0f1cb630f0a 0x16320fec5af0b62))) (q (q (w 0x1fbc0e385f30bf2 0x78c0a5813d0306 0x1e14572805115e6 0x171c0fe85c083c7) (w 0x1eec2b484fe83fb 0x7f4226876f0b0e 0x258462889f90b82 0x196c33e898d1712)) (q (w 0x251c4a2894d150a 0x2aac78780910226 0x71c0e2878b00d2 0x1f0c57f85f305ce) (w 0x78c0ed8b1715aa 0x2bcc0c680410022 0x90e3c28ae500a2 0x92e0c685f71d41)))) (q (q (q (w 0x17cc4ec863b15fd 0x2bcc0e081c7028e 0x9363c28ae500a2 0x124c265829b10c9) (w 0x229c0de84ff0922 0x8820decc7b108e 0x6f42b580eb03e6 0x18cc11b832109fe)) (q (w 0x196c22689d90c86 0x71478789f9028e 0x218441c880118a2 0x253c4a685f3081a) (w 0xf8c3e1878b15fe 0x15c4c683d1150a 0x934034809100b2 0x92c56a82430c5a))) (q (q (w 0x293c1ce8ac1162e 0x10400881e303b6 0x2b940288af3031a 0x9b477040918f0a) (w 0xe5c3c18d111612 0xf041e287750732 0x253c4a3888d164e 0x45400e8ad50f16)) (q (w 0x3bec0ac8183089a 0x17cc05989f90392 0x1f0c6c48aff059e 0x28c45608b1707c6) (w 0x1e14572805115e6 0x16540f181db149e 0x2d40e240b38122 0x16540598a85031e))))) (q (q (q (q (w 0x2b940288af30122 0x2972048cb630f0a 0x184417380d70efe 0x16e40d386130582) (w 0xb0416b40b389c6 0x272c0958a5d0226 0x2bc205aca8f024a 0x4561fb80eb8efe)) (q (w 0x35a0c1c7c115e5 0x3aa0dec2c1199a 0xc8450f40eb8f16 0x31444a680ea83b7) (w 0x1bf42e3862d03b6 0x29746e68ae70922 0x27aa059c0b3037a 0x1a2c53b8163059e))) (q (q (w 0x237c40d81b51432 0x1fc0c18a8f0166 0x2d2059c1bd14ba 0x45405940b58306) (w 0x37c2059c1bd14ba 0x2d405940eb917e 0x2d638b85c88167 0x4560d988090371)) (q (w 0x76e19e855b0e89 0x3f4080805306c9 0x2cc466083c083c7 0x2646f141f3966e) (w 0x90e0348c888443 0xa32125c6ff1b41 0x128c255876510c6 0x222126c717112e)))) (q (q (q (w 0x173a044c38f0b4e 0x378436b428b8132 0xb4e3bb87730786 0xafa16bc33d12ad) (w 0x59c45a42bf80ae 0x1ec11d8d9885fb 0x17e2bd805e8637 0xa54446886107a5)) (q (w 0xcf65fb82e68643 0x2f21b5c64708f1 0x20541024373886a 0x3eb451143d38626) (w 0x10d63de8af28833 0x2b9221fc0b315ad 0x17a41a144ab8f92 0x132e31d8ae48687))) (q (q (w 0xf647ad816b0f5d 0x116e22d842a89cf 0x279a1ccc39910b5 0x1efc02844e999aa) (w 0x2dbc5e58b6b09d7 0x31c4c044ef8f0e 0x56443d84390b52 0xc3c1d8836b0106)) (q (w 0x244c3df8ac9006e 0x9c427485ad0ce6 0x19142118255158e 0x2b544b28bb70f22) (w 0x1fe43bf89c71d56 0x1f543c3877d0236 0x219c5678a11034e 0x1c545658721147a)))))) (q (q (q (q (q (w 0x82187c4ef0f1e 0xdae44f836913fe 0x2b22274c037176a 0x2b342748ad50f7e) (w 0x1c8451e86eb10ce 0x29cc3c787151596 0x294a187c4ef061e 0x335418744e98c72)) (q (w 0x13be3bf80bc861f 0x13d6579805115c9 0x18a45c044f98f7e 0xdd2289c3911e7a) (w 0x5ac298453b80f2 0x5ac529453187b2 0x159e1c482f48ab7 0x30245a1835b1721))) (q (q (w 0x11ec20482c90a16 0xe2c6d68b8508f2 0x37f427c435b8e3e 0x156a285cb9d0bea) (w 0x3da2adc12b0c72 0x382c29d40f78536 0xb74395831d1762 0x227c4a581190042)) (q (w 0xe4413886f10052 0x46414740218536 0x320c534431d8722 0x142c780453b881e) (w 0x15a63bd8ada8a17 0x2e722b5c77d1349 0x15ee3c389a316e2 0x16b44e68c5b178d)))) (q (q (q (w 0x290c1388ae70ff2 0x2bd42fa8a1d15b2 0x1e3c6fe8cf915fe 0xd6c666871f0ef6) (w 0x161467c8a788b0b 0x13bc285830f0af6 0x16560958d908b1b 0x2bda2ddc23b035d)) (q (w 0x1dec57a80211d12 0x16f65218ccd08ce 0x4642e4c77b15e9 0xe44666829b0786) (w 0x3cf208cc16b1486 0x4ac2d684b70542 0x3a2c56c8af51bca 0x46457b877d0ef6))) (q (q (w 0x333438f85bd15ce 0x1f4a08cca430722 0x334441e893d0206 0x95c1c785a70112) (w 0x3d7c0da8079130e 0x11944e684c91436 0x16b44f68aff10d2 0x2b640b58d5d0256)) (q (w 0x4642fa860115ce 0xe4467c8af91486 0x33342c28a6f0b1a 0x142c2bd846706b6) (w 0x271a044c30f09de 0x2b5443489e714c6 0x2b1456385ad1aba 0xf6450885fd0be2))))) (q (q (q (q (w 0x12740aa41038722 0x22456481031cca 0x13bc187850b0af6 0x6bc12289c68233) (w 0x5644c0896f1a9e 0xc145cc85a91b36 0x206473e89e71a8a 0x3cf443b887f166e)) (q (w 0x4ac3bd8c271596 0x28f408c8155158e 0xf641c881031cca 0x2b2418784ef0af6) (w 0x1eea081c50b0112 0x74456884df0cb6 0x7ec6138549039e 0x1f945638201115a))) (q (q (w 0xffc11a89611aa2 0x279c43b887d10fe 0x315422c8bc7062e 0x301456682710872) (w 0x39944338a3d199a 0x10443bd8acb153e 0x1e441ce872d1b0a 0x1fe44e386450246)) (q (w 0x1df45628ad51422 0x5561388bc68233 0x1d8a150ca3d199a 0x1c846f9876b11da) (w 0x1cdc3f382a10716 0x16b46bc80bf11be 0x1e4408c85f1158e 0x2b2c4e38d85158a)))) (q (q (q (w 0x1fe4396877d15aa 0x2b240818a730ef6 0x142c2bd80891422 0x22618784ef073a) (w 0x26fa081c7bf15cd 0xf6407b41198c8a 0x6a416e40f78722 0x21843f386191716)) (q (w 0x111c0ae8167111a 0x3b0420c8ee9129e 0xf1a0d4c29b07b6 0x15fc11542a18cf2) (w 0x141c3a2422b845e 0x1c8c71e828b0442 0x168c17382218716 0x8862d182208517))) (q (q (w 0x379a1adc5570e89 0x19621e3c70b09a2 0x14b433d8a0d1f2a 0xffe1f387570a46) (w 0x1d9a232c00d0e59 0x115c237833b07fe 0x30121ffc5a318aa 0x1fe41ff847906fa)) (q (w 0x168c1e3800d18c6 0x1192110c5ef0442 0x343fc822107fe 0x8862d185ef078e) (w 0x3d0a1ffc07914d1 0x319a232c0bd18b2 0x1ef427a446f870e 0xb0a283c221093b))))))) (q (q (q (q (q (q (w 0x182404b8e590276 0x4ee25285230012 0x141c161c6531ccd 0xc43858e58894b) (w 0x19347ac85cb09c2 0x17ec00485a3001e 0x133c07644e18952 0x168c70186a081db)) (q (w 0x12a427080ed0012 0x3d044b840ed8bf6 0x20940b28a0f036e 0x1a43c5894f1036) (w 0x25c6ff84351ac6 0x379c049850f0dd6 0x12a414584e101da 0x24e2d185fb06fe))) (q (q (w 0x3b635086250d45 0x1272145c12b18c9 0x24e11084a50126 0x88639b848b1565) (w 0xe650a80391431 0xdfe4e5805d1391 0x2f2252c7171c79 0x1ef403344a9965a)) (q (w 0x138634580bc899f 0x1e144fc84a913b1 0x1e2c4a7881b0f7a 0x17ec2d1850d0dd6) (w 0x332405e44a99db6 0x1e145278b111612 0xbdc391870b0f7a 0x15dc254848b094e)))) (q (q (q (w 0x168c3508dff0afa 0x1541e544a78bf6 0x129c267405580ae 0x15740e24057893a) (w 0x26d4518809b040e 0x15c2fd83b90f7a 0x31aa02bc49d099e 0xc0c19b83e70562)) (q (w 0x1c8c5fc8ab90e8a 0x3b402b409b8716 0x10d424e85fb0b46 0xfbc6b140578126) (w 0xb9c4698785017a 0xf9a02bc057093a 0x4d462a84731b0a 0x21409ac7831426))) (q (q (w 0x36b45a6838b17f2 0x2d3404d82e70e46 0x2d3404d420785ce 0x2145fc8b4d026a) (w 0x1432042c38b1b5a 0x66c0ca8fb50912 0x64243850c8137 0x26c60d8805002a)) (q (w 0x28a09ac5ef169a 0x32f428a85351cd6 0x14d2244c0130bde 0x122426684a781da) (w 0x168c042813510ba 0x39ac25340858bde 0x56460d8534826b 0x250467a85ab099a))))) (q (q (q (q (w 0x253c40d81350146 0x276c512893b040a 0x5c009885d13fa 0x4d625a85ef1a8a) (w 0x65468c8c1b1009 0x1a4400a44898bde 0x129e2f7819b0cea 0x122625384890889)) (q (w 0xd74253c6771ca9 0x4d21aecb4d0a6a 0x1c5c10387230e16 0x15c244835d010a) (w 0x355202bc0930b46 0x17bc6df40858e16 0x1fdc3a18f80826b 0x148c2298c5508ae))) (q (q (w 0x14940ca83cf040f 0x300c2d186c3026a 0x17bc3108d80826b 0x66c0ca852486bb) (w 0x4d6601813506ba 0x127207fc38f01fd 0x24c02b81350586 0xccc62a40579afe)) (q (w 0xac423c8c6b0127 0x4d61c5870d1156 0xdf43fb842b1ae1 0x12263c284f486bb) (w 0x2722254c0911369 0xe6a266c6390c7e 0x1f04536450780ae 0x143e08d89a48a17)))) (q (q (q (w 0x149651f80f31375 0x14ca2a4c06115fd 0x1f04548455d8af2 0x4be0978ac48af7) (w 0x161605f883b137d 0x2a2a2c6c59f0d45 0x16f65498a8d037a 0x172e4e381bd139d)) (q (w 0x27e22e7c1bd1611 0x1dcc1b745d18f7e 0x1df456c436f9f22 0x2b9c2d688d88c1b) (w 0x26a43fc85f9139a 0x15243be8ad9037a 0x185e50e88670112 0x2bfa312c7c10a91))) (q (q (w 0x185c314ca910f82 0x185e3bd8af514f2 0x2a44433838b0a5d 0x1c2430b8a430c4a) (w 0x15b230bc4ef14f2 0x14ce29985230b26 0x219c384877b0dc2 0x16f62de899c8c5f)) (q (w 0x3642097c12f15ad 0x269a302c6051962 0x196c3028ae90166 0xe3c20583dd0462) (w 0x11d423c832d086e 0x28a43e085bd0112 0x16f2059ccf9017a 0x2cc3fc82318f82)))))) (q (q (q (q (q (w 0xf243178751025e 0x33e42f8819d0bb6 0x1df43bd8d4710ce 0x24006800b02b2) (w 0x2ce384877f017a 0x2ba456381bd134d 0xcb62ae8532833b 0xf2632b864f001d)) (q (w 0x31021eec44308d9 0xec46a8887f019e 0x9c42118131183a 0x168c1a540cf8c8a) (w 0x3794196878e8697 0x24384877b0166 0x28da059c0610582 0x1cdc123876b071e))) (q (q (w 0x1a7c1e485251376 0x1e4c59185a90cb6 0x235440d8b310366 0x4ac36d85ad11be) (w 0x29144cb8a3d1482 0x1d446f9812f05ce 0x219c67c862f0be2 0x1dec3bf80bd1a8e)) (q (w 0x240ac87090efa 0x682123c0b300c2 0x91c51a8a2b032e 0x2ce004800b0166) (w 0xcb20d0c6971f39 0x16740d0424780c6 0xcb628580608343 0x196c3b582270341)))) (q (q (q (w 0x165439b84791266 0x2fc1c582b30ea2 0x28d437086e70c8a 0x298c0de8247137e) (w 0x2243bf80bd10ce 0x16b40308791065a 0x2cc0ac8a77033e 0x1c243be8a75140a)) (q (w 0x266c3bd8a7b0c2e 0x351c30b87091a3a 0x8c4706419f8c2e 0x263c3fc86b08343) (w 0x89e4d58b7111b2 0x28da118c5ad132e 0x25f44f743c98b7a 0x4ac2d684c70b96))) (q (q (w 0x277468a89ba8887 0xf2404487f90886 0xb9c67c812f0f82 0x240c26388fa8887) (w 0x8c422181911c46 0x17c467c812f0f0e 0x6440ce8a408323 0x4bc37382930572)) (q (w 0x91c2f88b7b03a6 0x351c4338cf900c2 0x2cc0cf877f017a 0x185c384877d0ef6) (w 0x64641681a08167 0x110a0cfc1bd13cd 0x176c14980610322 0x4bc2098bf3033a))))) (q (q (q (q (w 0x2cc38e88670be2 0x1dfc05e8cf90efa 0x89c3bd87090c2e 0x104c3c3819d0b5a) (w 0x1c7443385f1025e 0x1dfc05e8cf90efa 0x185c05980610ef6 0x277441683c88323)) (q (w 0x25843dd86730f82 0x28f409586db11aa 0x6445208997148a 0x18bc21c87910e8e) (w 0x4bc5f98b59079e 0x219c67c80610be2 0x1df4059871d0ef6 0x2ce30b877f017a))) (q (q (w 0x1a8a0c8c7c100c1 0x67c4ee41a19eea 0x224196419f93de 0x89e30b80b309c6) (w 0x26fc2d4824512f5 0x11e423d84330592 0x19140fd4231940a 0x20ec31589bf0396)) (q (w 0x1a5c34a803d000a 0xe2c50285930b3a 0x1d4c39b8584807b 0x91e50287690ed6) (w 0x8c412389ff0079 0x237c417850b0716 0x29dc3c885ad0db6 0x28d4433819700c2)))) (q (q (q (w 0x29ec05e88b3037a 0x89c53981a70ef6 0x1c243be80b314ea 0x2cc67e877f0c2e) (w 0xf63df87090c2e 0x9fc14840b3950a 0x14141c18be51246 0x176c5f9806309a2)) (q (w 0x1e3c0f886e70a5e 0x2cc3bf877b0562 0xf427a40b38e12 0x17d43c742278efa) (w 0x26d2118c2270e12 0x8c456a81bd163e 0xf45848a4f15ca 0x2f43bd877d044e))) (q (q (w 0xf605987090efe 0x124437e827106dd 0x1d4426b86e48167 0x26e04d8620844f) (w 0x9a432086310879 0x157c510820b1022 0x1442d683b914de 0x1d12105c12b02d6)) (q (w 0xddc17642318676 0x1242614247855a 0x5dc25f85d68093 0x1c4460f8f9682ef) (w 0x13e213fc77d134a 0x2b9a196c27f0b72 0xeba1b7c9a7183e 0x1f9c5be892b0d56)))))))) (q (q (q (q (q (q (q (w 0xbd446f88d500d2 0xccc32281311af2 0x10cc2c18315139a 0xab416484090822) (w 0x2fdc23d8cf30722 0xe2c3bd80bd03e2 0x36b460f877f10ce 0x1e4401e85ad0e22)) (q (w 0xeba0f8c27f0112 0x23543f38b7d0d5e 0x1b6c21180bf11be 0x2f42d68a29131e) (w 0xf24219847a8793 0x1dec05e8cf30722 0x2240f8877f0716 0xf43888dad04fe))) (q (q (w 0x9fc2dc84f50f22 0x7c6388832d06de 0x15ec0f886df0d61 0x13d43df854903e2) (w 0x26d20f8c27f0b72 0x2c7c0f886c914aa 0x26a20f8c71103e2 0x9fe43385f90be2)) (q (w 0xcb64e68a6313d9 0x2f47b188d91aba 0x290c50e803d0efe 0x9fc57381f10b5a) (w 0x219c2e4878716e2 0x357453189908793 0x1dfc05e80b31452 0x26540f8899705ce)))) (q (q (q (w 0x2dc430589a7007a 0xf2413f878710ce 0x3aec10981fc83e3 0x2e2473d887510e6) (w 0x26aa13fc3b914de 0xf240f8877b1a8e 0x183460f856a83e3 0x7c62a481f10e12)) (q (w 0xf121e4c9b50d62 0xee453783c10732 0x104e3be8a8c8733 0x351c2a481f10af5) (w 0x1e1405e41f18792 0x29bc2108bd88793 0x1efc0f844338772 0x110e2fc8866887b))) (q (q (w 0x110c236c77d09e9 0x7c60f88c3f087a 0x10f651e8491147d 0x37ba1eac3d51bcd) (w 0x1894548444382d6 0x10fe21f8ae8898f 0x135e54885f1151d 0x141627a85f515a9)) (q (w 0x142e30085eb158d 0x142c56285f515ad 0x14143008ad48a17 0x149611f89108a0b) (w 0x6d2297c0d71485 0x3cf2299c88b1032 0xf6459e455d9a7a 0x15ee59c855e8ad7))))) (q (q (q (q (w 0x31d46888b450786 0xf641c883b914de 0x2bd42978ac88b0b 0x58c2bd8e7c8a5f) (w 0xd240238dba8af7 0x1f9c2f681b51e7a 0x105c475888d1036 0xc942ea8cad0842)) (q (w 0x2b640b5812b0b5a 0xe445738af915ea 0x22454745db87b2 0x130a2f5cae70f9a) (w 0x2be45e485c10a82 0x156c2d68ccf0c3a 0x4ac1ec8391058a 0x2f5443b8b31166e))) (q (q (w 0x1b0c2f58c7310fe 0x17d430381f1007a 0x9c42718c310a0a 0x1ce447942c589de) (w 0x229416686b90d6e 0x2cdc6a887cf0786 0x21dc43e806d00e6 0xee45378f3d0aba)) (q (w 0x1b613883d90722 0x2da2166c63d1a7d 0x1cec21d84c38112 0x2294166849b0d76) (w 0xf0c3ed87cf0866 0x35444af8f5b199e 0x21dc43e87e7166e 0xe441dc8a6f0f0e)))) (q (q (q (w 0x181c56c827107b2 0x49c3b7860115be 0x5ac3b985b500da 0x30c428282c50a16) (w 0x7c4277803d09c6 0xea420e84c280db 0xf641c8878700da 0xb1427782710a0a)) (q (w 0xf40f884e31862 0xf641c884d880db 0x181c3008ad909de 0x30c4162850b02d6) (w 0x1b401e81f109c6 0x21dc59887b8859b 0x10ce14c84331e76 0x1ce09380730ab9))) (q (q (w 0x10cc08b82530985 0x5ac03682cd00e6 0xb142858ad915be 0xe4436187870582) (w 0x181c0f8803d07b2 0x138c61885050c02 0x357c2ea406d89de 0x7c40b582930e1e)) (q (w 0x105c6dd4073807a 0x15541d6832b04ea 0x3d6c2948349109e 0x1cc475888d0fce) (w 0xe441dc8a6f0d86 0x138c618850507b2 0x7c40b5806d09de 0x1efc2ed406d807a)))))) (q (q (q (q (q (w 0x180430381f10d86 0x138c61885050bea 0x45e01e86a909de 0x1cc036873111c5) (w 0xf41dc8117009e 0x17aa036c4ef073a 0x30c428285f50c0e 0x1904024407389c6)) (q (w 0x170430e8731036a 0xf641ce83b90256 0x2b62024cb8902d6 0x20643f180490cc6) (w 0xf0c55788851116 0x1cc0b5811700da 0x13bc1ec83910d86 0x180430381f1007a))) (q (q (w 0x1262718c310a0a 0x12403985ad1c8d 0x30c428286010c0e 0x13e456c404989c6) (w 0x30c42fa86010c0e 0x1b42ad85c880db 0x141430381f1007a 0x12427784e31862)) (q (w 0x224545404980e6 0x1eac3e68b2500f6 0x1f3c41087f3080a 0x5740b3801f000e) (w 0x6cc60081fb02c6 0x20643f2895f0372 0x108c31f887f0fce 0xe441dc8a6f081e)))) (q (q (q (w 0x48c024803d07b2 0x1b60f8824909de 0x13c42468b451bb9 0x6e40d985c700ea) (w 0x29bc40c8bd51202 0xf427783d90772 0x2c5c0248ad503e2 0x2634388856680e7)) (q (w 0x1a403f807b149e 0x45e0248ad503e2 0x99c08b851f1669 0x21fc7aa8c73153a) (w 0x1b4572863b00e6 0xf41ec83910492 0x13bc0f881230092 0xc147358eae80db))) (q (q (w 0x27a44c185f11836 0x67a039cad915ae 0xb040ce852f1732 0xbec2018c35054a) (w 0x213c59281ff03b2 0x2d143e987f5103e 0x16bc605877b1102 0x191443485c70ede)) (q (w 0x58c0ae816700e6 0x1b0c29d81b502b2 0x1240d383b914de 0x21dc59b84230246) (w 0x21fc5ea87e51032 0xe440368549081e 0x7c401e84ef07b2 0x1e478e8c3480e7))))) (q (q (q (q (w 0x76459282fb0806 0x7ec10087f5103e 0x58c0b381ab168a 0x108c09183b914de) (w 0x21fc3f28877166e 0x45e1ec8391081e 0xd2478e807f0111 0xf0c2f68c45008e)) (q (w 0x302c3bd81171b56 0x1dbc2d785b1004a 0x1b0c32288690b8e 0x48c02483b914de) (w 0x2f5440c8877166e 0xf641c8840f10fe 0x11e0f8803d09de 0x2b1403f86c9147d))) (q (q (w 0x1cc0238ad915ae 0x7c403685490092 0x298c4fc40478efa 0x28c401e8cb50a4a) (w 0x1df427781f115ca 0x91a036c7bf13b2 0xc0c15683771096 0x1b6023806c80e7)) (q (w 0x35142f0856f1b51 0x58c4f7867d060a 0x39f44f7411782b2 0x2cdc7d88da9060a) (w 0x35c08b855f1022 0x7c4277803d07b2 0x22a206bc5f11a9e 0x353c06b8d4b1f62)))) (q (q (q (w 0x172c4dd40d78be2 0xf41ec852f01ae 0x13bc0f880890092 0x45e1c4847a81af) (w 0x261c0cec23b1221 0x10ac41a89ed022e 0x1b246d68073139a 0xf41ce80d70e22)) (q (w 0x35e3bd81f109de 0x352c75741178c1a 0x17c46a7877d1f62 0x67c3be89c8833f) (w 0x270206bc0d7022e 0x163411e41178f82 0x19dc4f18c8f1222 0x3dd434e8f750cfa))) (q (q (w 0xf47d887c1151a 0x45c2f884ef03e2 0x18a43be80d70a92 0x1b6023806d01ae) (w 0x1c44039838b1075 0x28641ce843f1482 0x1df427780471396 0x1240368ac703e2)) (q (w 0x60c54740478ef6 0xcaa023c06d008e 0x1b61ec81b31906 0x16d43ec821b1c81) (w 0x2884137825b14e2 0x31d45f48fa11046 0x3d6c59883b914de 0x5ac59b83c3052a))))))) (q (q (q (q (q (q (w 0x103a039c3d90722 0x1b206bc1231a7a 0x1c44717406d846a 0x173402481f1034e) (w 0x17342364117808e 0x67e3df8183808e 0x2f540da8cdf0ba9 0x230c3bc881b11c6)) (q (w 0x2b7c09585ad1192 0xf641c8872f0efa 0x11c277803d02d6 0x1dec0ed41ab83e2) (w 0xe342d4876b0202 0x1240f88a3f12e6 0x36ea0ffc0690efa 0x217c223844b0842))) (q (q (w 0x222c43f8f5b0786 0x6d403781ff160a 0xee453786c318f2 0xf40b583d90722) (w 0x6ac0f8804709de 0x2a32037c1830f22 0x4ac23287c114c6 0x7c4277839d00de)) (q (w 0x173402481d30306 0x1ca037c77d008e 0xf641c8840f1ca6 0x2a3444e8a3e80e7) (w 0x19bc13f41ff9392 0x16b47428b2311ea 0x111c03981ff0256 0x2cc42078f5b1736)))) (q (q (q (w 0x20445e08b89166e 0x1b0c3be806f1026 0x5ac27783d90722 0x1e440d581f1007a) (w 0x173402481d30306 0x45c521406f808e 0x7c402383d90416 0x1e440d584ef007a)) (q (w 0x67c037860d0306 0x224625406f8e12 0x1be0c1804900de 0x1ce4f38d171589) (w 0x345c4458b9b13c5 0xee4537812b160a 0x330c0b583d90722 0x1eec3a386e0822f))) (q (q (w 0x313444684b712da 0x27a473e844d0ce6 0x1bc3be83d90f22 0x7c427780470306) (w 0x21fc298419f807a 0x4ac0e9cb051116 0x1cc0d58117033e 0xe441dc8a6f0efa)) (q (w 0x11c0b5804907b2 0x1e44277803d03e2 0xf6384806f0306 0xd6418187451c79) (w 0x168c6f5856d0eae 0x33e40c88a8a808f 0x64c2f140498112 0x1ce01e8b1080df))))) (q (q (q (q (w 0x14208bc1310db5 0x298c4ee418399fe 0xb2c3e08c4d146e 0x12f4344854913fa) (w 0x3e9a0c8c03d148e 0xe8459388c30f3e 0x17543cb894911c6 0x1a9421e81590c2a)) (q (w 0x1e3c522871d0dd6 0x182c0c88a350ef6 0x1a242a485ad0b72 0xf452384bd09c6) (w 0x564416419189de 0x4ac6e38d03146a 0x67e21880bc8327 0x171c7d387a9149d))) (q (q (w 0xb2c5c48b271502 0x30120d5c12b0dde 0x167451a80a9040e 0x19dc44288a91cfa) (w 0x309c05e8ad10356 0xf452389fd0efe 0x2aa460b8a450922 0x224271877d147e)) (q (w 0x2ebc1cb8a348153 0x2ccc1a687f91186 0x1cec47187971c62 0x59476c87911376) (w 0x34542d68ce711ba 0x290425e81790ce6 0x29241658a390152 0x1e3c375808913fa)))) (q (q (q (w 0x291401e8a470d4a 0x2a63be8a3f182e 0x16b44dd89391639 0x291c0bc81910ce6) (w 0x1eea0c8c491007a 0x21dc1fd896109be 0xeac39d87f70b5e 0x108c60587671ce6)) (q (w 0x2ff44dd83e70262 0x167435185570cae 0x11341c888a90a6e 0x1e4451a865b0cee) (w 0x2f4527896515a2 0x644520877f184e 0xb2c51c80a9132e 0x291c35284e313fa))) (q (q (w 0x2aa460b8a45007a 0x2a6044877d147e 0x2f5408b88c51481 0x28d41c883ab10fe) (w 0x19c420882cb04aa 0x2f453189bb0262 0x291405489dd059e 0x1df451f8aa9182e)) (q (w 0x2b4208bc9fd0112 0x6ae01e867d184e 0x5e40c9c6450325 0x45c4cb81ab1482) (w 0x298c16789bb017a 0x291c4fe80a913ba 0x2aa404484e3007a 0x2f2054c77d147e)))))) (q (q (q (q (q (w 0x298c16789bb0326 0x22401e8a4713fa 0x29040bc860b132e 0x28fc55480a90be2) (w 0x357427741178efa 0x34544dd87f9146a 0x1df451f89fd0596 0x17c4520860b132e)) (q (w 0x2772054caa90152 0x23ba054c0a9022e 0x35da08bc5ad024a 0x7120bcc49904ee) (w 0xe3c74841938312 0x1d409381b483e3 0x81e0b1831a83ff 0x3eea10dc6e907a9))) (q (q (w 0x19ec544423d8256 0x2a47088a36848f 0x94e0e784068153 0x2f2054c0a91c11) (w 0x1c0c3b54147828e 0x9f613e80bc84b7 0x2f213fcb210179 0x10bc05e42958852)) (q (w 0x53e0a780bc854b 0x2f2162c3b70179 0xe740ab415182a2 0x5060a080bc82af) (w 0x2f209ec13d0179 0x1e0c05e414b8296 0xa0e14180bc8597 0x2f2166c39d086d)))) (q (q (q (w 0xa1405e431b885a 0xa361ce828c850b 0x2f2148c39d0521 0x2d8c05e43598766) (w 0xe861ce8c8a871b 0x2f21d9c39d11d1 0x1e6405e43b79ade 0x100e1ce8d8487ab)) (q (w 0x2f2203cbe70179 0x3bec05e44299b1a 0x10b61ce8edc8857 0x2332217ce050179) (w 0xe745144431873a 0xb3e16780bc8867 0x93221bc39d0e61 0x24405e424d873a))) (q (q (w 0xe7625480bc8123 0x2f221dc6cf0179 0x10d457840bd8912 0x2b8c01e8adc887b) (w 0x2bc43628ad288cb 0x12261c88e6288db 0x168c3ce80b50a29 0x10b62168e12816b)) (q (w 0xec224dc167111d 0xd0475e44a984d2 0x1ec53443418762 0x136618b83988987) (w 0xe441e18bb11311 0x17043b986d489f3 0x142e22386188a0b 0x1cfc3b5854b0d81))))) (q (q (q (q (w 0x147e29983c28a2b 0x13e2294c1271d45 0x9a41ec8c35088e 0x33c4e544f984de) (w 0xb9c04487f90922 0x1dec57487211482 0xdbc3be84ef0a1e 0x28640d3843515e2)) (q (w 0x375a287cae715e6 0x108c552452f8bde 0x2d1c35145318262 0x2d342f783a51a9e) (w 0x150640583728a67 0x1f6a2a5cda315a5 0x385a038cd1100e2 0x296a2aacd9d181a))) (q (q (w 0x133c556455d8efa 0x1934329877d169a 0x168c6a244cf9cce 0x1dd462e45678bde) (w 0x25144468bdf077e 0x3d8c1b5456f929e 0x22437782c109de 0x3e5a2c6c03d15ba)) (q (w 0x16342b445af832e 0xf0a2b4c5af147e 0x27521e1c39107b6 0x1b446f6458d82b2) (w 0xa6c2b745af896e 0xdfe1bf89d68adf 0x1422eac7bd00a1 0x1c1c57b45db8f92)))) (q (q (q (w 0x138c2ed8a4315ea 0x1be437f805d0b9a 0x29e22edc0030de6 0x14402e85db0f92) (w 0x178651687f88bb7 0x258c3a3844f0f75 0xe1c52682e70ec6 0x2fcc39b8703062e)) (q (w 0x1e440ac80bf1e6a 0x2af45898d911e42 0x237c3f38131145a 0x35e446a89611662) (w 0x14421186450b5a 0x23545988b1d161e 0x2ecc57e85ad1af2 0x19cc02885e113ae))) (q (q (w 0x13822f1ca2d09c2 0x4d410845eb945a 0x23640988a4d0b7e 0x28b43fc89d70c8a) (w 0x19cc2d680510922 0x4d62f18b070bd6 0x2a0a108c2cb160d 0xe1209ac5db026a)) (q (w 0x25d4053859f0176 0x71c73780dd154e 0xc0c51685f31836 0x2ee0c78469060e) (w 0x2ec183cbb315f9 0x94a05dc4e3041e 0x3c413d8449082a 0x16c424980c90fae))))))))) (q (q (q (q (q (q (q (q (w 0x171c0fe87770ede 0x23f44008b89187a 0x19a4347890511fe 0x1f431d81310b16) (w 0x70452680871316 0x7b411c81571dea 0x1040088abd0b72 0x1062f089d68023)) (q (w 0x31b42f98afd0022 0xc1a008c18f0176 0x440c78d530be6 0x2f045c48aec8023) (w 0x2a0c0088af0810f 0xbb2008cb13026a 0x387205dc2f51126 0x326291852d0cb2))) (q (q (w 0x2ba42898a2b1481 0x29dc01e8aeb0ef6 0x3d8a09ac6890a1e 0x10ec56b81351456) (w 0x29dc0e48113029a 0x182c3448a8f0a1e 0x28ac17341358012 0x7f624880ce8383)) (q (w 0x4d2107c41d15e5 0xf7209acaf30f82 0x27ac791841d0482 0x21542778a8f15e6) (w 0xb9c018860b0a1e 0x1dec0058733130a 0x25c56386f70d12 0x2bac09a80951482)))) (q (q (q (w 0x1244517400b807a 0x1df42778ad71e46 0xf4575800b14ee 0x2541738a4100d2) (w 0x1dec5748097158e 0x9461c400b826a 0x9646518d5105ba 0xa6c1078f3b10fa)) (q (w 0x1b6438e40318de2 0x2904791803114ee 0x2ba4005803d15d6 0x2bc42778af11456) (w 0xdaa005caf10382 0x13bc5158a4105ce 0x29dc574803d15d6 0x2a3c1b786eb0a1e))) (q (q (w 0x2bc40d386890016 0x12d2005caf10ef6 0x35444a8403185c2 0x2bcc0058102812f) (w 0x26fc2118a848017 0x4d61cd83068207 0x70665b844314ed 0x3ea031c06300c9)) (q (w 0x344061406585ae 0x30e1b9854106f6 0x3c92068c2971a49 0x3cba07dc1151c6a) (w 0x17cc4bb404f809e 0x4ac614828a822b 0x1372107c94f0fce 0x8e62f88cbd0cea))))) (q (q (q (q (w 0x8e2120c7c100a1 0x3d211cc03d0a5a 0x20c2129cc350096 0x171a12cc5010ac2) (w 0x1f9c244428b8f52 0x10540b68618852f 0x12245c580f504a6 0x2ee45c5416d889a)) (q (w 0x247c5b342539446 0x2b4c7138af085af 0xb8627c8c7285bb 0x3364ba803d0199) (w 0x263a1b5c67712e9 0x3d1c4a789a5052e 0xa5e1ed83910f16 0xdbe7a284331349))) (q (q (w 0x12221bdc491160d 0x14f468943859782 0x12443f08dc10a02 0x369c4d543dd9712) (w 0x2fa221dcc570b82 0x1c61dc8a6f00e2 0x1244377809711b5 0x1df46b64097865e)) (q (w 0x358c3bd89b28887 0x19cc25e85be8893 0xf44d68197134e 0x2a417380ce832f) (w 0x19142488433032e 0x2243fc84ef131e 0x35ac4d589a5132a 0x26d4221844914aa)))) (q (q (q (w 0x3e9a0cbc4591322 0x59c3e744438dde 0x624117444982ba 0x133426589d88a1f) (w 0x9762f9825c8997 0x251a21fc77b087d 0x10d40054513810e 0x2442778f048a5b)) (q (w 0xbd617a80a88a83 0x8422c5c39b15f9 0xf041cc87751a62 0x84200ecb13003a) (w 0x1c0c1bd42118dfa 0x1d8c25b81bf09f6 0x160c1fc8363197a 0x1cdc3fb8bfd08f2))) (q (q (w 0x22245a08c910f56 0x1914108801d110a 0x275c5418791089a 0xb9c27787bd13ee) (w 0x67c20880690152 0x341db8373052a 0x743de8ad2803b 0x1ef4571401d89de)) (q (w 0x64c0ac801d037f 0x38640e281c90122 0x13bc12e85f3085e 0xf24296814b0a82) (w 0x64e3de8090803b 0x17cc21584ef1786 0x76296801d0a82 0x1bcc1f1856f0f15)))))) (q (q (q (q (q (w 0x846277858a8393 0x3a1a12ec37d08f5 0x7410885f3031a 0x6c512401d8a5a) (w 0x8463e1801c831b 0x84400e87bf0719 0x1ef42368ae2803b 0x11c2108c01d0b9a)) (q (w 0xf2410842959ec2 0x3c12108c09109de 0xdee04884ef0f7e 0xb2c304842f185d) (w 0xb3c23d8ba30422 0xb14131837b09c2 0x98e06486868423 0x67c00e85cd0792))) (q (q (w 0xdee0dd846b0c12 0xb3c1b683c90071 0x742e68cd506f6 0x8440e28609085e) (w 0x6fc04840398c12 0x84602e846c837f 0x742e683c9037e 0x84201cc4ef0072)) (q (w 0x28b416741bf8b9a 0x2854167421180ba 0x13bc1e480390422 0x1efc0484039803a) (w 0x2440c988988423 0x138201cc4ef0072 0xe60c9803901ce 0x182423581bb04c5)))) (q (q (q (w 0x2eb416784e1037e 0x51c00e85cd09de 0x69c00d8039029e 0xc3c44c40918326) (w 0x74028809109c6 0x2eb42558ad881cf 0xe41878091029e 0x1ef4073426389c6)) (q (w 0x39e00e826300a2 0x53c048821115b1 0x133463042118072 0xb3c4f6426380a2) (w 0x23545988b1d0ce6 0x44c13189cd0306 0x6c01c814f028e 0x24410885ad034e))) (q (q (w 0x6e00e830f097a 0x32bc045828517ad 0x240c00186eb1d96 0x4f40a5801d15a6) (w 0x84407386c30072 0x13ac10840e78036 0x363c57e4147803a 0x84400d80e7028e)) (q (w 0x7200dc01d0122 0x22c05440918baa 0x39e0488bb28117 0x39c5b882cb1779) (w 0x69c271808d09aa 0x52c5e186eb029e 0x2445878039027a 0x13840df408d8036))))) (q (q (q (q (w 0x234516801d059e 0x13ac57e408d8122 0x23600e8091011a 0x28b42e682cf08d9) (w 0x2f0c00d8b0f14c2 0xc01c813d0296 0x2262048c01d011a 0x6c5878051018a)) (q (w 0xe409e814b1786 0x7404680030122 0xc0c984648007 0x13bc00d8039029e) (w 0x2a47b184828007 0x34a4670401b8722 0x160c33989cf0922 0x95404189b70ef6))) (q (q (w 0x27444e389bf097a 0x1bac2e685b9007a 0x301c0c8401d983e 0x238c5938c4f1456) (w 0x29f42d68673163a 0x298c4f04039807a 0x6340018a730072 0x1fe460f81a7007a)) (q (w 0x69c01e818d003a 0x74271830e803b 0x29e43fc89cc803b 0x69c01e818d003a) (w 0x267c0e3401d8f7e 0x307c30582250dd6 0x196c3d88e4d0b92 0x12f46818b1d02b2)))) (q (q (q (w 0x236405440398b5a 0x2bdc60f8a2b188e 0x2cc45ef8c910072 0xc3c0c188d511b6) (w 0xc09885ad007a 0x763df801d0c8a 0x2d8201cc2670175 0x24844b586cd0d8e)) (q (w 0x238c47387e31cf6 0xa24339844d19da 0x20e25e83910b5a 0xe2c1d784030071) (w 0x237c3f38c8d0e42 0x273421181310306 0x2bdc04189ed113a 0x69c01e818d1456))) (q (q (w 0xc00e83910772 0x2b2201cc79109d6 0xe45b68049170a 0x634196403989d6) (w 0x345c27581a7007a 0x16b401c8f6310d2 0x126001801d0722 0x2cdc1d6850b051d)) (q (w 0x216442b8bc1086e 0x71c089806905be 0x6c0ac81711ce2 0xee40d387d50536) (w 0x2e8460f86eb0c16 0xc1c88f630b5a 0x63453140838152 0x2d5a046c1a7007a))))))) (q (q (q (q (q (q (w 0x10e44fa85990426 0xda473884790226 0x12f404181591e2e 0x274c00dc29b0036) (w 0xf40d387d513a2 0x12460f86eb10d2 0x3d8c1c880a91856 0xc2d6801d0072)) (q (w 0x27c44f9801a8107 0x1f546158083011a 0x2a42d6803d034e 0xe4401c8f631a2e) (w 0x307c375801d0006 0x16da00dc30f0092 0x252c487813317be 0x3eca00ecc071372))) (q (q (w 0x309c06680398cae 0x7457b89d10472 0xc01e8f63019e 0x17e473280a909c6) (w 0x12443c3801b0016 0xe44df4049861e 0x8e461380cf000a 0x12440248a7905ce)) (q (w 0x2a418784e30006 0x17e401e8e6512ca 0x163c3801b0016 0x273c44284230709) (w 0x1a8c2268657051e 0x309c6d482c713de 0x313c1d982390356 0xc0028c4715ea)))) (q (q (q (w 0x1e3c3bd830f09c6 0xf473289650152 0x1e1c00d800b0bf2 0x2f7c57740058f7e) (w 0x21ac5428919121e 0x2a44b28b091872 0x138c732877b05aa 0x17e45888b17061e)) (q (w 0xc00280510016 0x163c002c787007a 0x6c5158e468037 0xdd40384049800a) (w 0x1f420b88610642 0x2f8c492817100ee 0x12f47b38ee31066 0x9c414d86ef0722))) (q (q (w 0x2a014c0290e76 0x46c53a87870ad2 0x3d8c0144071800a 0xc23380490152) (w 0x1e1c2328adf0036 0x1c4187811b14ea 0x307c7234029800a 0x6c0148adb0e2a)) (q (w 0x31b45e94005800a 0x9c460c86be8037 0x163be80048053 0x2a2024c7410ecd) (w 0xe1c19f40719812 0x1dac1bc83e68107 0x1744d2408d8ec2 0x39dc40a8ec08123))))) (q (q (q (q (w 0x130c29e88708177 0x192c3d581ad09ee 0x2c74335866f0f22 0x32444ae816902be) (w 0x2f54681881b1662 0x191446f88d511b6 0x29bc4df81031a02 0x1442d684bd14fe)) (q (w 0x308c05440cd8256 0x2c74335864b113a 0x235446d8b311922 0xf453e8a7f140a) (w 0x33e0af81690b5a 0x2d5c2e186310c95 0x29fc0b4815f019e 0x227405440cf8b5a))) (q (q (w 0x27844fa80cf0406 0xf453e8439140a 0x31ba067c12b0b5a 0x33c0b286150ef6) (w 0xf453e8689019a 0x29ea066c12b00a2 0x29d406686ef0ef6 0x17f453e899b14ee)) (q (w 0x182c2f88d3b0c0e 0x2a0a066c689007a 0x14d2066c0cd1b0e 0x3a32067c6770cf6) (w 0x128c06782cb05a6 0xe5c3d140e78916 0x1484084817f10da 0x331c6e98a07161a)))) (q (q (q (w 0x39c47d8b930d4a 0x2e245938bdf15c2 0x253c4a38945111a 0x11f446886f50f16) (w 0x24dc14d84e30916 0x241c24385cd010a 0x33e451640e7899e 0xb9c24380a901ce)) (q (w 0x1dec3be84b281cf 0x12cc17583c88207 0x1bfc3c5894f11f6 0x240c24381031786) (w 0x12b406785de8213 0x3a418f40cf8bd2 0x2b8429b852110e2 0x32640678907095e))) (q (q (w 0x12dc0848425126e 0x31445d484fd0ac2 0x253440d88611712 0x1bfc3c5894f128e) (w 0x240c03f81031786 0x2a423e88d101ce 0x1a2424382650916 0x2140c6890b05ce)) (q (w 0x121a067c4870b9a 0x39e2438a310f96 0x168c39185230119 0x21426784b50aa6) (w 0x2812046c4870b9a 0x23407380cf0a0e 0xbda046c48709c6 0x234516871f07ce)))))) (q (q (q (q (q (w 0x21418584b50a46 0x168c26784870b9a 0x2363bd8a5a810b 0x40c52c4085810a) (w 0x2162438a31010a 0x242c3de877d1459 0x17411440cf890e 0x21448680cf120e)) (q (w 0x154435140e7890e 0x12cc25a85a30c0e 0x241c02e8a2d01ce 0x121c042890d019e) (w 0x2a202ec90b14be 0x5c48540858e46 0x39e3e18bb2819f 0x3fa081cd0100a1))) (q (q (w 0xf5c79d40ff8b52 0x46e2d081f08213 0x332a09ec3e116a5 0xf8424d414787d6) (w 0x53e1f585288297 0x3aa0b8c3f11949 0x4cc0bc40eb8902 0x5fe298805082f3)) (q (w 0x1d7a061c19f0185 0xf5c105418388ba 0x3ee1f580fa831b 0x2dca0c8c6f904b1) (w 0xf5c010419387ee 0x6ae09584e68043 0x1e5c221879f1d51 0x386c05480430d4a)))) (q (q (q (w 0x185447389211922 0x3b7c4718b2712a2 0x124402886ef0b5a 0x6b639080a88087) (w 0x2a20f8c3810151 0x9f4054420b8706 0x8961bb80a88423 0x2a2114c3890151)) (q (w 0x1c9405442598716 0x9f638c80a884c7 0x2a2142c70d0151 0xde405442898e26) (w 0x27e04f80a8858f 0x2a2050c0a10151 0x23c0544095812a 0xa0e14180a8811f))) (q (q (w 0x2a2154c2a90151 0xab405442ab8556 0xace15980a8855b 0x2a2158c2b10151) (w 0xa1c05442818502 0x26604c80a8850f 0x2a2157c2af0151 0xbcc05442d385da)) (q (w 0x2a617780a885bf 0xaf215dc2c10575 0xb0414642bd8582 0x29e16080a6851b) (w 0x512051c2c10145 0x1e0454641458806 0x2f8477042c19526 0x307a173c6a511ae))))) (q (q (q (q (w 0x1f0448542eb835a 0x11145e180051212 0x242c0448fbc85db 0xbbc3c58bc285df) (w 0x285a177cbc1128e 0x2245e1878b041e 0xbbc1d8841d1212 0x242c3788271037a)) (q (w 0xbb449d83eb0256 0x83c04688fa841f 0x24dc01e8a5a841f 0xa2c540420f841e) (w 0x2e2409584910886 0x2fac795428b964e 0xaa403487370a56 0xbd42aa8c9104ca))) (q (q (w 0x99c1d188db05a6 0x24f431c8097065e 0x2242f886ef0922 0x24cc484878f04b2) (w 0x4ac48583d907d2 0x23447d82ed1276 0xf449b820f035a 0x1402132c4451786)) (q (w 0x35440348443030a 0x22e413388db05ea 0x12441458097065e 0x242412c80890dde) (w 0x4ac48587cd0c72 0x24dc0d682ed1276 0x347449e4097807a 0x23447d8265012e)))) (q (q (q (w 0x11145e1820f035a 0xac41e5408d9b16 0x2360468a5a812f 0x962107c25908f1) (w 0x38ba132c3690d7e 0x20b44f242ef835a 0x23ec021815902ca 0x2434176893b0ef6)) (q (w 0x24dc2ae8907011a 0xc92179c089007a 0x12f4179893313fe 0x23448682590112) (w 0xbb449d855d120e 0xbc2179c03d126e 0x234486812b0882 0x24ec2ae8907083a))) (q (q (w 0x7da17bc90b05da 0xa2c25e88d512b2 0x1bbc36d86a50922 0x1dec67c88fb1206) (w 0x1f341f4893d05ee 0xf449b82f31212 0x241c095890b08fa 0x24ec046890d0aba)) (q (w 0x380c4c941f785da 0x25042d186070a1a 0x24243e68171127a 0x1bc448180890e3e) (w 0x1dec47d81bd04e2 0x2f0c01e81f7126e 0x1574483812b088a 0x24ec02e890b011a)))))))) (q (q (q (q (q (q (w 0x2f0c277805d85da 0x76c3b3408d888a 0x7de22c833c82e3 0x2632179c67f1401) (w 0x1d447498769071e 0x195403389d90b26 0xfcc54e86530c9a 0x1a3412b42f78caa)) (q (w 0x48401583711752 0x218462881b517fe 0x1e2c4a7894d1036 0x31a413586ff1b32) (w 0x12f4220844d1d6e 0x175c7628a710b36 0xf9417181771d5a 0x14844208c7b10a2))) (q (q (w 0x5ac78a83b914de 0x1ed41e0402b966e 0x2cdc0b583e50eee 0x5c42cb402b8056) (w 0x1c0c4c68751071e 0x193417b8e9300ce 0x140c34f89d90ca6 0x3a4c15089d88243)) (q (w 0x16742d48067131a 0x2a7457f81210b26 0xf946bd8b1113f2 0x4861f780bc80cf) (w 0x19a0b8c16b1b31 0x14432d86731daa 0x5ac2a48b1b0242 0x4843c5426b95e6)))) (q (q (q (w 0x2bfc179806685c7 0x39c4fc8af300a2 0x110425c802b0a6e 0x3b142eb85d3089a) (w 0x183c17189451662 0x48476a8787162e 0x3c1c4a2402b95e6 0x19e76a8ec103fe)) (q (w 0x19c4a284bd1651 0x2bcc01580bd1d82 0x8c1d6402b8242 0x3e1a033c127036a) (w 0x1f9c03387db162e 0x2b040908ec1129e 0xb8e3c08b08824f 0x3b0a179c4f504ea))) (q (q (w 0x3a9c5a882f3024e 0x3b5476089451662 0xb8a093caf30242 0x13d409382a304e2) (w 0x3a9c56087d3109e 0x25145988b5100ce 0x3b54760894f0fce 0x1ada093caf30242)) (q (w 0x1e0458489510a86 0x13d45798b1705ca 0x31d454c82e28547 0xea415182a707fa) (w 0x2c9c44684f5162e 0x16cc3b985d7128e 0x1f4c42787d70ba6 0x2d440338ea71582))))) (q (q (q (q (w 0x253c3f389451662 0x2bcc0908ed51d82 0x1b9c66b4067824e 0x49e12c8db28243) (w 0x1bd404782a385be 0xa8a153c6e71622 0x1bb437d808f0562 0xae40f242a39612)) (q (w 0x134c27a41e5855e 0x7941518781054e 0x82c14080a88547 0x18c62a8db2854f) (w 0x48437f8059054e 0x7941518ad51542 0x49c05440639462 0x49e1e88d35050e))) (q (q (w 0xd4360875b05a5 0xb4a0f2cd350066 0x362412c8f350502 0x15e426d812703ca) (w 0x335c09086ff0dc6 0x4865188ad51542 0x48427185071b11 0x49e2d1852e8243)) (q (w 0x79609282451dc9 0x1f6a031c0630241 0x34da090c4bb1bb6 0x28ea143c9d70412) (w 0x14745cf8d8309e2 0x114003882103b2 0x16240584007820e 0x1c32f82f90d1e)))) (q (q (q (w 0x392c61e85451576 0x217c3f9887f17aa 0x1140be87cf0fae 0x270c04388130372) (w 0x217a003c1070256 0x1c0be820116ea 0x21c40981b9008a 0x2e5a003c1070256)) (q (w 0x9400f8b8d0eee 0x21ec4de401f8046 0x1c0fd882b172a 0x21c40981b9003e) (w 0x199c3dd40078256 0x30d4040834d1f72 0x25845ca887b1762 0x4ac413882b166e))) (q (q (w 0xa24569401f8896 0xa7c56180a9161e 0x30d455f82590526 0x10545ca88871762) (w 0x1f6c77b844b083e 0x8e133841b1536 0x197c012c74d0f75 0x1167258545047a)) (q (w 0xa7c0548285161d 0x2ec461a82590526 0x259c02288df111a 0x6e403482670046) (w 0x3bdc22587d70256 0x8e20d8a9b0fb6 0x21fc4b08bd50089 0x8c1d6410790ee)))))) (q (q (q (w 0x1f6c77b844b020e 0x112011c12b0fae 0x22144468b8912da 0xa7c0398022808b) (w 0xe442118045186a 0x107c63a844b0f86 0xd343dd4023882a 0x23544468961186a)) (q (w 0x146c30f823d11be 0x8c0fc81d90a3a 0x112c40f812b003e 0x7e20a841f18ea) (w 0x197c05880e30d1d 0x1eb434740238fea 0x23fc0fc80230a7e 0x170446f8b89105e))) (w 0x6e400f876f080a 0x7e40f841f0256 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,12953264180),(2,16711688345),(3,79327478240850432166707703240854686985526418916712471),(5,117658012811350),(7,119860593524869),(8,5030515472806618623608389731000351),(10,119860593524871),(12,119860593524883),(13,69521204589672051368190105),(14,31133566480225694770438185),(15,10933350366560246627082309682086227905921776586267277667066753495324475396),(16,31133566385640206856691737),(18,14093861963150985248815),(20,2048704127350507946611672023728136),(21,35559364205650277453998094074767417366),(23,62871669684270893469147278),(24,574473699875714457777005248644),(27,15099961385),(28,1013428127416950937),(29,116561655931021),(30,2040039),(31,108312969494662),(32,1116998822741868572),(33,3800484190580992712726),(35,574473699875773015019937693897),(36,1071982619355644077),(39,262464748901864310168371920935),(40,8322211925),(42,104465886683271),(43,1013416031312355400),(45,7600914342913118437519),(46,80273342496821),(47,126457260597391),(48,16711950460),(49,8560113500200828346473),(50,586846449257846766231025156228),(51,291302311572687072902414476368448189546502),(53,126457259958377),(54,148569429399759833485304578068),(55,999917878961758355),(56,905329639114735656),(57,16711123046),(64,6247705145133938837241673724141572),(65,8707732500884695056524),(66,15638011944),(67,126033911278573611454472212),(68,16711688264),(69,84121834545192),(70,9798992004),(71,110510113611816),(72,8301989679861305368600),(73,7121303503896845787298),(74,84121834528808),(75,1040435979809374248),(76,110510113595432),(77,4706091021635264680043671928979588),(79,110510650499112),(80,110511187370024),(81,5608458792079585214505),(83,7379346223155702169641),(84,8560081975006121230376),(89,30528513220555479965835284),(90,8302007721203017654408),(91,7674638263315883761806),(93,36573843245363281145356313),(94,14362312756),(95,37783433354946641343717405),(96,104465886920727),(97,547232368628052524075070922804),(98,1040455222470844551),(99,38365811920806453636391324482660539411576364630033),(100,1013428677642936476),(101,574473095154568256077478568134),(102,68010084109550624679837749),(103,89619191332988),(104,3434459057412439675039373589965673798035472390),(105,8301967182756440096913),(106,8523359642336978264207),(107,309501936738399741272404443144),(108,419245489656327940694835022079388746301444),(112,684615318785925141),(115,2031713),(117,252565763055637102942576877574),(118,123709756735696),(119,9150409306713055330424),(121,37782916742528135034478621),(122,11437526295343385714710),(123,31133566345106709893292054),(124,36875853451928594498764819),(125,1012719580152844824450391343129),(127,1013416028762390664),(129,1531271707766267929),(130,824253300681728150),(132,11363649245956488470569),(133,108206203155103788065808425),(134,118757524660360),(135,7010478902823754031246),(138,1013431976378949785),(139,227807264501285298820341743633),(140,6715317473097865142326),(141,923344037020311688),(142,7121294488449844215836),(144,1002834193910409017964586123268),(147,8560329705424642711688),(151,75264044950195159594098772),(154,2031840),(155,20771337599837721755763337266649415684),(156,62642323688353158928229777336067915801),(157,8301998716202987495557),(158,89464311009554755215458329),(160,86321663205428),(161,2109586025132282222282367259844616),(162,7047507516552784347189),(163,89464237222577360865640473),(165,10330424401798520537095),(167,11363433067675876794373),(168,86321663090740),(170,762608846858151740107842101273),(171,7822122130718134927413),(173,14647012049144898576388),(182,28320028702761097341006797908649768192072002805780),(183,119998505593084561550729220),(184,299612924788357707527442604040),(187,12617996332615961337863),(188,257522057164249041770960535557),(189,11437445226701668032543),(191,215427258796971475661654056989),(193,62266579616683123390202000),(194,127555160875089),(198,262469585601352522006712885273),(200,812125239503877955159625072648),(201,36573843294895179055702036),(203,869299743725125656),(206,3136194219649267867665),(207,106115556941876),(208,68010047283624718680432704),(209,869291496649801887),(210,963870386419851397),(212,2454434036766052258443254263259161),(213,2150183032292206961375767593132057),(214,16712015912),(221,123709756612761),(222,3726625148993387438105),(223,74961702751760169766150229),(224,963870386418819095),(225,8301994186211859808392),(228,36573806401422976568713257),(233,2152166205838858250803170871931280142322810900),(235,389329884951174371177438964367626783047694),(237,15906668685),(241,8818480512723286368396),(242,299612924714570716938483408904),(243,1040457423105220809),(245,267426484283635815526437519368),(248,106114751766568),(249,124824800923965350285336598),(251,1013416031312666681),(254,309515538334565624204746891293),(255,84627500849889521692753925),(257,255041945365640239257001074710),(258,1693419987257458729),(259,299612924271848873463508049937),(260,9150287705672744869909),(261,11879686184),(263,12953567272),(264,95118829191208),(265,119688268305299409180672066),(269,574474001996506921287833665669),(270,136904298168360),(271,1906700024235119248655621244010518),(272,1044961014946766885),(273,16643981377),(274,106114751782952),(275,1044962121573064870),(276,106114751537192),(277,932349587141902486),(280,130307430383805),(284,1121520016971981000),(288,5839167553),(289,127244497174535090051661844),(291,1013430876934693071),(293,99136381680793537099407385),(294,69521684250049566110588981),(295,255041945365640247503338283028),(297,4464580470439084851220),(298,106115154305177),(300,12953460776),(301,1062976521022079152),(302,12953551023),(303,1040449724912705683),(304,1062977070844739758),(305,136904835670056),(306,732918840458343834389439750152),(309,291302311227881158486191495560687358582809),(316,1013431976647590045),(317,14610298719827592028177),(318,15638241320),(319,95118292983860),(320,125905692565544),(321,90718635196456),(322,15638257704),(323,386601978054487695099226113023435073650719),(325,8458074320866134392080423404871705),(326,774709854475821097),(327,11437445230550093045801),(328,1026915284114505781),(330,7121289989249203282078),(331,524933730372321398236289359925),(336,123709756268701),(338,106115557072948),(340,100617059360808),(341,96218475716648),(342,127005338427432),(343,100616522227752),(344,127005875298344),(345,127004801294376),(347,262472003526832780652107153414),(349,819750800901324841),(350,1035923583015108649),(351,1035927981531652233),(352,105559827841088),(353,123709353992393),(354,103365100077108),(355,11879702568),(356,1044949475578585250),(357,1876020),(358,851282595698409525),(359,106113745018932),(360,1116976274297233449),(361,1044931881714614312),(362,1026930674525446213),(363,15532653963203970900038),(364,232759024658426833114547609625),(365,106115154436246),(366,846825948168123464490605592598),(367,1044931881714384936),(368,51513832081292395226898473336812388377),(369,14295203940),(370,262474421489161483201370275844),(371,257522661737848336671320621092),(372,126034354072502719557697556),(373,136904298405928),(374,84122438516868),(375,9187487472685054885928),(376,26296424243129542303227924),(378,1044931881580167208),(382,84627500849890621204365319),(383,1013427027301343385),(384,1806001728584532012),(386,1013428677844246687),(387,16644833400),(388,68010268689595098369458332),(392,1013430327178862751),(393,93695551328666361425813529),(394,102266259734690),(397,103916399468596),(398,255046175757382102975124938777),(401,901327947572963502295234478148),(402,26297272838395678129823769),(403,12544168821173281521669),(405,11363464595622852763668),(407,12544240884268099248148),(410,3991983132392807325053001755931206494487461892),(414,123708011692089),(416,51178827521863137967506541813854011398),(417,123709756727509),(418,14942295089804420415504),(419,9150598488138068787264),(421,8560302678878136623240),(423,11437233557518980210713),(425,1013428677709635729),(427,105016045478050),(428,103914923008052),(429,130307430523052),(430,66498041319243261653786772),(434,131402243891334),(437,74961702855361106359713912),(438,9150301217023463555192),(439,954848893110493205),(441,869298643609600052),(447,9150598488138068492316),(454,8322482228),(460,6287809439160762819127105703559172),(461,1835129),(462,8321925144),(463,127558852403366),(464,864791187838902297),(466,9150598491985956544632),(467,869299742987010207),(474,136352327770232),(475,103363288014900),(477,869291495978688669),(478,1022571721747150195295640870967),(481,11437526291494960676886),(483,8523368657784785150085),(484,1744948),(489,299612621634565600185275375641),(490,869299192559968308),(494,4650151844964178751630933376860999241173401608),(499,131407076245678),(511,84626873647073619884580881),(512,1071984269965263020),(513,103915594154037),(515,968361341596360756),(518,1013428126947205273),(519,93091900048575593386844185),(521,136902083248192),(524,36573843245363831035568166),(531,1013431976446304413),(532,869298640253255708),(534,7969948288735704571957),(536,8264825944947502260245),(537,702645110458195989),(538,14362288214),(541,841868141241845369518342946889),(542,16644751446),(543,75263528432284618715373593),(545,13134568225872584286281),(548,14351864157159685283844),(552,1044962121572868231),(557,7121303503895436451997),(559,1040432130981879958),(560,86869740609591),(564,106115154411670),(565,123709957939353),(567,1044947826982265005),(578,8302007724501015715990),(580,93090424327065744735379485),(590,14363033721),(591,11953940565911451246596),(594,1062975421241958576),(595,1013430877136019657),(596,93089501971846010809688084),(599,954875284611965060),(600,959378884239335556),(602,1026937276964839556),(605,14942245541958624911366),(608,5030587289350263811487800436637816),(609,84627500849889521961213969),(611,136904231616608),(612,84627943571740693652226053),(613,116558702321757),(615,123709488275657),(619,9187455935386055524416),(620,6287975336424432441283394563915780),(622,1035941177416278150),(623,33551491928950896100589612),(624,106115154329652),(626,3300651863796167059305211869282711465090924548),(628,4612122915425703084052),(629,6510272597),(630,999917328065290399),(631,2039860),(634,14363033724),(636,6287809440369651736244738735775769),(642,7261944470583309496451026114625556),(644,66498890031626076663390340),(647,8191322747111201783961),(649,113944653082427319707410452),(650,1044961021390094500),(651,591805464962424588981524570308),(652,1013429223438647417),(655,138665908974827849842021269512),(656,15053020595190753755202),(658,3579051186508106293273),(665,9150598488687086116984),(669,309501936738399741272404402184),(675,126034354081518715711144013),(676,16711123040),(677,5679688767732671718854850622201876),(678,123709958062285),(679,130857454641328),(682,20771378191899166632398626289141383188),(685,37782510923167361879416857),(687,84627943648308485461057558),(689,108211478896886720404004943),(690,886464203882927368394676707396),(691,123709488177311),(693,18740379584583234373206036),(694,1071984269965525196),(695,933438225492831272879184601129),(696,7121298993149788831901),(697,8707908164362255843521),(698,127007486189734),(701,25692367139172750872272921),(706,1182055203657258123062764038749078108659400708),(709,16644833376),(710,84630378834716590227005448),(712,1044948926493753519),(714,28413151353713248545480726),(725,84626873593024926529536017),(727,51512088066452581575586299112174583863),(733,693263348105098293408602136584),(734,564564738362135384879714967593),(741,564561109960881122918252380185),(743,68913346893410246985064473),(744,10603995166),(774,136904230830164),(775,3800421132487614603289),(778,31133049971391631775154196),(785,250090185208498719256916205588),(786,16710893633),(804,31133049957871486172020743),(808,999919528094982301),(815,14610298741271156064322),(816,869295345208934557),(818,255044967753976253774043537433),(822,93089354384378223936118804),(824,106115489874079),(832,8597218685024631726230),(833,16644571256),(845,648586520961425417),(851,123709823844497),(856,105563317837848),(862,9150598493085333971064),(863,732891031327367257607949852680),(896,869295344269099036),(915,9150634525732254580777),(916,1013427024415490181),(918,106115490046114),(926,1639378441399271468),(930,130307430383788),(935,1648378493358686254),(939,131407076188334),(966,93091014622876103306788905),(970,869298093048455313),(973,7221300421399992346251369870688261),(974,123709823721625),(987,869298094457766033),(1000,118757524684821),(1002,548888),(1003,1787965337157812228),(1005,1823994134176776196),(1007,1842008532686258180),(1009,3514711),(1010,3514653),(1011,3547445),(1013,126033542186047456325828627),(1019,106115355779234),(1020,106115154329757),(1021,127558852092039),(1022,106114683756605),(1023,3481873),(1036,3514649),(1037,3547417),(1044,84930433299070833855250452),(1047,3547421),(1048,99136381775375726545518600),(1049,2089338279360887753965761592606728),(1051,3514655),(1053,869291496784019613),(1064,3252519),(1071,11363577188362450542617),(1072,3547433),(1076,37782068178775651660480541),(1080,262472305868950137102397882384),(1084,106114684592287),(1094,3547447),(1099,125907840344228),(1104,123709823836361),(1105,3252549),(1110,13134568225872583925796),(1111,7181353014),(1122,123709487833241),(1123,7221379655909367276171702131302441),(1125,127008962699471),(1127,1040453574210543817),(1136,13208364209916567396390),(1144,389300641935207681905832873525591345864708),(1148,2109568691251538389290972765913096),(1160,3136194219649335025689),(1165,106115154305169),(1168,3481959),(1178,2109568691251464602314677927723016),(1183,6896281736338326593711902633959430),(1185,118209782268051),(1192,13134550211474074664996),(1194,1032473428561865710277509947433),(1196,68623504908040331697814292930874253321),(1197,1071986468787331217),(1200,3383679),(1201,419245489656327940694835022079390155702278),(1204,8117540287059971874949),(1210,1117012568181407864),(1228,936854835097075848),(1232,9150409303414520447096),(1244,31133566480215799031472148),(1250,148569731631237256790002532360),(1277,123709823844557),(1279,12953452605),(1281,186922681524277),(1284,36573843236354982177611796),(1285,93695551301644764466978838),(1295,99135643833552435346219033),(1297,1693419987324559413),(1299,869295344269369489),(1317,986407080079646870),(1323,999917878961954975),(1329,106113745019037),(1330,37782141979262745380798493),(1331,8707908164363396505776),(1335,1491011),(1360,1026930674525741161),(1362,215420307399721715249061290004),(1366,9150598491986426708088),(1368,8412399899736201928725),(1371,2150190453584401461496005454520324),(1373,32039670540121858879045636),(1375,28317776298905680239081928889019472716925268705284),(1377,102762421323924269040902169),(1405,3991977687542609296293890848427492571015880708),(1422,12618036868861838114889),(1425,1540282755446382614),(1427,3416421),(1429,232759024105024499357919133704),(1430,84628017358723585962909721),(1431,127008962633926),(1432,3383639),(1435,3383607),(1437,10367349423391681953814),(1439,126033652947595385855451156),(1440,3416445),(1442,14647012062339038109700),(1446,123709488226505),(1447,1040455223410761924),(1448,1540282755446104086),(1450,93694961032856553415680031),(1451,1531274456680013844),(1452,127005875159175),(1453,1013406682913538184),(1454,13208364209366676987945),(1458,36573843357952170841579545),(1459,13208364209916567396422),(1470,1860053722890649650),(1473,860288145685758111),(1475,123709555384525),(1476,3416405),(1481,15385147564608570695757),(1490,31133566511758590756855849),(1491,15385052987366054699085),(1497,16643981409),(1501,11363464597822077575188),(1503,972895730300788883),(1504,3416373),(1505,1116972980930379896),(1506,148569731631300307184785735700),(1507,93091900048575592447320089),(1510,972894627769155717),(1512,257522057164249056065618214932),(1514,3514709),(1519,3383655),(1524,1819512527466643500),(1526,8486475169636828758150),(1527,11437260579666835742739),(1530,118210453495967),(1535,89464975092337560468619289),(1539,107598198429891477224464425),(1541,309521886043722871594081992733),(1543,136903559659604),(1545,972888030699503761),(1546,1866192152083048680727911529127956),(1549,1013430327178879126),(1552,227806659927695028712764522516),(1553,99135717629532080812924953),(1555,123709555400911),(1561,12581147876616525348872),(1562,11437260579666835972134),(1564,13134545706772720951337),(1565,3210102794784923238431),(1566,12544222866021097578525),(1570,8412616123095850721344),(1574,3210048751589394915359),(1576,3514697),(1577,12953452607),(1578,869299743725289634),(1583,15347943288499343622152),(1584,3579082729299831734292),(1590,972895729294188679),(1592,15033958525),(1593,11363577185613537116185),(1594,1783483730447679532),(1595,7261870194180952373618037546737702),(1597,14610298737421724516418),(1600,227806659927586938473215590408),(1608,3481929),(1609,2109568691251538389290972765929480),(1611,84628017354219986402648089),(1612,89464975227449398050234376),(1614,11437233557518174904345),(1617,3481897),(1619,1265559329550417942),(1620,215427259092119380839597547540),(1622,215426352397754669868924583958),(1625,3449113),(1627,819741999438700567),(1631,123709958062281),(1641,93694038668630720082337817),(1642,16711753881),(1646,7084252354570109820981),(1649,15385147561308760498229),(1650,118761685573767),(1653,3137817),(1656,1540353673946374166),(1659,13356163207),(1660,16711950537),(1665,31133234447846165530722324),(1667,9150553435095270719608),(1668,841868142865338988141386137620),(1670,869299193365414045),(1674,3210116305582194663449),(1675,3210116305583805448223),(1677,15237474523479968129046),(1678,136904768757975),(1680,1022570210552941656464167460886),(1697,123709958062287),(1700,1013428677374484637),(1702,1013431976647655581),(1703,1013430327178879133),(1704,3481957),(1705,118757524684933),(1707,127007486189744),(1708,7121298999746053267613),(1710,3210116305583805472799),(1713,10201538584),(1714,9150490368207477612664),(1716,869295344940531874),(1722,93997782959226897801060393),(1724,12544348966810663952413),(1725,14228070484),(1726,74961702850860256048349336),(1727,13422764104),(1731,12214804534),(1732,1572985),(1736,3468402264857574031380),(1737,74961702814827056821166173),(1738,9150454360303662465054),(1739,3088665),(1744,99135754491495030974652441),(1746,99135754568056224505602065),(1751,968378385771577503),(1756,127558852468911),(1758,869298094457880751),(1760,1531274456948449348),(1761,13171245515396144726036),(1762,99135754586070623149301765),(1763,255043456596755788029891911700),(1765,128108607766600),(1767,106115624304785),(1770,16926990787607296603267080),(1772,86869740888159),(1775,15301640289),(1780,12885696576),(1781,574473094970082798742581878982),(1787,28317776302989068642133190450579977017154502541316),(1788,9150566960191495512184),(1789,12544240884268098854917),(1791,1013428677307343007),(1792,67102983763327300746215558),(1795,129757942767783),(1804,972895729294188692),(1806,123709823844559),(1810,108202919607636519910301769),(1812,732917933985353553754569646088),(1813,37480722203628425615786021),(1814,465523892125557326400555437718122614956036),(1816,272378244514564324466885181462),(1820,1121520017039032473),(1821,3394592769461463490580),(1822,1062977070509400240),(1826,29319587378422851043532822),(1829,12544222866020157857817),(1833,93091900048575593386975273),(1834,1013431976714756297),(1836,8560302678878136598664),(1837,123709958094993),(1839,1540281106178498585),(1843,123709823819977),(1846,1062972121566273712),(1849,302086991293749620346058063892),(1852,15680200877151237996552),(1853,15385134050509878386741),(1854,1396146124611641369),(1858,12544240880419607224340),(1868,1693419985244168233),(1870,487301963811353673864738312059618219671556),(1874,586853704731496090487578239174),(1875,1540282755445891091),(1880,9150598493085669515384),(1882,9150598491436871835768),(1887,74961702841846459052318840),(1888,1693419987324543001),(1889,299612925046751739997726367766),(1890,124825059254943575884357657),(1895,1044962121103048879),(1896,402943173672859391873706653453362273501189),(1897,8228180198764080906376),(1898,154489504727096),(1901,123709353959581),(1903,12618036865013211799574),(1904,107598235323386772274618404),(1906,36573843218329037118275592),(1919,1013427024415588488),(1921,15435874401),(1923,8376887734489120849310723657113604),(1925,123709957972125),(1926,1071984268623224977),(1946,869295344940499094),(1948,35892259466275533344763236949854330916),(1950,93091014604860055328464916),(1951,8560302656885554716729),(1954,954848886466486293),(1956,1013430876867526809),(1958,93997782959210404992327709),(1959,11363865452274042462261),(1961,1906761922446046244282941273456660),(1963,9150485859658302169097),(1965,11437373172956055117849),(1966,1540278906819698713),(1967,84628017358716988490416135),(1968,105015575683230),(1970,711652309847171095),(1973,4464580488031472377887),(1975,49187399129987718734583325122975825926),(1976,13134536697924534214661),(1979,11437481273091007356953),(1980,15237474523479363805209),(1981,886468435344661454830715985993),(1982,31435871731111196889522201),(1989,1040435979809448071),(1995,15034122324),(2001,819738703185780789),(2002,968380035039068307),(2004,1013430876867526815),(2015,1540287703517159497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2677558 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbc1a6865f0f75 0x30f461a8abf092e 0x2cdc4b083ad1c96 0x204c4088bc11712) (w 0x31d4421844b003e 0x59c1c88b450892 0x107c20a812b02ba 0x2c4c0448a96803f)) (q (w 0x1160448a9c8047 0xf64124801f000d 0x1d245b3400782c6 0x26b40028a94803f) (w 0xb1c18a40b1807a 0x12442aa40e38416 0x19ec1b541078c8a 0x5f62f8824682cf))) (q (q (w 0x76639f84ad0d81 0x7e612c827d0ed5 0x3f211ec59d0e7e 0x3ba029c10100a6) (w 0x3ea44fc40ef82a6 0x91e09f81c482a7 0x23204ac0950e51 0x43608681c70316)) (q (w 0x2320c0c181048d 0x23202ac10d00aa 0x3b420c5c10d0116 0x21440b7800100ee) (w 0xf2c6728bec8003 0x6c5424077831e 0xc7200dc9b515ca 0x1392123c0210882)))) (q (q (q (w 0x6d41ca8ab70096 0x206c1388f3d0f36 0x1fc4a38b270fce 0x12e4a78861028e) (w 0xf320a3c1e10221 0x98c3c741e1857a 0xa261aa82ba84c7 0x432045c08b038d)) (q (w 0x6b43c7410d979a 0xa9e00284c68547 0x2f7c6288565026d 0xa9e153858a826f) (w 0xae6158828505bd 0xb4a15dc4171775 0x3a72163c3cd06ae 0x1e7c7398395156e))) (q (q (w 0x22b42e0873b0c62 0x21fc5ef8d5117aa 0x125c24c887710fa 0x1bc41388bd10762) (w 0xb7e02885ad0d4a 0x5a42628ca71ebd 0x1cec13a86b685e7 0xdcc1548d6885ef)) (q (w 0x144c10242f9854a 0x4c067430b87da 0x159471540cf801a 0xc3e352844312a2) (w 0xab614282ad073d 0x253c446829b18ed 0x23218ec94517be 0x3e00780150032))))) (q (q (q (q (w 0x314418786331b81 0x25345c48b2717be 0x38a00ac947128a 0x663b087670e4e) (w 0x11342b785af0639 0x1daa187c94f111a 0xc7e13e87410416 0x160c2d4869b09fd)) (q (w 0xcb62d4898c8643 0x26d454283d313f1 0x173c4da433f9622 0x2ec4fc434d95ca) (w 0x157a05dc9b5150a 0x2b944da82051b2e 0x183c54242059622 0x5dc03343559622))) (q (q (w 0x3d6c1a489451662 0x253c446816b0786 0x1d0c3b340679446 0x17fc35041778b3a) (w 0x1914211830a8693 0x26944d6898f0866 0x4c02e430b936a 0x146202ec017001a)) (q (w 0x27e21b5c39b0f7a 0x1ef45888a85061e 0x143c035830f8f16 0xdac6c4839b067a) (w 0x1a742a6800f0c4e 0x362219ec36b184e 0xcf41cd437188f2 0x36241b88259093a)))) (q (q (q (w 0x21c08c8a84867b 0x10cc23a841110be 0x1f9c19e8d0d0616 0xdc74c894f128e) (w 0xe6c1b8825906fa 0x35fc6bd805d1b12 0xcf61078d888617 0x2c44542817b13f1)) (q (w 0xdd6211848882f7 0x253c44687bd02f5 0x19f419e83779d32 0x35fc24e839b0616) (w 0x3d846a682cc8617 0x15344628409001e 0xe6c1b5847b184e 0xde66c48259093a))) (q (q (w 0x1ac6c48a630175 0xdee185843900ba 0xa5c1c0c4110ce1 0x1ef454280bb06f6) (w 0x1740358d8906f2 0x8b214bc30b0872 0xc3c206818900be 0x1a742a6800f0c4e)) (q (w 0x1274035836b184e 0x8b61cd8297006e 0x2c4454281a91369 0xa5c11687bd162e) (w 0xb320d4ca6f00d6 0x11ec7a484090cae 0x2ee3de80ba845b 0x1ac6c48259045a)))))) (q (q (q (q (q (w 0xc2c33e8f610872 0x19ec33b800f0b3a 0xddc1cd849d0352 0xe6c24e81a90cfa) (w 0x373c4c641a99afe 0x48c50484c30822 0x2a144da89d90722 0x253c40d8d7f1b12)) (q (w 0x1ef47d1806b0f16 0x26d425e8320845b 0x17a421a87bd1622 0x8b432a84270d3e) (w 0xe6c3c5894d18a2 0x3e8c0d4806b1afe 0xa5e5c3800e845b 0xc2e2f4867b0cee))) (q (q (w 0x1a742c9864d001d 0xc3e2ff8349170e 0xc141888c27001d 0x1ac05d43498bd2) (w 0x10d47ad8d868177 0x253c44680bb0692 0x1ac1cd8d631d82 0x71205dc4390352)) (q (w 0x253c0ac87e71e9e 0xdde1ed8a231d86 0xe6c18780bb0459 0x1ecc7bd422d8352) (w 0x2f7c3de8b11051e 0x253c4a2888d1662 0xdee0358d7f1446 0xcf41bd830b0869)))) (q (q (q (w 0x196c0d48d870736 0x10441bb4383845a 0x10d41bd825908f6 0x10e405d85ff0616) (w 0x6a4116865b0706 0x361c0358d890736 0x27e4103898c8177 0x30c72d41a987ca)) (q (w 0x10a40f2898d0b52 0x32741b489f908ee 0x33c588829b1932 0x21844468d7b0736) (w 0x1fc1f2878b129e 0x35fc0358d87067a 0x362405d80031ac6 0x9f421d42078f7a))) (q (q (w 0x1a7c164819f0c5a 0x334c2d4877708f6 0x33c16789f90352 0x253c4468d7b0736) (w 0x35fc3c589471712 0xc6b183e500d6 0x96410384391b0e 0x8b63de80bb1b12)) (q (w 0x2fa43ed84bb064d 0x1d2c18c8777072e 0x32641df83c5009a 0xa6c09e81c9063a) (w 0x2e244308b171622 0x253c4468bef128e 0x1ef403f83e50f16 0x29bc1038439045a))))) (q (q (q (q (w 0x358c0358d7f1af6 0x361c6c480bb0006 0x1ef4230833e809b 0xc6b183e50393) (w 0x19f46c38d890176 0x81e1cd849d009a 0xb5400a842908f5 0x35ec5378b111612)) (q (w 0xf940358d7f0f16 0x14dc6c380031ac6 0x81c11e80bb04b2 0x19ec33b800f1b12) (w 0x1ef41cd849d009a 0x55a00ac0bb0792 0x38646a984dd177e 0xdac0c78c6d184e))) (q (q (w 0x36241cd87f9093a 0x402026c05d002a 0x26342d487b70672 0x8d4772806900f6) (w 0x1ac4ec89f90262 0x36241cd87f91afe 0x1ef41f7805d002a 0x315422c804d1ac6)) (q (w 0x1746c4825906e2 0x1da05dcd7b002a 0x1de24e801506d6 0x373c2b884110681) (w 0x8d44c689d9071e 0xdc02e81610476 0x17e02f84ec8203 0x4044fc867d0466)))) (q (q (q (w 0x384102819302b2 0x1734457806b1b12 0xdc00a83b9093a 0x280c4a787e70736) (w 0x35ec74c89471712 0x2ec6bf80771ac6 0x16041f340778f7a 0x27642d4895b016e)) (q (w 0x64c11d8235131a 0x301c584874101c2 0x1ac1cd8b1113f2 0x2ec74c8947164e) (w 0x315422b8d7f1af6 0x1dc22987f708b2 0x358c02e8d89002a 0x782026c7bd009a))) (q (q (w 0x11e402a82590012 0x2540c540778302 0x258a05bc5ff0302 0x1d2c0ac81730fa2) (w 0x2cc45ef8f7b0bae 0x3a644a789450fce 0xc5c4fc80b7006e 0x12f403b8c5508b2)) (q (w 0x196c21a84110806 0x1fe4187801b0e5a 0x36241cd89b50bfe 0x541dc806b1afe) (w 0x2b0402685b900ba 0x6200dcb11162e 0x9f419d833903c6 0xb242298c5508b2))))))) (q (q (q (q (q (q (w 0x26342d487b708f2 0x9643fc89d90986 0xd0c14b401980ba 0x127a05dc5e9184e) (w 0x3a45ff86bf04de 0x31ec43880fb1146 0x92c29c85630a42 0x10d425e8fbf1846)) (q (w 0x314400c807f0176 0x206c4308b3117be 0x3b044a78945129a 0x2c5c588801b07de) (w 0xe6c34487871582 0x540358d7f1b12 0x38b200cc04d0b72 0x2c743bb85b3029e))) (q (q (w 0x663de80188037 0x6400a80cf09c1 0xde200ac7bd1b12 0x16740078677022a) (w 0x96423d84790592 0x546c4839b050a 0x47200cc49d00ba 0x11e4208837d0912)) (q (w 0x1f9c01b805d08ea 0x35ec74c894f1b0e 0x127461380191afe 0x358c1cd8d890a32) (w 0x2764098816c809b 0xc147a489f90cae 0x56460d800f0b3a 0x361c026843901ea)))) (q (q (q (w 0x223401b8b170faa 0x6474c894f0fce 0xe6c28c849d184e 0x1366bf8d7b1ac6) (w 0xe1c19c85a901f9 0x3cd416d80dd014e 0x231439681c71aa6 0x64026818f18da)) (q (w 0x362402e849d184e 0x661cd8d630a32 0xddc026c7811541 0x11e42088d870872) (w 0x146412c847b016e 0x2ec21a830f0cb6 0x3a035c39b1b12 0x38a206ec3110cfe))) (q (q (w 0x1541b4872900d2 0x3a60c0803708f2 0x123c3ba873d0d6d 0x2c2413889550f1a) (w 0x3a462a83170f02 0x2a14496872d0822 0x3744fc8f6b0002 0x21843f38b271662)) (q (w 0x3a644a78947128a 0x10d403580370dfe 0xc3c05d8b870cb6 0x1b0c6bf85190032) (w 0x36246b1805d002a 0xe400740018736 0x200ccc271a9e 0xc7c58440018f7a))))) (q (q (q (q (w 0x1a425b83211062 0xa4c0ac80a90bce 0x106407a867d074e 0x11dc73e843913f2) (w 0x1044133888d18a2 0x2824129894f129a 0x35fc02e839b1446 0x35ec070849d07de)) (q (w 0x541428001034e 0xe61c88d8904b2 0x171c11784f30b19 0x263472d862d0c4e) (w 0x2f5473e84c313f2 0x21dc43f8b371032 0x15c420889d910be 0x1746c4839b08ee))) (q (q (w 0x69c07083ef1afe 0x16a413c406b8002 0x8ec11a898d13b2 0xd417a40e99222) (w 0x1d0401ac6c1095e 0x3a44fc83a70502 0x3c156867700d6 0xe4550823d1196)) (q (w 0x35ec000805d0736 0x96400a8285093a 0x24c16940399b12 0x2a14158872d08f2) (w 0x54142805d0072 0x27e201ccd8904b2 0x361c2bd885f0702 0x1f9c6bd805d1b12)))) (q (q (q (w 0x401c8e99129e 0x18b4043406b9afe 0x36c6e78e5b0822 0x4044fc867d0466) (w 0x69c0708b171582 0xcb43b5409382b2 0x27e43fb87410476 0x24c22c845318aa)) (q (w 0x157c0358db908a2 0x253c4a3881b0fce 0x3a640c987031196 0x38401c86ff069a) (w 0x36241cd849d1af6 0x35fc0d3805d002a 0x325a01cc00107de 0x1ed413581391daa))) (q (q (w 0xe6c34480671446 0x543618d8908ce 0xe42dc83ef1afe 0x134033c001086a) (w 0x13601c839b0176 0x48c4fc82351dc9 0x18c03489d910f2 0xac415c87f905a6)) (q (w 0xa1412c804d150a 0xfbc02e80151b12 0x2d94380404d8002 0x2a1421a805d1b12) (w 0xe400080bb00ce 0x35fc02686ff0736 0xad406a836680c7 0x116402e85710ea6)))))) (q (q (q (q (q (w 0x19b402582e280bb 0x2b0402e89d90246 0x253c3f380bb162e 0x994171404b950a) (w 0x218403189f90096 0x3a6405d894f00ce 0xe402686ff00fe 0x35fc00a8d890736)) (q (w 0x63de800107de 0x96423d82ad06e5 0x362400a80cf0073 0xe62025c7bd0002) (w 0x35ec7708f7104da 0x10d466980bb0eea 0x2c5c7b58163089a 0x2c2406784e11b0e))) (q (q (w 0x251c593894f111a 0x12c01b86ff0f16 0x40018d630736 0xf72026cd7f1b12) (w 0x6442c181530c5a 0xd246bd82d5143e 0x251c5848ac100fe 0x1bfc3c5894d18a2)) (q (w 0x358c1cd804b006e 0xc5c6bf80010006 0x33c6c489f9074e 0x5c41358ec480c7) (w 0x1a2421c8063086a 0x1fc00a86c308ce 0xdc37f878b128a 0xc6b1839b0096)))) (q (q (q (w 0x18e6bf8d890002 0x6445d382731575 0x287c0a585c305d2 0x1fc37f812505aa) (w 0x19e5c48b09162e 0x5ac0b8826b0055 0x1b0c2338689086a 0x1bfc1cd8037002a)) (q (w 0x358c6bf804b00fe 0x566c480010006 0x19c031842908ed 0x206c4a38d7b009a) (w 0x1e2c4a68c51129e 0x13846c380150176 0x12c01b86ff019e 0x40018d630736))) (q (q (w 0x41658d7f1b12 0x7946ac89d88057 0xdcc4c681a908aa 0xac1be838f0fee) (w 0x361c00a80bb1af6 0x1bfc1cd803709c2 0x358c6bf804b00fe 0x33c6c480010006)) (q (w 0x17ec65f40018f7a 0x1a8c2ab800e802b 0xae2f78b4d01da 0x54076857d001d) (w 0xac24e85fb0586 0x21412c87691c7a 0x41cd85a31b12 0x2c446ba8b088097))))) (q (q (q (q (w 0x15cc38b87bd02f6 0x1a8c0078551169e 0x159c5a6802b01da 0x168c24e8d7b0bde) (w 0x138c1cd80571b0e 0x1360258d890002 0x5ec5888f4d1611 0x15b438587bd13b2)) (q (w 0x3b406e800f0afa 0xb0c00a8edb0f02 0x361c025804d0bf6 0x36241cd85a300ae) (w 0x27e200ac00109c6 0x159c0e4404d9222 0x15c6c383e5093a 0x358c00084e30736))) (q (q (w 0x12c6c480150006 0x1a9c3fd80a280af 0x79c26881270196 0x12c02b870b078e) (w 0xe6c24e85a30bde 0x362400a80030002 0x3742be86868097 0x2e1c35080ed0ada)) (q (w 0x133c3de80bc80af 0xe6c00080150096 0xcc419b82f48003 0xabc0cd83d0802b) (w 0x34009808c8097 0x8fc4da400d802e 0x27c17a401393f2 0x89468640178452)))) (q (q (q (w 0xd2c05a406388f2 0x19e04280a10c12 0x3a035c2a71351 0x354c02a40938b3a) (w 0x2861c88e5280ab 0x3372051c14d05d9 0xec36040b5883a 0xee3a082810106)) (q (w 0x412041c3e70a9d 0x370c61c40bd801a 0x1e0458340cf84e2 0x3a6253823881ab) (w 0x24e0be8e390126 0x2bd2076c7c70c49 0x3b411140f5837a 0x4063be8f9681f7))) (q (q (w 0x41654886391539 0xd3431c80f51351 0x4143bd80890546 0x3d607d81010b72) (w 0x2212080c1051519 0x29e41ec8e7d0516 0x328c27c813c820b 0xa6c43b887d166e)) (q (w 0x56c4968322822b 0xba40d885c304ee 0x22e440d8b89164e 0x263403d8da51182) (w 0x1bbc0268a85144e 0x2c2416a801313f2 0x3844da8ac11622 0x132c31b863914c6)))))))) (q (q (q (q (q (q (q (w 0x1360068089007a 0x414070c00d0ff1 0x19144e68a6313da 0x26a457b854915ea) (w 0x2243bd8f97009a 0x1df407a85f50202 0x136006803d01f6 0x36f207ac4210951)) (q (w 0x7d41d54105844a 0x1134442821f1782 0x48c1c88e7d02c6 0x1360268306823b) (w 0x3d5a092c57f1da5 0x2b8a08dc0690236 0x275c09cc6450176 0x25d209ec04d1636))) (q (q (w 0x27dc0a5cf0b0542 0x2b8c0708a83033a 0x396c05d85931316 0x26cc316813d0d3e) (w 0x53607d8a9b009a 0x2d9c3dd844f009d 0x2f7c4b084df11c2 0x14ec13a88110726)) (q (w 0x48c3c889c50372 0xbda027c2350846 0xfec40984df164e 0x2fb467b85e482a7) (w 0x2c4c08e804e82af 0x18d429b865b157a 0x262c33e89f7046a 0x2b8c2f486a71eae)))) (q (q (q (w 0x18b458d89d70c8a 0x2c3c37789b309c6 0x5340b3823d160e 0x13e07d8a9b009a) (w 0x56416681530361 0x5dc62a846908e6 0x3435285370e8e 0xa4c21c83cc82a7)) (q (w 0x2f7c4b088e10f76 0x1e440a981b11022 0xf64541815702b2 0x2af458786ef009e) (w 0x8f4583865b04b2 0x8d431a812302ce 0x3d5c0a6867d13ee 0x191457185e90d4e))) (q (q (w 0x3ec54d8b1b13ae 0x26cc271804d0c5a 0x341588d68809f 0x2a0c1ec811c82a7) (w 0xa143b5874302a6 0x26cc4eb8235009e 0x196c07d8a9b04b2 0x59c2ce867d13ee)) (q (w 0x2cfa027c04d029a 0x4ac24888850f4e 0x2a0c57183d91cfa 0x2c1c02780e10176) (w 0x19f40b389f7047a 0x2a6c58d89b3029a 0x2282027c04d01f6 0x34531411d8c5a))))) (q (q (q (q (w 0x15ec3fc8a82829b 0x2ec571814d13ee 0x4f40068ad31366 0x2a6c08e8ad3009e) (w 0x3152027c04d01f6 0x476006866103e2 0x5f407489fb001d 0x18b4026804f0be2)) (q (w 0xc1c09c8b1a809b 0x662f98018809f 0x134183804f13ae 0x143be8100809f) (w 0x24c07d804d009e 0x136316804d009e 0x2cdc6fb802d18e5 0x112c2d8841f1782))) (q (q (w 0x30844098811088e 0x39140d9856b178a 0xf641c881230492 0x13e0068794805b) (w 0x56c10a827b01e1 0x73c03c80ab035e 0x13b436e8dae8127 0x157c21c8b3a81d3)) (q (w 0x2a0c1c8816308ea 0x21a078c9b305a2 0x157c40980f10822 0x4ac1688a8302c6) (w 0x19f452b40f19366 0x4f600683148273 0xeea0a9c00d074d 0x341b94157801a)))) (q (q (q (w 0x5b600684e082c3 0x68a0b8c00d0e59 0x341ea4173801a 0x5ee00687b682ef) (w 0x20ea0bec00d0fed 0x3462a418b801a 0x64e0068b828323 0xd720cdc00d06ad)) (q (w 0x3404d419d801a 0x68e0068d588137 0xb3a0d4c00d08b5 0x3406141b3801a) (w 0x18e00680628187 0xe20e3c00d0ae1 0x340714039801a 0x72600682f881c7))) (q (q (w 0x16ea006c00d058d 0x16a40fc407980f2 0x2b0c2618b071316 0x1eac39b80bb15c6) (w 0x2064211804d0f22 0x1f9c4af887f17aa 0x2a6c58d8391081e 0x7864d983d9060e)) (q (w 0x52e33e85930295 0xe940a98755038d 0x52c34f831f0ed2 0x52e33e825904fa) (w 0x16472d81df1c01 0x2a42f383a512ea 0xa141498159044e 0x10e458783bf0782)))))) (q (q (q (q (q (w 0x1e9413384770886 0x354442f8c730822 0x237c46d888d0fce 0x52c58384910b8e) (w 0x2c6c026867d1e16 0x4ac1ec839104b2 0x7844eb80bb15c6 0x26cc1838a9b15a6)) (q (w 0x2124248808080b3 0x2e2417e81210b8e 0x221459d81ff1782 0x27dc73e8163089a) (w 0xe4455e804d00b2 0x2ec571812b07b2 0x1664d9830715a6 0x20614282b11e7d))) (q (q (w 0x256a054c0bb060d 0xcec02980fd06ca 0x11e422c81910672 0x130a029c5a902f6) (w 0x2a457180871026 0x26cc0918ad3009a 0x2c6c07089d70846 0x16454180531316)) (q (w 0x3f61838a9b04b2 0xebc2e382210f55 0x1ddc5e08b891682 0x4860d88c811026) (w 0xec3a083330069 0x9f4090815908d2 0x31ea01dc259047a 0x2bc0ad8c75004a)))) (q (q (q (w 0x85c10c80ab015a 0x7ec1008287039e 0x206c41789610362 0x2c1c56188df11aa) (w 0x27dc0548ae30076 0x1343c880fd03ee 0x48c5698abd1626 0x9147ab8b1b0846)) (q (w 0x275c12c80531316 0x2a6c02c8a8301c2 0x38f2012c9b3060e 0x168c12c80850056) (w 0x961838a9b004a 0x26417a803f1cb1 0x2c3a01dc085011a 0x1cdc2d4838f04b6))) (q (q (w 0x103c605898b022a 0x5344eb87910a76 0x6f40788b0713ee 0x2a0c1c880a915c6) (w 0x2c6c55e8b13009a 0x1fc16883071536 0x24a01fc9b3004a 0x1f940fd820101ca)) (q (w 0x21f443f87ff1032 0x1fc1388029178e 0x145202cc4230246 0x4f400780e90666) (w 0x100c205862700be 0x1a7c069822f0466 0xe3c33e8459009e 0x8d44c589f70b52))))) (q (q (q (q (w 0x157c2a584c302b2 0x7b421180871026 0xc1c54d8b1b009a 0x2c1c095803f05a2) (w 0x2b4c0548ae3037a 0xfa027c0251366 0x13c4eb8ad301c2 0xac2b9403f9536)) (q (w 0x2a6c0f38b4d0b46 0x13e01f8717060e 0x1a9426f80270669 0x1a8a013cc390de2) (w 0x2c3c2688dcb0196 0x1eac39d8739004e 0x2af4589804d0f22 0x168c2f784cf09c6))) (q (q (w 0x2c1c58d89d70846 0x80414381cf039a 0x35443f2895f03f6 0x21f443f87e717be) (w 0x2c1c1388bc710ee 0x275c2118235009e 0x941688b1b009a 0x2b8c095856713ee)) (q (w 0x26cc183803f099e 0x96183803f0a66 0x2b8c2a580871025 0x13e268821a807f) (w 0x1032012c2230049 0x51423d405f8216 0x24e12c8479118a 0x11343d9805f13ed)))) (q (q (q (w 0x21dc59b8bdf051e 0x24c01b86f70912 0x275c2118ad31506 0x2c6c58780bb15c6) (w 0x17e54d8025060e 0x4e404cc01113ed 0x2a601285f30772 0x6241828a4b0611)) (q (w 0x1532055c5f30cfa 0x1d1c00787bb0cb6 0xa4c0ac86e31836 0x27dc22683bf0782) (w 0x258438187910156 0x7f443b8b07166e 0xe4404980370912 0x2b8c0548a8300be))) (q (q (w 0x2c6c61380bb0846 0x9454d83070be6 0x17e1118ad313ae 0x7440e781cd004d) (w 0x22b40fd82010652 0x125c5ef8d510fca 0x33c43b887d10fe 0x9e13881310762)) (q (w 0x8dc0c78c131315 0x2c1c4dc80271506 0x2c6c12680370846 0x309c4fb897500ce) (w 0x2af402685670376 0x4c401285f71626 0x17c18384cf15c6 0x2f0a013cb0f13ae))))))) (q (q (q (q (q (q (w 0x9c12f80c5078e 0x17c2fb83070b46 0x54c23a4027804a 0x24e04c8ae280bf) (w 0xc1a04cc14d1535 0x6601280270032 0x17a003c0070059 0x171a012c15703e2)) (q (w 0xa6c17040279866 0xcba016c7e7111a 0x18a02fcad90862 0x249428240a9823a) (w 0xb6016829b11be 0x1612055c08718bd 0x28415d814f02ba 0xb408a851f0e96))) (q (q (w 0x1fc1f583910536 0xf4781402d8256 0x53400389d8815b 0x2b94292817913f2) (w 0xf6437786a50efa 0x2a744da8b09162e 0x29bc1c885cd15aa 0x1efc3bd80ad0772)) (q (w 0x1a3a003c019009a 0x354447f8443030a 0x4c6ec88db1712 0x2b940958bf5065e) (w 0x26d43be8a851612 0x1cc54e81ad04b2 0x1dec00387bf008a 0x982003c04d0032)))) (q (q (q (w 0x99c39b82d31c0e 0x236c6a889510886 0x2b6402f86ef0922 0x1df42f88af515ee) (w 0xf412c82a30112 0x135c3c74013835a 0x17343bd80070026 0x1e00c81ad009a)) (q (w 0x4e16982bf05e9 0x17e58081bd15b9 0x91a039c03d0162 0x1efc1a640ad87ae) (w 0x1c3be877b0112 0x8457a40af8032 0x2c0c0168ada8043 0x840568a6f00c2))) (q (q (w 0x8604480730772 0xb657a81bd15b1 0xa44c1836900a5 0x272411a842300b2) (w 0x4e407089e906de 0xfac5518adb14ea 0x1734457808900fe 0x108c05540298be2)) (q (w 0x3844f785cb046a 0x6f45588a7b0272 0xb42f880610052 0x2241f5807f0042) (w 0x8638a877d0dd6 0x7f44cd80e1131d 0x269401b8061003a 0x1cc01089a91356))))) (q (q (q (q (w 0x8604487150efa 0x2243bd8d1d0059 0x34744d440298efa 0x13405780210052) (w 0x16f2010c0070032 0x64010877b0efa 0x3b400c4007800e 0x1efc0224007800e)) (q (w 0x1c27180190043 0xb667c8a908053 0x1c27180890052 0x1e00c80ed0032) (w 0x37a2014c5f90545 0x1e3a026c7c7000a 0x74536818f0d02 0x2a54546877b1526))) (q (q (w 0x142fc803d1516 0xa4026877d0c4a 0x742718020803b 0x1401640218f8e) (w 0x1c00e80210c4a 0x6a403140078032 0x9140d84019804a 0x1b200ec98b1eae)) (q (w 0x1ddc68d40218246 0x1ff419540259022 0x204c4088bc103e6 0x3afa014c3d9036a) (w 0x25d2026c5230b26 0x1662ce86bd0ca2 0x3d5c00e802501ad 0x48c0038ad315e2)))) (q (q (q (w 0x1b61c78052804b 0x7dc02089b3004a 0x34841de40259506 0xbc443b87b30f6a) (w 0xe440918423081e 0x1af472d407387b2 0x38c2055cf570236 0x1a94377888d1eee)) (q (w 0x8f416e8b0711d6 0x12f434f8ebf0cb6 0x26cc30780e715fa 0x1640038af115a6) (w 0x1cc4eb8655009a 0x2bf456984bd1366 0x940038af101ce 0x2c6c54d80e715fa))) (q (q (w 0x16a43b54025961e 0x1d43da8f0680b3 0x103c06b82f110ee 0x1ce1ec83910846) (w 0x1d4c7ad8439038d 0xa4c40886e5166e 0xa428f81b5096e 0x1cc4eb86550156)) (q (w 0x1b0c5698259050a 0xe440038af11636 0xa64d98a8307b2 0x35c039c14d13ad) (w 0xf641c88ad300fe 0x1ca03ac9b31506 0x1d401489b30246 0x9c406a40299636)))))) (q (q (q (q (q (w 0x2f0458d89b3178e 0x3bc0c140759026 0xe3c0be819d009a 0x176003805d0caa) (w 0x275c09180750369 0x7dc107807f00ba 0x2ecc57e802908b2 0x26cc5698a9b004a)) (q (w 0x2a0c1ec81d2804b 0x4ac54d8b13157a 0xa60038af11366 0x1444d9812b09d1) (w 0x2c8a03ac00715e2 0x2e2459885c11b26 0x83c2af88131022 0xa422c807515fa))) (q (q (w 0x94571812b0b5a 0x1c5698a9b15e2 0x8ac0c140259366 0x11641c7817d03ba) (w 0x9a45ef8afa8053 0x2714408877504de 0x1fc12284c30a76 0x1d621181230dee)) (q (w 0x373c39384030105 0x396c35e8781071e 0x1d44c580d3155a 0x26cc5898abd13ae) (w 0x2bc458784bd1636 0x130203acad3000e 0x7c00d40839e16 0x243c3f38b3117be)))) (q (q (q (w 0x15cc39b86b71232 0x2c1c39386a504e2 0x1af429b859d0f02 0x195402680830cb6) (w 0x2c3c25e86f700ea 0x2b4c5788b13157a 0x130a00dc9b3000e 0x72c31682451052)) (q (w 0x34c115869f1316 0x26cc09185930cfe 0x8cc0ec86bc803f 0x117c58380db0e06) (w 0x271413382711f16 0x26cc091898b048a 0x12e41a2404d8846 0x12546e288530a02))) (q (q (w 0x328c64884e51ede 0x9c437e8bc710fa 0x1af429b8781160e 0x2ab402680df1cb6) (w 0x1744eb8423003e 0x83c03f801b0d86 0x2ecc57e81f71636 0x5a40ac8ad3157a)) (q (w 0x5ac541845902be 0x1c57889b3004a 0x18e4630401b9536 0x12f402889b30256) (w 0x1b5a00fc00715e2 0x1dd448e87e701a2 0x40c434808711be 0x16b409584230c8a))))) (q (q (q (q (w 0x3ac4351404d80a2 0x1344eb83a50106 0x7dc242820f0dee 0x2c3c25e801f15fa) (w 0x5645698b13157a 0x5ac541845902d2 0x2a6c57889b3004a 0x1c00d861315c6)) (q (w 0x262c1c78058803f 0x3cc01f8737048a 0x26cc09584230c8a 0x2bc457180510b5a) (w 0x71a01fc2d1000e 0x2bf401f89d70052 0x2c1c3818db909d6 0x2b8c00f8097037a))) (q (q (w 0x5ac54184590036 0x2bc4569802502b2 0x6e54d89b3000e 0x15a00fc55b00a1) (w 0x962d187810bf6 0x21dc6be8b3119e1 0x10442c8885f074a 0x9640b58477038e)) (q (w 0xe441ec8a6513ae 0x2bc4042802515c6 0xa658d89b3000e 0x3d6c3528ce31109) (w 0x16b401484390356 0x2af4042802515c6 0x2a0c4d98af11626 0x275a014cb1b000e)))) (q (q (q (w 0x22140a68bc1081e 0x2bf458d80291416 0x6c54d8b0f1766 0x2a0c0b583d90722) (w 0xa60038af11366 0x945718a6500e5 0x372c58d8bb315fa 0x2a0c1c883d90052)) (q (w 0x2a6c4d9800715e2 0x2ab2012c01b09c6 0xa673385fb1bfe 0xfe1c783ff1315) (w 0xb7c40d8b07094a 0x3cc21188df0e6e 0x2c6c5898abd0206 0x1c57885ad0256))) (q (q (w 0x7dc02080579366 0xa45718459041e 0x206c01f8e3c80b3 0x40c07988df0e6e) (w 0x1c57885ad1636 0x3b3c0e3403f9366 0x372c01f804080bb 0xa45718059161e)) (q (w 0x2ecc57e81f7041e 0x6c271802508b2 0xf64626401b9536 0x862118020804b) (w 0x26cc00d802513ed 0x2b4c0038af1097a 0x747bc8810804b 0x38402989d70246))))))))) (q (q (q (q (q (q (q (q (w 0x59458780251506 0x1c578801b13ee 0x2b4c5d98afd1366 0x75a012ca9b04b2) (w 0x24c43a782fb06a2 0x3a9c3dd816f103e 0x1f8c4b681ff1cbe 0x222c4468811106e)) (q (w 0x113473e84b91d8a 0x5941ec8c4d0042 0x292014c6730f22 0x14c16980330ff6) (w 0xa454182b10572 0x96401286c3050a 0x27dc4d9800715e2 0x2ecc57e8b1b0036))) (q (q (w 0xa2012cad31536 0x6c4fb8a830c1e 0x2c6c4d9800715e2 0x3d4a019c02515a6) (w 0x48c11a84230ce6 0x2bc400d89f702ca 0x941688b1b000e 0x38454d40259366)) (q (w 0x9601289d70066 0x1743b587410321 0x357457140338e06 0xf6401089d71db6) (w 0x2bc400d89f702ca 0x2bf458d89b3000e 0x2fa01fc0251766 0x33ac3dd40418b5a)))) (q (q (q (w 0x11cc03484390362 0x12843a28231002a 0x2b8c3c085fb0a2e 0x5943c886730082) (w 0x1cdc0038af11636 0x2143b487471c7a 0x48c12c80250b46 0x2a0c07089d7046a)) (q (w 0x2ecc57e8a9b007e 0x564d9801b13ee 0x1e045e08155160d 0x15c5968ae31026) (w 0x27dc4d9800715e2 0x2ecc57e8b1b0036 0xb4458780251536 0x113c06c403f802a))) (q (q (w 0xaec26f87bb0f4e 0x1f9c4b584c901ea 0x18c447587e31036 0x19cc2ca8f5d0c82) (w 0x16b417981650f22 0x3b6c57180578256 0x54168803f13ae 0x2bc45898abd161e)) (q (w 0x6c4fb89b3000e 0x945d98afd1636 0xb4c19b8290802b 0x2b8c15880810f02) (w 0x108c0208a831ea6 0x59409182350042 0x19cc58d87911366 0x1c578801b13ee))))) (q (q (q (q (w 0x372c12c8e3d0e6e 0x2bf401284e3002a 0x275a010ca9b1766 0x1da43a980210316) (w 0x138c6e585a304b2 0x2ecc57e8a9b002a 0x108c7a94021804a 0xfe0b28123046a)) (q (w 0xcc03481db16b5 0x206c1c781b51c7a 0x2a0c11d88eb1316 0x4ac6ae82d91646) (w 0xfc4eb8edb15c6 0x372c339802105a2 0x9427185a3002a 0x2bc400d89f702ca))) (q (q (w 0x2bf458d89b3000e 0x2ab200aca9b1766 0x88c00a401b8afe 0x7bc30d81d4802b) (w 0x20843ed85b50fd6 0x432010c30117d2 0x9630181811aca 0x22c0e2813f0145)) (q (w 0x2bf404a85ff06da 0xfe28486a28067 0x195404a81491dfe 0xd202ccafd0bfe) (w 0x1abc583823d04fa 0x23543f38b7d075e 0x4c405f8d7911be 0x1e440198ae30b5a)))) (q (q (q (w 0xe440038af11ec2 0x10440338b1b1506 0xb34199833b13ae 0x96423d84790812) (w 0x2a6c5d98afd002a 0x640df8ae28067 0x2a6c033803300b2 0x2bf400a800715e2)) (q (w 0x38746fc40199766 0x62019c3110d46 0x446ca40198446 0x5405b8ae3041e) (w 0x641dc8bb315fa 0x665698b1b076a 0x2ecc57e80670029 0x6c01740198032))) (q (q (w 0xe3c2d486a70092 0x1eec583898b0e8e 0x25b408480a111e2 0x22340968bc1106e) (w 0x2d5455288851116 0x1af44fb8175089a 0xc3c3c884230cb6 0x2c4c55e8b871636)) (q (w 0x6401b800715e2 0x545d98afd0bfe 0xbe341801b93ae 0x25a401f40359506) (w 0xd40e186550292 0x545d98afd0bfe 0xcc0d284b0806b 0xbfc32a85ff170e)))))) (q (q (q (q (q (w 0x2a0c0038035005e 0xce00a8bb315fa 0x275c0df82410131 0x2bf400c803714ca) (w 0x14454183911766 0x1c578803315c6 0x5400883b48067 0x14401983b915a6)) (q (w 0x2a6a01ac00715e2 0xd43e089f704aa 0x2bc42ff8ae300a2 0x2ecc57e8015000e) (w 0x1e04393403f8066 0x6440cd833b0ec6 0xf9c0088ae300ee 0x2bf475a8e1d13ee))) (q (q (w 0x6401f83b91766 0x2b4c019801502e2 0xaf40608d028093 0x1dc571842d0262) (w 0x2b4c00c800715e2 0x540198b0f13ae 0x2ab43498e6c80b3 0xcec0088ae3061e)) (q (w 0x11640c8819b13ee 0x100c024862d00b2 0x2c6c3e08a9b02e2 0xee45d98afd002a) (w 0x46569803f0066 0x25a44d08b59014d 0x6475a8093021a 0x5401983b915a6)))) (q (q (q (w 0x1e32024cbb315fa 0x5645e08b3116a2 0x99479c885910ae 0x9c437e876706d2) (w 0x15dc5978b070462 0x2ab432d86930afa 0x1c578830f170e 0x5c45698019006e)) (q (w 0x2ecc57e80150066 0xd412a89f680b3 0x54024805915c6 0x2c6c2118033007e) (w 0x2b4c00c898b00fa 0xed201acb1b076a 0x2c6c01a803f80da 0xcc5d98afd0022))) (q (q (w 0x384341401193ae 0x152008c0330022 0x11640e2805b021e 0x11bc1464033830e) (w 0x1ab45838717112e 0x39cc43f8bd50b8a 0x16b409883751816 0x1e74571813b0c5a)) (q (w 0x2a6c235801b0d7a 0x6401b83910f82 0x275c2118af10022 0x2ecc57e8b1b0f22) (w 0xed201ac007002a 0x2a0c235867f0066 0x443048b1b006a 0xce5d98afd002a))))) (q (q (q (q (w 0x324012801b1505 0x1f0454d81bb0d0e 0x1824019846b1636 0x2ecc57e80150022) (w 0x11ac57e401b800e 0x9600a80111766 0x18240128d490d79 0x2ecc57e801b0b46)) (q (w 0x355a012c0150022 0x2c3c06285750512 0x25b42ec87bb0d96 0x222c4468e7b0fc6) (w 0x11345aa85ad110a 0x1a1c5418ae302ea 0x2a6c0dd80e11db6 0x27dc339846b0f82))) (q (q (w 0x6c58d8791004a 0x2bf400c8037002a 0x1c57880111766 0x26642ac86bc8037) (w 0x1694304846b0d4e 0x2c6c00883b5013a 0x545d98afd0036 0xbc0bf8ae2804b)) (q (w 0x2a0c01289f7089a 0x2ecc57e8019006e 0xfc4eb800715e2 0x2ecc57e801b1636) (w 0xe3c09283a48033 0x1f0454d846b0f3a 0x6c58d8011013a 0x6400a8bb315fa)))) (q (q (q (w 0x2c40b58a7c8023 0x1fc47c4015807a 0x1454b401987d6 0x1454e401b935e) (w 0x145494025936a 0x14546402f9356 0x1840084033934a 0x2e00589a6806b)) (q (w 0x4ba01fc60704c5 0x1454540498ef6 0x1df400840059346 0x1660958c6080ab) (w 0x16e0088007181d 0x21e40b983030025 0x2cdc73e89eb00bb 0xf41dc885f10ee))) (q (q (w 0x445478259035a 0x29dc4ff805b000e 0x1860038a8f04b2 0x191403d8185004d) (w 0x12443778423020e 0x14c57489cb130a 0x1844030877b0152 0x224151825909c6)) (q (w 0xf457581a7151e 0x4ac2dc800715e6 0x1f0400881ad00b6 0x222013c00715e6) (w 0x1c0088a8f087e 0x1f04013805b0b72 0xbba013c00715e6 0x1c00881a709c6))))))) (q (q (q (q (q (q (w 0x874008804500b7 0x314c17840458022 0x16c0448c7080c3 0x3d12022c0450022) (w 0x27fc4f48061029a 0x12f412c83d9189a 0x224013803d15ba 0x17f40248a750022)) (q (w 0x4400382a3007e 0xfe00880450826 0x16e09589ff00c1 0x3342ca80630231) (w 0x1744f08cb70ce6 0x184402881ad007a 0x1c2dc81a70546 0x4402d808909c6))) (q (q (w 0x7aa02dc02704b2 0x1a9424886ef00f6 0x27444e78971097a 0x14c53387370082) (w 0x1e4402d80a90ef6 0x9c02881ad007a 0x69c151861104b2 0x22427180070b72)) (q (w 0xa7c01040418022 0x238c24984170842 0x18541928ca9195a 0x14425e8dc71dbe) (w 0xe44324816b0256 0x37fc0d040218b5a 0x8454586070b46 0xf454a8a8713c6)))) (q (q (q (w 0x29944e08a970022 0x9c0288a6d0722 0x29b41d08d5d0742 0x11401f8041004e) (w 0x12f44ac8e788043 0x1a9437788d511b6 0x2a4c6228d091516 0x841dc877b19f2)) (q (w 0x1045438a95008a 0x4ac2d68011007a 0x1832010c027007e 0xfe01080110f8e) (w 0xfa020c7c10041 0x8201ac041006a 0x8601a80270482 0x84008803d06a9))) (q (q (w 0xb0201ac7bf004e 0x29b40b5801f01ee 0xf401a8089152a 0x7e01080270022) (w 0x17f45c380dd084d 0x35c56e89f113a2 0x541c8818d0052 0xfac5858af714fa)) (q (w 0x9c00f835500fe 0x560108011007a 0x196c2c185fd0d41 0x80c5958c9314ea) (w 0x12f437b807f07d6 0x3a014c60f14f2 0x2e1c18880dd1a86 0x158c109400f8bfa))))) (q (q (q (q (w 0x2e245988bdf16ae 0x124c40988110fae 0x4ac12781b911f2 0x5a40e0800f14ea) (w 0xfac003802902be 0x12f437b807f14de 0x843078a7914fe 0x25ea014c011004e)) (q (w 0x8d411d89bf06a6 0x3e2fe800f13c2 0x2d5c6d085870425 0x238c4738b891922) (w 0x95c15b8b1d006b 0x124c02687d7107e 0x93c02b82f302be 0x29d42d6812b0406))) (q (q (w 0x29fc53c8029001e 0x5437b860f097a 0x29bc01083eb06aa 0x7c008803d004e) (w 0x2240168a8a801f 0x3e008801f001e 0x3c00ac0ed0021 0xf2c22c85d0801f)) (q (w 0x19943318b2b02b2 0x1fc4198293097a 0x246c4db401f87d6 0x94412480e112e2) (w 0x443bd8ddf003e 0x841f58665001e 0x1dec02f401f804e 0xa60108011007a)))) (q (q (q (w 0x7c546810100b1 0x1540138029097a 0x2a3200fc7c70d12 0x224013805509d6) (w 0x7e3e38011003e 0x137c290872f1c49 0xaec07a8fbf0ac6 0x20445e08b3117be)) (q (w 0xfac00c81b91026 0x6625e86f700fe 0x13458e803504ad 0x59425e86f7056e) (w 0x1f7c00c87d7107e 0x16b41f582f30926 0x93c246820302be 0x1dec58140198256))) (q (q (w 0xb423f8018805b 0x12409580b3049e 0xfac00884e30052 0x7c27a800f0042) (w 0x3e02a8007004e 0x11c16f8d490169 0x4ac303877b1526 0x2a34548871f0b46)) (q (w 0x2a2c0118a95150e 0xfac01e800f0112 0x7c27a80110042 0x5402a8007004e) (w 0x443df8024801f 0xca00ac7c7001e 0x4400a80550c4a 0x1dec0084019801e)))))) (q (q (q (q (q (w 0xee402e8f64803f 0x266c0cb83ce8043 0x26ac02181590042 0x2c4ce8259003e) (w 0xbac4d681ad0032 0xf4003801500d6 0x64120800f0022 0x86003800f0016)) (q (w 0x243c48b829d026d 0x190408f813305ce 0x12441388c070d4a 0x7c0178ba50166) (w 0x4400d80b10dee 0xdc005801900a2 0x3c00a806b0042 0x9040054015800e))) (q (q (w 0x6400a8007001e 0x5404486b0802b 0x2c00c80510022 0x1200dc007001e) (w 0x6c00a800f19aa 0x6402887c10022 0x4003800f0016 0x1e12c8768800b)) (q (w 0x51c1e782a908c5 0x14277400b9286 0x4600282ca801f 0x9fa00ac0011535) (w 0x141524019800a 0x7e00282c48037 0xc6a010c0050791 0x141ac4023800a)))) (q (q (q (w 0x9e002838c804b 0xeda014c00502c1 0x140b6402d800a 0xce0028176805f) (w 0xe7201ac005080d 0x140a0403f800a 0x10e002819e8083 0x6ca022c00502a1)) (q (w 0x140614047800a 0xe00280028093 0x842026c0050505 0x1401c4051800a) (w 0x1600281c88073 0xb4a022c0450119 0x964003801306be 0x373c0248e5a8027))) (q (q (w 0x113460a40498b52 0x1d1c2d48f0c80ab 0x25ac2d587bb1316 0x3d7476287e31022) (w 0x5ac1f0844d0ce6 0x1662a48b1a80af 0x26ca02dc00f15c5 0x3c587405d801e)) (q (w 0x23400c819280bf 0x12c0cc8035079e 0x23c15580708033 0x1347d2808c806b) (w 0x1c9a028c04b00a2 0xacc03840618ea2 0x3ac7424063811e 0x106020804480cf))))) (q (q (q (q (w 0x18c01a80310a21 0x964004808f09a6 0x192004c011010a 0x243b5804d06ca) (w 0x27c2d380170ed2 0x4d200bc259010a 0x1f0401f4031801e 0xf8414d8dd4806b)) (q (w 0x40078b06808b 0x407d40638022 0x168c042800680cb 0x6e00d8294800f) (w 0x1ae001800f1535 0x176032800100ba 0x38c0268023003d 0x8e020803b011a))) (q (q (w 0x10401181950015 0x1c2c027809a8047 0x8a036c5a30bde 0x8e01885ef0096) (w 0x964021825d0315 0x9e000802680e3 0x196c58782d7018d 0x395429b84b709a2)) (q (w 0x262c1ad87451d4a 0x5c00d8e3d0e8e 0x29bc12c8085000e 0x168c2f78b130772) (w 0x2b8c29989d70c8a 0x159c4fb844d099e 0x256a039c0110062 0x1e43a3898b0056)))) (q (q (q (w 0x222c490881916ba 0x8242d183131112 0x69c2678ae30a66 0xae2b389f702c6) (w 0x196c4c58cb3018d 0x1d629b86a7035e 0x37ac0658069119e 0x17c6e584d1024e)) (q (w 0x58c22680730056 0x8244fb8645046a 0x2a6c299856713ae 0x17bc2d18ae30f82) (w 0x69c01884e3099e 0x4458983b914de 0x82432280548057 0x27dc4eb802115c6))) (q (q (w 0x1560d3804700e2 0x13f43bb856100cd 0x2e2459b8c91069e 0xa644098811102e) (w 0x37540db8045126a 0x116248816300fe 0x2cdc7428777069d 0x6d440988111712)) (q (w 0x2e40b3406782c6 0x10c2d4869f041a 0x256c030876a80ef 0x3d8403b83a506b6) (w 0xc42d480431b9e 0x44c1048011071e 0x11411d898b00ce 0x69c4fb802115c6)))))))) (q (q (q (q (w 0x2a6c02a807f0772 0x9c0158ad300ca 0xae000806300ba 0x1165c48b93127d) (w 0xaa02ac0430345 0x40328a9b008e 0x2c046402b801e 0x2e02580411a0e)) (q (w 0x14003810507cd 0x1e018806d169a 0x1863e0802f1535 0xac01380011506) (w 0x1bf4569402b801e 0xed4033c0710a66 0xac03180270062 0x90c063406d8002))) (q (q (w 0x14dc2a9865b1cb2 0x824322898b0d32 0x2b8c00b835b0e8a 0x133c2f785a31c7a) (w 0x8d455e8b13034e 0x96401889d713ee 0xe402f40178022 0x5c01ccad30dde)) (q (w 0x58c37582590036 0x2a0c3e08a9b089a 0x191403a401793ee 0x32c03488cf0412) (w 0x49c5a78ae3096a 0x17bc2d1804f09a2 0x1bc4569805f099e 0x58c22680170dfa)))) (w 0x1bac0d380311506 0x27dc11a8abd1626 0x5e030801113ae 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,121),(1,1581209),(2,106115557154856),(3,968384433756758056),(4,64987585160632807355113512),(5,5030569953957698540145364670808104),(6,8560140531147260330024),(7,249),(8,229),(9,70126183976777236107001896),(10,16644571200),(11,41210428978633382302530813047465246745),(12,968374535870193704),(13,869294795453210782),(14,5679688767733557450794167292837908),(15,12617810068),(16,213),(17,64987179260195693753770024),(18,12684927125),(19,124),(20,12953559214),(21,118204480012344),(22,12617588869),(23,1581239),(24,224),(25,12953567377),(26,532504),(27,15099961385),(28,74960780382997198479859752),(29,68010047252083025527226408),(30,2040039),(31,1015832),(32,10537312390),(33,12953559197),(34,567611759361752436411442920244896973660166),(35,1581215),(36,8302034738402198544529),(37,118209782013992),(38,11074052136),(40,968380035039010856),(41,1013416031312806033),(42,106115624067229),(43,2765608224042752089042427345579509082380034073),(44,8322482272),(45,14228062292),(46,24),(49,100),(50,65),(51,614086269495871171983949242469),(53,10268639296),(54,1117010915624665144),(55,999917878961758355),(56,12953296936),(57,2765585080854117485299805080381931089672978452),(72,8301989679861305368600),(94,100616857968790),(112,12953510045),(124,36875853451928594498764819),(127,1013416028762390664),(129,1531271707766267929),(139,227807264501285298820341743633),(161,2109586025132282222282367259844616),(169,106115691282591),(209,869299194304913565),(260,9150287705672744869909),(261,11879686184),(273,16643981377),(300,12953460776),(344,127005875298344),(370,262474421489161483201370275844),(378,1044931881580167208),(419,9150598488138068787264),(429,130307430523052),(447,9150598488138068492316),(460,6287809439160762819127105703559172),(466,9150598491985956544632),(474,136352327770232),(512,1071984269965263020),(542,16644751446),(612,84627943571740693652226053),(615,123709488275657),(620,6287975336424432441283394563915780),(634,14363033724),(675,126034354081518715711144013),(694,1071984269965525196),(785,250090185208498719256916205588),(833,16644571256),(930,130307430383788),(939,131407076188334),(1037,3547417),(1094,3547447),(1123,7221379655909367276171702131302441),(1377,102762421323924269040902169),(1425,1540282755446382614),(1476,3416405),(1565,3210102794784923238431),(1660,16711950537),(1674,3210116305582194663449),(1675,3210116305583805448223),(1736,3468402264857574031380),(1765,128108607766600),(1789,12544240884268098854917),(1821,3394592769461463490580),(1822,1062977070509400240),(1834,1013431976714756297),(1874,586853704731496090487578239174),(1882,9150598491436871835768),(1890,124825059254943575884357657),(1925,123709957972125),(1982,31435871731111196889522201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2677558 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1b400b80470769 0x18c013800100ba 0x2bc200bc00f0056 0x5e00b8001001e) (w 0xfc54e83f500b1 0x1f0401b80710d12 0xdc03880150062 0x1ac4d940158062)) (q (w 0xae01a8001004f 0x11ec07f83610051 0x740d8803300d2 0x2b4c56188df1036) (w 0x16c104864500e6 0x2a6c12c8b1b0042 0xdc54183df02c6 0x275c11a81a70062))) (q (q (w 0x1a0a00ac9f7002a 0xac0008015005e 0x1a0a00ac01700c6 0x10f400a80470002) (w 0xd40134015801e 0x2c3c158800c803b 0x2b4c02686ef003e 0x12c011800b0082)) (q (w 0x2a6c1ef8a830032 0x1bac018803700ce 0x11cc01281108017 0x4c186836303d2) (w 0x149c26887570bba 0xd6c3a28ea51caa 0x168c004803b1c7a 0x6c20084cf0bde)))) (q (q (q (w 0x44018803704b2 0x2a0c1ef8a9b0072 0x2c3758031006e 0xbd401680a48013) (w 0x144002800700a6 0x24025868304b2 0x69c3758031006e 0x17bc037803a800b)) (q (w 0x2c3c10586ef15a6 0x6641e882b1017a 0x2a6c1ef8a830096 0x74002867d008e) (w 0x5c01b80630002 0x1600780150062 0x33e457586ef158d 0x54002843d007a))) (q (q (w 0x2b8a002c03100c6 0x27dc003cd150042 0x2a6c038804713ae 0x14015800100ca) (w 0x10e426c81528013 0x4111400b8092 0x2c3c4638dca801b 0xa6c3ba88d5121e)) (q (w 0x15c61d8d171d8a 0x11340108ae30b5a 0x1403189f70ce6 0x1e44541802b0012) (w 0xc40068a9b1636 0x54c0d140138002 0x13244468399062e 0x3b14591881111d6))))) (q (q (q (q (w 0x56021816b1626 0x2e242a38dfb05c9 0xa6c07c83c5110a 0x5ac35286f11efa) (w 0x1d442b640178b5a 0xe9400b8b0f0e16 0x19ac34f8f0b0c5a 0x2400280150cb6)) (q (w 0x1e44541802b1626 0x18c0068a9b1636 0x40108ae30026 0x4600880310b46) (w 0x12e425f80451109 0x4a40a1862d0732 0x1bf403f84911d6a 0xc5c56986130c46))) (q (q (w 0x15421c81530022 0x2c4c00485cd00c6 0x2c6c541816b034e 0xc40068a9b0026) (w 0x40108ae30b5a 0x2a008c02b000a 0x206c4c5865b0992 0x237c08b8d91111a)) (q (w 0x275c10481030c8a 0x4c0108ae30022 0x5ac0068a9b1636 0x2400280311506) (w 0xac0d380011626 0x38400389d68013 0x27dc01580090d06 0x1a0a003c001000a)))) (q (q (w 0x3c0008007008e 0xc0488026800f 0x38ea004c5cd068e 0x2b8c4fb82090c8a) (w 0x11c1bf80090002 0xd1c27a800300e2 0xdc00285cd0042 0x3c0328031000e)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h59 h63 h64 h80 h92 h120 h122 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z697,Z3984,Z697,Z697⟩,(R u21 Z1456 21),Z2263⟩,⟨⟨Z162,Z3570,Z162,Z162⟩,⟨Z922,Z4060,Z922,Z922⟩,(R u37 (R u1 Z1672 1) 37),Z2421⟩,⟨⟨(R Z405 u80 80),Z3762,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4141,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R Z1844 u44 44),(R Z2670 u56 56)⟩,⟨⟨Z541,Z3906,Z541,Z541⟩,Z1219,(R u101 Z2000 101),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3446,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z748,Z4002,Z748,Z748⟩,Z1518,(R u37 Z2296 37)⟩,⟨⟨Z187,Z3616,Z187,Z187⟩,⟨Z956,Z4080,Z956,Z956⟩,Z1749,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z470,Z3789,Z470,Z470⟩,(R u21 Z1082 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2691 120)⟩,⟨⟨Z562,Z3927,Z562,Z562⟩,Z1296,(R u120 Z2053 120),Z3167⟩⟩,⟨⟨⟨Z88,Z3475,Z88,Z88⟩,⟨Z785,Z4024,Z785,Z785⟩,(R u63 Z1560 63),Z2346⟩,⟨⟨(R Z298 u69 69),Z3660,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z989,(R Z4099 u126 126),Z989,Z989⟩,Z1782,(R Z2590 u113 113)⟩,⟨⟨Z491,Z3841,Z491,Z491⟩,Z1129,(R u37 Z1910 37),(R u120 Z2792 120)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3946,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R Z1364 u59 59),(R (R Z2140 u44 44) u58 58),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3515,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4042,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1601 u127 127),Z2387⟩,⟨⟨Z360,Z3716,Z360,Z360⟩,⟨Z1015,Z4119,Z1015,Z1015⟩,Z1817,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z517,Z3880,Z517,Z517⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z650,Z3965,Z650,Z650⟩,Z1402,(R Z2218 u105 105),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z3988,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u85 Z1475 85),Z2267⟩,⟨⟨Z174,Z3577,Z174,Z174⟩,⟨Z926,Z4066,Z926,Z926⟩,(R u101 (R u65 Z1698 65) 101),Z2435⟩,⟨⟨(R u1 Z420 1),Z3769,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u85 Z1064 85),(R Z4146 u126 126),(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1857,(R u120 Z2678 120)⟩,⟨⟨Z545,Z3913,Z545,Z545⟩,Z1225,Z2020,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z766,Z4008,Z766,Z766⟩,Z1527,(R u101 Z2317 101)⟩,⟨⟨Z247,Z3637,Z247,Z247⟩,⟨Z967,Z4084,Z967,Z967⟩,Z1753,Z2541⟩,⟨⟨Z474,Z3794,Z474,Z474⟩,(R u21 Z1086 21),(R u101 Z1892 101),Z2700⟩,⟨⟨Z567,Z3931,Z567,Z567⟩,(R Z1310 u58 58),(R u120 Z2057 120),Z3178⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z790,Z4028,Z790,Z790⟩,(R u63 Z1569 63),Z2353⟩,⟨⟨Z309,Z3666,Z309,Z309⟩,⟨Z994,Z4105,Z994,Z994⟩,Z1788,Z2604⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,(R u21 Z1140 21),(R u37 Z1915 37),(R u63 Z2823 63)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3950,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1384,Z2161,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨Z894,Z4047,Z894,Z894⟩,Z1620,(R u63 Z2392 63)⟩,⟨⟨Z373,Z3722,Z373,Z373⟩,⟨Z1034,Z4125,Z1034,Z1034⟩,Z1822,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z521,Z3884,Z521,Z521⟩,Z1182,(R u37 Z1970 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z668 u69 69),Z3970,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1406,Z2250,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z730,Z3994,Z730,Z730⟩,Z1500,Z2271⟩,⟨⟨Z178,Z3589,Z178,Z178⟩,⟨Z934,Z4070,Z934,Z934⟩,Z1726,Z2462⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3776,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u85 Z1069 85),(R Z4152 u126 126),(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1867,Z2682⟩,⟨⟨Z550,Z3919,Z550,Z550⟩,(R u57 Z1239 57),(R u120 Z2043 120),(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),(R Z4014 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1538,Z2335⟩,⟨⟨(R Z270 u5 5),Z3645,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z971,Z4088,Z971,Z971⟩,Z1761,Z2551⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,(R u85 Z1106 85),(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z587 u44 44),Z3935,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1314 u58 58),(R u57 Z2074 57),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨⟨Z113,Z3501,Z113,Z113⟩,⟨Z795,Z4034,Z795,Z795⟩,Z1574,Z2362⟩,⟨⟨Z334,Z3694,Z334,Z334⟩,⟨Z1003,Z4109,Z1003,Z1003⟩,Z1799,Z2613⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,(R u21 Z1145 21),(R u101 Z1936 101),(R u120 Z2838 120)⟩,⟨⟨Z622,Z3954,Z622,Z622⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2191 u44 44) u59 59),Z3318⟩⟩,⟨⟨⟨Z151,Z3545,Z151,Z151⟩,⟨Z898,Z4052,Z898,Z898⟩,(R (R Z1653 u80 80) u92 92),Z2400⟩,⟨⟨Z378,Z3737,Z378,Z378⟩,⟨(R Z1039 u92 92),Z4130,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1831,Z2651⟩,⟨⟨Z528,Z3896,Z528,Z528⟩,Z1194,(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨Z678,Z3974,Z678,Z678⟩,Z1411,Z2255,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z737,Z3998,Z737,Z737⟩,Z1511,(R u37 Z2284 37)⟩,⟨⟨Z183,Z3603,Z183,Z183⟩,⟨Z944,Z4074,Z944,Z944⟩,Z1732,(R Z2482 u128 128)⟩,⟨⟨Z463,Z3783,Z463,Z463⟩,⟨(R u21 Z1077 21),(R Z4159 u126 126),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1873 37),(R u120 Z2686 120)⟩,⟨⟨Z557,Z3923,Z557,Z557⟩,(R u57 Z1251 57),Z2048,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z781,Z4020,Z781,Z781⟩,Z1553,Z2341⟩,⟨⟨Z288,Z3653,Z288,Z288⟩,⟨Z982,Z4093,Z982,Z982⟩,Z1770,(R Z2565 u58 58)⟩,⟨⟨Z484,Z3833,Z484,Z484⟩,(R u85 Z1110 85),(R u37 Z1906 37),Z2770⟩,⟨⟨(R Z591 u44 44),Z3942,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1341,Z2117,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3509,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z803,Z4038,Z803,Z803⟩,Z1585,(R Z2380 u126 126)⟩,⟨⟨(R Z348 u69 69),Z3710,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1011,Z4115,Z1011,Z1011⟩,Z1811,(R Z2619 u59 59)⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,(R u85 Z1159 85),(R u101 Z1940 101),(R u120 Z2886 120)⟩,⟨⟨(R Z644 u5 5),(R Z3959 u126 126),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1397,(R Z2196 u59 59),Z3323⟩⟩,⟨⟨⟨Z158,Z3564,Z158,Z158⟩,⟨Z906,Z4056,Z906,Z906⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2412⟩,⟨⟨(R Z401 u80 80),Z3749,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u21 Z1046 21),Z4135,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R Z1840 u44 44),Z2661⟩,⟨⟨Z533,Z3901,Z533,Z533⟩,(R u120 Z1215 120),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z693,(R Z3979 u126 126),Z693,Z693⟩,Z1419,Z2259,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3401,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z703,Z3985,Z703,Z703⟩,(R u21 Z1461 21),Z2264⟩,⟨⟨Z163,Z3572,Z163,Z163⟩,⟨Z923,Z4062,Z923,Z923⟩,(R u37 (R u1 Z1677 1) 37),Z2426⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨(R u85 Z1060 85),Z4142,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1852,(R u120 Z2674 120)⟩,⟨⟨Z542,Z3907,Z542,Z542⟩,(R u120 Z1221 120),Z2011,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3447,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z749,Z4003,Z749,Z749⟩,Z1519,Z2299⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z957,Z4081,Z957,Z957⟩,Z1750,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z471,Z3791,Z471,Z471⟩,(R u21 Z1083 21),(R u101 Z1889 101),(R u120 Z2692 120)⟩,⟨⟨Z563,Z3928,Z563,Z563⟩,Z1299,(R u120 Z2054 120),(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z786,Z4025,Z786,Z786⟩,(R u63 Z1563 63),Z2347⟩,⟨⟨Z300,Z3661,Z300,Z300⟩,⟨Z991,(R Z4100 u126 126),Z991,Z991⟩,Z1783,Z2594⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,(R u21 Z1130 21),(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨⟨(R Z613 u80 80),Z3947,(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z1365 u59 59),(R (R Z2141 u44 44) u58 58),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4043,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1603 u127 127),(R u63 Z2388 63)⟩,⟨⟨Z366,Z3718,Z366,Z366⟩,⟨Z1022,Z4121,Z1022,Z1022⟩,Z1818,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z518,Z3881,Z518,Z518⟩,(R u85 Z1170 85),(R u37 Z1960 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z654,Z3966,Z654,Z654⟩,Z1403,(R (R Z2219 u105 105) u123 123),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),Z3991,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u85 Z1481 85),Z2268⟩,⟨⟨Z175,Z3578,Z175,Z175⟩,⟨Z929,Z4067,Z929,Z929⟩,Z1712,Z2439⟩,⟨⟨Z429,Z3773,Z429,Z429⟩,⟨(R u85 Z1065 85),Z4148,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1862,(R u120 Z2679 120)⟩,⟨⟨Z546,Z3915,Z546,Z546⟩,(R u120 Z1226 120),Z2029,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z4011,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1529,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z258,Z3639,Z258,Z258⟩,⟨Z968,Z4085,Z968,Z968⟩,Z1754,Z2545⟩,⟨⟨Z475,Z3810,Z475,Z475⟩,(R u85 Z1103 85),(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z570,Z3932,Z570,Z570⟩,(R Z1311 u58 58),Z2059,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z792,Z4029,Z792,Z792⟩,(R u63 Z1571 63),Z2354⟩,⟨⟨Z319,Z3668,Z319,Z319⟩,⟨Z997,Z4106,Z997,Z997⟩,Z1791,Z2606⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,(R u21 Z1141 21),(R u101 Z1932 101),(R u63 Z2824 63)⟩,⟨⟨Z618,Z3951,Z618,Z618⟩,(R (R Z1388 u89 89) u92 92),(R Z2165 u105 105),(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z148,Z3524,Z148,Z148⟩,⟨Z895,(R Z4048 u126 126),Z895,Z895⟩,(R u64 Z1626 64),(R u63 Z2394 63)⟩,⟨⟨Z375,Z3724,Z375,Z375⟩,⟨(R Z1036 u92 92),Z4126,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1824,Z2647⟩,⟨⟨Z522,Z3885,Z522,Z522⟩,Z1187,(R u37 Z1971 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z670 u69 69),Z3971,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1408,Z2252,Z3345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z731,Z3995,Z731,Z731⟩,Z1501,Z2273⟩,⟨⟨Z180,Z3598,Z180,Z180⟩,⟨Z936,Z4071,Z936,Z936⟩,Z1727,Z2463⟩,⟨⟨Z459,Z3778,Z459,Z459⟩,⟨(R u85 Z1073 85),Z4156,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1868,Z2683⟩,⟨⟨Z551,Z3920,Z551,Z551⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z775 u80 80),Z4017,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1540,Z2336⟩,⟨⟨(R Z272 u5 5),Z3649,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z972,Z4089,Z972,Z972⟩,Z1762,Z2557⟩,⟨⟨Z479,Z3823,Z479,Z479⟩,(R u85 Z1107 85),(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z588 u44 44),Z3937,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1331,(R u57 Z2076 57),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z796,Z4035,Z796,Z796⟩,Z1580,Z2366⟩,⟨⟨Z335,Z3696,Z335,Z335⟩,⟨Z1005,Z4111,Z1005,Z1005⟩,Z1800,(R Z2615 u59 59)⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,Z1154,(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨⟨(R Z640 u5 5),Z3955,(R Z640 u5 5),(R Z640 u5 5)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2193 u44 44) u59 59),Z3319⟩⟩,⟨⟨⟨Z155,Z3559,Z155,Z155⟩,⟨Z899,Z4053,Z899,Z899⟩,(R (R Z1654 u92 92) u128 128),(R u63 Z2401 63)⟩,⟨⟨Z379,Z3742,Z379,Z379⟩,⟨(R Z1040 u92 92),(R Z4131 u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1834,Z2655⟩,⟨⟨Z530,Z3897,Z530,Z530⟩,Z1199,(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨Z680,Z3975,Z680,Z680⟩,Z1412,Z2256,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3439,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z740,Z3999,Z740,Z740⟩,Z1512,(R u37 Z2285 37)⟩,⟨⟨Z184,Z3606,Z184,Z184⟩,⟨Z945,Z4076,Z945,Z945⟩,Z1734,(R Z2483 u80 80)⟩,⟨⟨Z465,Z3784,Z465,Z465⟩,⟨(R u21 Z1078 21),(R Z4165 u126 126),(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 Z1875 37),Z2687⟩,⟨⟨Z558,Z3924,Z558,Z558⟩,Z1256,(R u120 Z2049 120),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3469,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z782,Z4021,Z782,Z782⟩,Z1554,Z2342⟩,⟨⟨Z289,Z3654,Z289,Z289⟩,⟨Z983,Z4094,Z983,Z983⟩,Z1771,(R Z2566 u58 58)⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,(R u85 Z1111 85),(R u37 Z1907 37),Z2771⟩,⟨⟨Z593,Z3943,Z593,Z593⟩,Z1355,Z2135,(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3510,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4039,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1587,Z2382⟩,⟨⟨(R Z349 u69 69),Z3712,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1012,Z4116,Z1012,Z1012⟩,Z1813,Z2627⟩,⟨⟨Z513,Z3876,Z513,Z513⟩,(R u85 Z1166 85),(R u101 Z1941 101),(R u120 Z2889 120)⟩,⟨⟨Z645,Z3962,Z645,Z645⟩,Z1398,Z2205,Z3325⟩⟩,⟨⟨⟨Z159,Z3566,Z159,Z159⟩,⟨Z908,Z4057,Z908,Z908⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2413⟩,⟨⟨Z402,Z3756,Z402,Z402⟩,⟨(R u21 Z1050 21),Z4136,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1841,Z2662⟩,⟨⟨Z534,Z3902,Z534,Z534⟩,Z1216,(R u101 Z1997 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z694,Z3981,Z694,Z694⟩,Z1447,Z2260,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3403,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z704,Z3986,Z704,Z704⟩,(R u21 Z1467 21),Z2265⟩,⟨⟨Z164,Z3574,Z164,Z164⟩,⟨Z924,(R Z4063 u126 126),Z924,Z924⟩,(R u37 (R u1 Z1678 1) 37),(R Z2429 u127 127)⟩,⟨⟨(R u1 Z408 1),Z3764,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1061 85),Z4143,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1853,Z2675⟩,⟨⟨Z543,Z3908,Z543,Z543⟩,Z1222,Z2016,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3449,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z750,Z4004,Z750,Z750⟩,Z1520,(R u101 Z2304 101)⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z959,Z4082,Z959,Z959⟩,Z1751,(R u57 Z2490 57)⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,(R u21 Z1084 21),(R u101 Z1890 101),Z2693⟩,⟨⟨Z564,Z3929,Z564,Z564⟩,Z1302,Z2055,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z788,Z4026,Z788,Z788⟩,Z1565,Z2348⟩,⟨⟨Z305,Z3663,Z305,Z305⟩,⟨Z992,Z4103,Z992,Z992⟩,Z1785,Z2595⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,(R u21 Z1131 21),(R u37 Z1912 37),(R Z2804 u126 126)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3948,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R Z1366 u59 59),(R Z2142 u58 58),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4044,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1605 u127 127),Z2389⟩,⟨⟨Z369,Z3719,Z369,Z369⟩,⟨Z1025,(R Z4122 u126 126),Z1025,Z1025⟩,Z1819,(R Z2643 u113 113)⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,(R u85 Z1171 85),(R u37 Z1961 37),(R u120 Z2908 120)⟩,⟨⟨Z660,Z3968,Z660,Z660⟩,Z1404,(R (R Z2220 u105 105) u123 123),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z723 u80 80),Z3992,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u85 Z1487 85),Z2269⟩,⟨⟨Z176,Z3579,Z176,Z176⟩,⟨Z930,Z4068,Z930,Z930⟩,Z1723,(R u64 Z2455 64)⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1066 85),Z4149,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1865,(R u120 Z2680 120)⟩,⟨⟨Z547,(R Z3916 u126 126),Z547,Z547⟩,(R u120 Z1227 120),(R Z2035 u56 56),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z772 u80 80),Z4012,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1532,Z2329⟩,⟨⟨Z261,Z3641,Z261,Z261⟩,⟨Z969,Z4086,Z969,Z969⟩,Z1755,Z2547⟩,⟨⟨Z476,Z3813,Z476,Z476⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z573,Z3933,Z573,Z573⟩,(R Z1312 u58 58),(R u57 Z2067 57),(R u64 (R u63 Z3214 63) 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z793,Z4031,Z793,Z793⟩,(R u63 Z1572 63),Z2356⟩,⟨⟨(R Z326 u5 5),Z3670,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z999,Z4107,Z999,Z999⟩,Z1796,Z2607⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,(R u21 Z1142 21),(R u101 Z1933 101),(R u63 Z2826 63)⟩,⟨⟨Z619,Z3952,Z619,Z619⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2170,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z149,Z3525,Z149,Z149⟩,⟨Z896,Z4050,Z896,Z896⟩,Z1627,Z2395⟩,⟨⟨Z376,Z3733,Z376,Z376⟩,⟨(R Z1037 u92 92),Z4127,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1828,Z2649⟩,⟨⟨Z524,Z3886,Z524,Z524⟩,Z1188,(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨Z671,Z3972,Z671,Z671⟩,Z1409,Z2253,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z735,Z3996,Z735,Z735⟩,Z1506,Z2276⟩,⟨⟨Z181,Z3601,Z181,Z181⟩,⟨Z941,Z4072,Z941,Z941⟩,Z1728,Z2466⟩,⟨⟨Z460,Z3780,Z460,Z460⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4157,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1869,(R u120 Z2684 120)⟩,⟨⟨Z554,Z3921,Z554,Z554⟩,(R u57 Z1245 57),Z2046,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z778,Z4018,Z778,Z778⟩,Z1543,Z2339⟩,⟨⟨Z284,Z3651,Z284,Z284⟩,⟨Z980,Z4090,Z980,Z980⟩,Z1763,(R Z2562 u58 58)⟩,⟨⟨Z480,Z3825,Z480,Z480⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z589 u44 44),(R Z3938 u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u122 Z1333 122),(R u57 Z2080 57),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z800,Z4036,Z800,Z800⟩,Z1582,Z2368⟩,⟨⟨Z343,Z3707,Z343,Z343⟩,⟨Z1006,(R Z4112 u126 126),Z1006,Z1006⟩,Z1801,(R Z2616 u59 59)⟩,⟨⟨Z505,Z3873,Z505,Z505⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R u120 Z2842 120)⟩,⟨⟨(R Z642 u5 5),Z3956,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1395,(R (R Z2194 u44 44) u59 59),Z3321⟩⟩,⟨⟨⟨Z156,Z3560,Z156,Z156⟩,⟨Z901,Z4054,Z901,Z901⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u63 Z2402 63)⟩,⟨⟨Z385,Z3746,Z385,Z385⟩,⟨(R Z1041 u92 92),Z4133,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1837,Z2656⟩,⟨⟨Z531,Z3899,Z531,Z531⟩,(R Z1206 u56 56),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z681,Z3976,Z681,Z681⟩,Z1413,Z2257,Z3375⟩⟩⟩,⟨⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨Z746,Z4000,Z746,Z746⟩,Z1513,(R u37 Z2287 37)⟩,⟨⟨Z185,Z3608,Z185,Z185⟩,⟨Z946,(R Z4077 u126 126),Z946,Z946⟩,Z1735,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z466,Z3786,Z466,Z466⟩,(R u21 Z1080 21),(R u37 Z1879 37),Z2688⟩,⟨⟨Z560,Z3925,Z560,Z560⟩,Z1288,(R u120 Z2051 120),(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3470,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z783,Z4022,Z783,Z783⟩,Z1558,Z2343⟩,⟨⟨Z291,Z3656,Z291,Z291⟩,⟨Z985,Z4097,Z985,Z985⟩,Z1773,(R Z2567 u58 58)⟩,⟨⟨Z488,Z3837,Z488,Z488⟩,(R u85 Z1112 85),(R u37 Z1908 37),(R Z2777 u56 56)⟩,⟨⟨Z595,Z3944,Z595,Z595⟩,Z1358,(R (R Z2138 u44 44) u58 58),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4040,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1591,Z2383⟩,⟨⟨(R Z352 u69 69),Z3713,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1013,Z4117,Z1013,Z1013⟩,Z1814,Z2630⟩,⟨⟨Z515,Z3878,Z515,Z515⟩,(R u85 Z1167 85),Z1957,(R u120 Z2892 120)⟩,⟨⟨Z647,Z3963,Z647,Z647⟩,Z1399,Z2214,Z3326⟩⟩,⟨⟨⟨Z160,Z3568,Z160,Z160⟩,⟨Z920,Z4058,Z920,Z920⟩,Z1659,Z2415⟩,⟨⟨(R Z403 u80 80),Z3758,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u21 Z1052 21),Z4138,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R Z1842 u44 44),Z2663⟩,⟨⟨Z538,Z3903,Z538,Z538⟩,(R u120 Z1217 120),(R u101 Z1998 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z695,Z3982,Z695,Z695⟩,(R u21 Z1449 21),Z2261,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3408,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z718 u80 80),Z3987,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1470,Z2266⟩,⟨⟨Z172,Z3575,Z172,Z172⟩,⟨Z925,Z4065,Z925,Z925⟩,(R u101 (R u65 Z1692 65) 101),(R Z2434 u127 127)⟩,⟨⟨(R u1 Z417 1),Z3765,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1062 85),Z4145,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1854,Z2677⟩,⟨⟨Z544,Z3909,Z544,Z544⟩,(R u120 Z1223 120),Z2018,Z3052⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z762,Z4007,Z762,Z762⟩,Z1524,(R u101 Z2311 101)⟩,⟨⟨Z190,Z3635,Z190,Z190⟩,⟨Z962,Z4083,Z962,Z962⟩,Z1752,Z2511⟩,⟨⟨Z473,Z3793,Z473,Z473⟩,(R u21 Z1085 21),(R u101 Z1891 101),Z2697⟩,⟨⟨Z565,Z3930,Z565,Z565⟩,Z1305,(R u120 Z2056 120),(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z789,Z4027,Z789,Z789⟩,(R u63 Z1566 63),Z2349⟩,⟨⟨Z308,Z3665,Z308,Z308⟩,⟨Z993,Z4104,Z993,Z993⟩,Z1787,Z2598⟩,⟨⟨Z497,Z3859,Z497,Z497⟩,(R u21 Z1133 21),(R u37 Z1913 37),Z2806⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3949,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R Z1367 u59 59),(R (R Z2143 u44 44) u58 58),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨Z139,Z3521,Z139,Z139⟩,⟨Z883,Z4045,Z883,Z883⟩,Z1606,(R u63 Z2390 63)⟩,⟨⟨Z371,Z3721,Z371,Z371⟩,⟨Z1027,Z4124,Z1027,Z1027⟩,Z1821,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z520,Z3883,Z520,Z520⟩,Z1180,(R u37 Z1969 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z663,Z3969,Z663,Z663⟩,Z1405,(R (R Z2222 u105 105) u123 123),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,Z3993,Z724,Z724⟩,(R (R Z1496 u89 89) u125 125),Z2270⟩,⟨⟨Z177,Z3582,Z177,Z177⟩,⟨Z932,Z4069,Z932,Z932⟩,Z1724,(R Z2457 u44 44)⟩,⟨⟨(R u65 Z437 65),Z3775,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1068 85),Z4151,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1866,Z2681⟩,⟨⟨Z548,Z3918,Z548,Z548⟩,(R u120 Z1228 120),Z2042,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z773 u80 80),(R Z4013 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1537,Z2330⟩,⟨⟨Z262,Z3644,Z262,Z262⟩,⟨Z970,Z4087,Z970,Z970⟩,Z1760,Z2548⟩,⟨⟨Z477,Z3817,Z477,Z477⟩,(R u85 Z1105 85),(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z586,Z3934,Z586,Z586⟩,(R Z1313 u58 58),(R u57 Z2070 57),(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z794,(R Z4032 u126 126),Z794,Z794⟩,(R u63 Z1573 63),Z2359⟩,⟨⟨Z331,Z3689,Z331,Z331⟩,⟨Z1000,Z4108,Z1000,Z1000⟩,Z1797,Z2610⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,(R u21 Z1144 21),(R u101 Z1934 101),(R Z2829 u56 56)⟩,⟨⟨Z621,Z3953,Z621,Z621⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2188,Z3317⟩⟩,⟨⟨⟨Z150,Z3538,Z150,Z150⟩,⟨Z897,Z4051,Z897,Z897⟩,Z1634,(R u63 Z2399 63)⟩,⟨⟨Z377,Z3735,Z377,Z377⟩,⟨Z1038,Z4128,Z1038,Z1038⟩,Z1830,Z2650⟩,⟨⟨Z525,Z3895,Z525,Z525⟩,Z1193,(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨Z675,Z3973,Z675,Z675⟩,Z1410,Z2254,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z736,Z3997,Z736,Z736⟩,Z1507,(R u37 Z2278 37)⟩,⟨⟨Z182,Z3602,Z182,Z182⟩,⟨Z943,Z4073,Z943,Z943⟩,Z1729,Z2472⟩,⟨⟨Z462,Z3782,Z462,Z462⟩,⟨Z1076,(R Z4158 u126 126),Z1076,Z1076⟩,Z1870,(R u120 Z2685 120)⟩,⟨⟨Z555,Z3922,Z555,Z555⟩,(R u57 Z1248 57),(R u120 Z2047 120),(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z779,Z4019,Z779,Z779⟩,(R Z1551 u126 126),Z2340⟩,⟨⟨Z287,Z3652,Z287,Z287⟩,⟨Z981,Z4092,Z981,Z981⟩,Z1765,(R Z2563 u58 58)⟩,⟨⟨Z481,Z3830,Z481,Z481⟩,(R u85 Z1109 85),Z1905,Z2753⟩,⟨⟨(R Z590 u44 44),Z3940,(R Z590 u44 44),(R Z590 u44 44)⟩,(R (R Z1335 u89 89) u92 92),(R u57 Z2083 57),(R u63 Z3227 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3508,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z801,Z4037,Z801,Z801⟩,Z1584,Z2370⟩,⟨⟨Z346,Z3708,Z346,Z346⟩,⟨Z1007,Z4114,Z1007,Z1007⟩,Z1808,(R Z2618 u59 59)⟩,⟨⟨Z510,Z3874,Z510,Z510⟩,(R u85 Z1157 85),(R u101 Z1939 101),(R Z2858 u127 127)⟩,⟨⟨(R Z643 u5 5),Z3958,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1396,(R (R Z2195 u44 44) u59 59),Z3322⟩⟩,⟨⟨⟨Z157,Z3563,Z157,Z157⟩,⟨Z903,Z4055,Z903,Z903⟩,(R (R Z1656 u80 80) u128 128),Z2409⟩,⟨⟨Z386,Z3747,Z386,Z386⟩,⟨(R u21 Z1044 21),Z4134,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z1839 u44 44),Z2657⟩,⟨⟨Z532,Z3900,Z532,Z532⟩,Z1213,(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨Z687,Z3978,Z687,Z687⟩,Z1414,Z2258,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3445,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z747,Z4001,Z747,Z747⟩,Z1517,(R u37 Z2291 37)⟩,⟨⟨Z186,Z3613,Z186,Z186⟩,⟨Z954,Z4079,Z954,Z954⟩,Z1737,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨Z469,Z3787,Z469,Z469⟩,(R u21 Z1081 21),(R u37 Z1885 37),(R u120 Z2690 120)⟩,⟨⟨Z561,Z3926,Z561,Z561⟩,Z1291,Z2052,Z3166⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3471,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z784,Z4023,Z784,Z784⟩,Z1559,Z2345⟩,⟨⟨(R Z296 u69 69),Z3658,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z988,Z4098,Z988,Z988⟩,Z1774,(R u122 Z2584 122)⟩,⟨⟨Z489,Z3840,Z489,Z489⟩,Z1128,(R u37 Z1909 37),(R u120 Z2791 120)⟩,⟨⟨Z606,Z3945,Z606,Z606⟩,(R Z1363 u59 59),(R Z2139 u44 44),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3514,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4041,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1596,(R u63 Z2385 63)⟩,⟨⟨Z353,Z3715,Z353,Z353⟩,⟨Z1014,Z4118,Z1014,Z1014⟩,Z1815,Z2639⟩,⟨⟨Z516,Z3879,Z516,Z516⟩,(R u85 Z1168 85),Z1958,(R u120 Z2904 120)⟩,⟨⟨Z648,Z3964,Z648,Z648⟩,Z1400,(R (R Z2217 u105 105) u123 123),Z3327⟩⟩,⟨⟨⟨Z161,Z3569,Z161,Z161⟩,⟨Z921,Z4059,Z921,Z921⟩,(R u37 (R u1 Z1666 1) 37),Z2417⟩,⟨⟨(R Z404 u80 80),Z3759,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u21 Z1057 21),(R Z4139 u126 126),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R Z1843 u44 44),Z2667⟩,⟨⟨Z539,Z3905,Z539,Z539⟩,(R u120 Z1218 120),(R u101 Z1999 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z696,Z3983,Z696,Z696⟩,(R u21 Z1452 21),Z2262,Z3395⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
