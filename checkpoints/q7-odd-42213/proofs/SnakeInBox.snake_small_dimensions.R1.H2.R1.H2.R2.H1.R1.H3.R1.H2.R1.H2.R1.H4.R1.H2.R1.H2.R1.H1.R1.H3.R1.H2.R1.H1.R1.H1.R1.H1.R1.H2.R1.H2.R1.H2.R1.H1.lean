import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 918844288368394372) (lf 15638257893)) (node (node (lf 110512261177481) (lf 86871887822876) (lf 110512261177481) (lf 110512261177481)) (lf 1433773) (lf 15906611405) (lf 1071986469257216176)) (node (node (lf 83417800140907063963435012) (lf 15772057652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550840499) (lf 6510288969) (lf 1729453183866765376)) (node (node (lf 85837127537679366701088780) (lf 139654620758136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139101174472861) (lf 106390194929471084095471648) (lf 3309887))) (node (node (node (lf 78582687194285503361908741) (lf 3375481) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692598437) (lf 1035937878814244998) (lf 16712016073)) (node (node (lf 25840603766799) (lf 10603487262) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 13893165199) (lf 1126035161941164210)) (node (node (lf 10256524826167014998022) (lf 13423370312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819259543) (lf 6376104027) (lf 3244303)) (node (lf 86441664369572614550798358) (lf 106115691405471) (lf 1859683) (lf 3424585))) (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 119310502109321) (lf 16980484325)) (node (node (lf 82209907429036952849055752) (lf 12080021539) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 123709085556937) (lf 17114833147)) (node (node (lf 84122774184073) (lf 125357748158536) (lf 84122774184073) (lf 84122774184073)) (lf 8120606745) (lf 139103322218701) (lf 3162395)) (node (lf 53328528793625) (lf 4362592289) (lf 1044961022799544484) (lf 3539285))) (node (node (node (lf 22541129293829) (lf 86871619387416) (lf 22541129293829) (lf 22541129293829)) (lf 97318121824421) (lf 1794243) (lf 16040911023)) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 186923151294484) (lf 14093889002893577404510)) (node (node (lf 32437673631771) (lf 15772450916) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 105785658228184424664121374) (lf 3375401)) (node (lf 88521357631641) (lf 811075) (lf 9076870068535266394278) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 319523) (lf 5302198343) (lf 16712016103)) (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (lf 1925295) (lf 6376005711) (lf 1007715)) (node (node (lf 86321931657349) (lf 12885450816) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 8120901657) (lf 3227907)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 123710025212065) (lf 3473729))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 44535120437257) (lf 9150634525732254580904)) (node (node (lf 96216999387271) (lf 10603749406) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 1712209) (lf 17114783975)) (node (node (lf 10671562903) (lf 15302418532) (lf 10671562903) (lf 10671562903)) (lf 16577257623) (lf 14967087323) (lf 3522835)) (node (lf 7010483411371519295630) (lf 17114341567) (lf 1053968771944571074) (lf 3195211))) (node (node (node (lf 11208302727) (lf 98965710602256) (lf 11208302727) (lf 11208302727)) (lf 11745419399) (lf 8560226109437932765320) (lf 15906480301)) (node (node (lf 7674638247921714299016) (lf 15033172003) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226767) (lf 15101206729) (lf 17114816699)) (node (node (lf 119307280507017) (lf 136352864600136) (lf 119307280507017) (lf 119307280507017)) (lf 8120508441) (lf 1826911) (lf 3440925)) (node (lf 18143888220177) (lf 96718788228421268288176160) (lf 61029942616135) (lf 3473751))) (node (node (node (lf 40134926082057) (lf 105563317338136) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289447) (lf 5436448837) (lf 140203773452495)) (node (node (lf 1220629) (lf 15771959336) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 188022797303830) (lf 14093884496544365527102)) (node (node (lf 102815008792731) (lf 15435915366) (lf 102815008792731) (lf 102815008792731)) (lf 33538661785629) (lf 123710025097375) (lf 3244331)) (node (lf 106113677910169) (lf 1859779) (lf 1908841) (lf 3342691)))) (node (node (node (node (lf 106662426886276) (lf 3285391) (lf 106662426886276) (lf 106662426886276)) (lf 55528357437477) (lf 6912860231) (lf 136904835915945)) (node (node (lf 86321394720901) (lf 123155772080156) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 7449731143) (lf 2056439)) (node (node (lf 702645114753925252) (lf 125357211287616) (lf 702645114753925252) (lf 702645114753925252)) (lf 3557072917) (lf 123709622395033) (lf 3318163)) (node (lf 8117414157133615890572) (lf 1564735) (lf 123709890961569) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 1026915284316102788) (lf 99135754527527676485861384) (lf 1007723)) (node (node (lf 927837190414786694) (lf 125354929586206) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719399) (lf 44535388905489) (lf 1693423836756508760)) (node (node (lf 711652314142883974) (lf 1925315) (lf 711652314142883974) (lf 711652314142883974)) (lf 135251876954262) (lf 6510321755) (lf 3227927)) (node (lf 8191210140077751713934) (lf 12819325087) (lf 13134550210374361710628) (lf 3178833))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 745549) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 16643981347) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 8265082710607389065360) (lf 139104999932092)) (node (node (lf 119307817394313) (lf 126458870415456) (lf 119307817394313) (lf 119307817394313)) (lf 12685107379) (lf 8523620447) (lf 3522847)) (node (lf 53328528777233) (lf 869299194305052832) (lf 13208364209916567371814) (lf 3440987))) (node (node (node (lf 110511187370119) (lf 123155503644696) (lf 110511187370119) (lf 110511187370119)) (lf 792726454291169416) (lf 7315628109) (lf 16040960209)) (node (node (lf 3556941843) (lf 105565196386356) (lf 3556941843) (lf 3556941843)) (lf 11879653521) (lf 794713) (lf 1148555360443547838)) (node (node (lf 981886983952629915) (lf 139653412798566) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399665309) (lf 1144037465621479630) (lf 3211569)) (node (lf 123708011454623) (lf 6778593349) (lf 66527500755017) (lf 3457381)))) (node (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (lf 55528894275589) (lf 113812943986823) (lf 15638241449)) (node (node (lf 918828892453732493) (lf 15771861020) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315365933) (lf 14027448519) (lf 2056419)) (node (node (lf 2080579607) (lf 136352327729216) (lf 2080579607) (lf 2080579607)) (lf 103366241173652) (lf 123159866572952) (lf 3522821)) (node (lf 52228882915351) (lf 69823216705567) (lf 1013431976714764448) (lf 3227975))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (lf 56627600613383) (lf 119311039013063) (lf 2056427)) (node (node (lf 44533509398543) (lf 136350046027806) (lf 44533509398543) (lf 44533509398543)) (lf 7449600047) (lf 12396644407632502292496) (lf 16712007896)) (node (node (lf 1677910025) (lf 2064579) (lf 1677910025) (lf 1677910025)) (lf 4362510361) (lf 6241755165) (lf 3375385)) (node (lf 35736342749213) (lf 17114325167) (lf 130307766132901) (lf 3391829))) (node (node (node (lf 1122313) (lf 136349106503696) (lf 1122313) (lf 1122313)) (lf 2751782921) (lf 1794253) (lf 13503516619794991923246)) (node (node (lf 10109040946669330530323) (lf 105564391079976) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 35737416572945) (lf 186923151458372) (lf 70927023825007)) (node (node (lf 972861642219094152) (lf 16913268832) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819325083) (lf 6376087583) (lf 3211559)) (node (lf 53330676293657) (lf 106115489988768) (lf 131407277777063) (lf 3211615))) (node (node (node (lf 110511187370117) (lf 15771828248) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881915957384) (lf 15906513101) (lf 15906709681)) (node (node (lf 29139004465157) (lf 123157382692916) (lf 29139004465157) (lf 29139004465157)) (lf 3959857203) (lf 6510288969) (lf 70927023808609)) (node (node (lf 51129237069845) (lf 2064619) (lf 51129237069845) (lf 51129237069845)) (lf 106115557138589) (lf 53332690051153) (lf 3506485)) (node (lf 123708011454621) (lf 6778560517) (lf 66527500738601) (lf 3408231))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7084274890716363292816) (lf 1026930679425286276) (lf 136904835916005)) (node (node (lf 110512261243017) (lf 10469269532) (lf 110512261243017) (lf 110512261243017)) (lf 1532077) (lf 14832738445) (lf 130857723101360)) (node (node (lf 86321931657363) (lf 136351522422836) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 8120967257) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 17047715966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103915996946589) (lf 106390194929471083827036192) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (lf 99517145063557) (lf 1035941177349128326) (lf 16712016041)) (node (node (lf 43432789811215) (lf 92369580261406) (lf 43432789811215) (lf 43432789811215)) (lf 12684992677) (lf 16040845519) (lf 17114800375)) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (lf 12013854871) (lf 6241869851) (lf 3326223)) (node (lf 86441664369572614550798350) (lf 140200686117051) (lf 6913040483) (lf 3457353))) (node (node (node (lf 4764917767) (lf 86871082516496) (lf 4764917767) (lf 4764917767)) (lf 11342766215) (lf 128107668906121) (lf 15906676909)) (node (node (lf 114909770817673) (lf 12885426211) (lf 114909770817673) (lf 114909770817673)) (lf 12819226791) (lf 14027432137) (lf 16980599003)) (node (node (lf 119307280507029) (lf 126457259802696) (lf 119307280507029) (lf 119307280507029)) (lf 4362412057) (lf 139103322218653) (lf 3244315)) (node (lf 35736342749201) (lf 8657575999) (lf 1062975421309026468) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 10200834072) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 1925339) (lf 17114718415)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 6375923735) (lf 14093889002893577404478)) (node (node (lf 50029859676187) (lf 136354743648356) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977645) (lf 140202833862875) (lf 3457321)) (node (lf 106113677910173) (lf 1614019) (lf 9076843046387410583718) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 417827) (lf 56630151028807) (lf 15638257865)) (node (node (lf 15944059559941) (lf 10469531676) (lf 15944059559941) (lf 15944059559941)) (lf 1925307) (lf 7449747535) (lf 1007667)) (node (node (lf 99516339658901) (lf 13087801408) (lf 99516339658901) (lf 99516339658901)) (lf 3557187605) (lf 66526963769417) (lf 3252619)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 123710025179297) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 99135754527527676485877828) (lf 893035)) (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (lf 15906349229) (lf 53331750412361) (lf 2089207)) (node (node (lf 10268893319) (lf 15435874371) (lf 10268893319) (lf 10268893319)) (lf 104465551376534) (lf 14967070931) (lf 3178773)) (node (lf 8191075032088930599054) (lf 106115691307167) (lf 1876069) (lf 3244363))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 15503581351) (lf 8560262138234951729288) (lf 139104127590605)) (node (node (lf 7674638256168252850312) (lf 15301640227) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 123709085524113) (lf 139104127525053)) (node (node (lf 88520954912905) (lf 16913072200) (lf 88520954912905) (lf 88520954912905)) (lf 1405158271601672216) (lf 6510338139) (lf 3522845)) (node (lf 35736342732825) (lf 106115691421873) (lf 61029942616103) (lf 3490135))) (node (node (node (lf 79790579942186610048679940) (lf 10201096216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121808009) (lf 6241787981) (lf 140203773452463)) (node (node (lf 1677893651) (lf 136350717116456) (lf 1677893651) (lf 1677893651)) (lf 12953460909) (lf 188022394503190) (lf 140203773386943)) (node (node (lf 102814874558611) (lf 15772467302) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187765) (lf 140202833862815) (lf 3309867)) (node (lf 123705863954585) (lf 1613893) (lf 66527500755045) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 55528894308389) (lf 6912794631) (lf 128108608430249)) (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 5302181903) (lf 2023651)) (node (node (lf 810733704834072708) (lf 126456722931776) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363464594523139899412) (lf 136904298930329) (lf 3326211)) (node (lf 1302559) (lf 69823350956091) (lf 123709890896033) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026919682362613892) (lf 114912455614661) (lf 1941739)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228259887) (lf 53331750395921) (lf 16712122600)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 135252682260630) (lf 6241869853) (lf 3277079)) (node (lf 1318945) (lf 17114325179) (lf 13134568226422339960868) (lf 3211601))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (lf 2751782949) (lf 745551) (lf 1957999)) (node (node (lf 1812111379) (lf 2064419) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 119860928987282) (lf 1139548160517701820)) (node (node (lf 720660063086346376) (lf 15033262176) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685107355) (lf 6510338079) (lf 3244321)) (node (lf 53330676293661) (lf 106115624304816) (lf 13208337187768711561254) (lf 3178845))) (node (node (node (lf 110512261111943) (lf 125354526933016) (lf 110512261111943) (lf 110512261111943)) (lf 1044931881915957412) (lf 6241755149) (lf 16040960177)) (node (node (lf 1946361877) (lf 12080144436) (lf 1946361877) (lf 1946361877)) (lf 12953460881) (lf 729161) (lf 1148555359906676926)) (node (node (lf 981886983818403986) (lf 16643981419) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 1008928926708908190) (lf 3309875)) (node (lf 88521223381137) (lf 4899512325) (lf 66527500754985) (lf 3506533)))) (node (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (lf 88253503491431971867082756) (lf 127007083520135) (lf 136904835899593)) (node (node (lf 918828892453707908) (lf 136349911810076) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307602444) (lf 16040730831) (lf 2056371)) (node (node (lf 1677910023) (lf 16913006656) (lf 1677910023) (lf 1677910023)) (lf 99517749035156) (lf 136354476007576) (lf 3547567)) (node (lf 34636696838159) (lf 69823216607263) (lf 1013431976714698912) (lf 3342663))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (lf 10846892702916925472774) (lf 114912455614601) (lf 1941613)) (node (node (lf 44532435656713) (lf 16912728094) (lf 44532435656713) (lf 44532435656713)) (lf 7449468943) (lf 123709085573321) (lf 2056315)) (node (node (lf 2214797333) (lf 17046683715) (lf 2214797333) (lf 2214797333)) (lf 8120705077) (lf 12839366271999406604316) (lf 3408153)) (node (lf 53328528793629) (lf 17114325151) (lf 130307497435301) (lf 3424597))) (node (node (node (lf 13745036271623) (lf 16912613392) (lf 13745036271623) (lf 13745036271623)) (lf 2751766537) (lf 1925325) (lf 13503584176538449985582)) (node (node (lf 10134659219) (lf 11274838056) (lf 10134659219) (lf 10134659219)) (lf 11215841098488869093392) (lf 1531274456746983444) (lf 70927023726687)) (node (node (lf 972865490711134344) (lf 139653010145376) (lf 972865490711134344) (lf 972865490711134344)) (lf 16845889723) (lf 8523604047) (lf 3227943)) (node (lf 53330676293649) (lf 1597507) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 110512261111941) (lf 136349643374616) (lf 110512261111941) (lf 110512261111941)) (lf 1044931881915941000) (lf 14832738501) (lf 15906513073)) (node (node (lf 1946329093) (lf 125356405981236) (lf 1946329093) (lf 1946329093)) (lf 3557187603) (lf 8120967257) (lf 70927023808577)) (node (node (lf 51131384569883) (lf 17046683755) (lf 51131384569883) (lf 51131384569883)) (lf 139101174472885) (lf 106390194929471084095537232) (lf 3522869)) (node (lf 106113677861009) (lf 97926681079912863791333380) (lf 57731139051561) (lf 3424615))))) (node (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (lf 8265006124671624773776) (lf 1026932878448541828) (lf 128108608659657)) (node (node (lf 7379382255801213173892) (lf 92369446043676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1925293) (lf 1695823) (lf 130857454665904)) (node (node (lf 99516071190675) (lf 16912908340) (lf 99516071190675) (lf 99516071190675)) (lf 1532083) (lf 6510288921) (lf 3187075)) (node (lf 85837127663781805736230924) (lf 139100905971885) (lf 106390194929469984315408416) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 1646665) (lf 15638012073)) (node (node (lf 9961593105863934074886) (lf 98966650126366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11611185293) (lf 16040714383) (lf 16712130791)) (node (node (lf 10268893331) (lf 15033983072) (lf 10268893331) (lf 10268893331)) (lf 12819161239) (lf 6376087579) (lf 3457297)) (node (lf 86441664369572614550765582) (lf 12953575599) (lf 106993846205060452603936802) (lf 3490121))) (node (node (node (lf 9597689991) (lf 9663963152) (lf 9597689991) (lf 9597689991)) (lf 15503532199) (lf 8560262142083443769540) (lf 16980484301)) (node (node (lf 6493974569610265067656) (lf 1597475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 15101206733) (lf 16980598971)) (node (node (lf 88520954929289) (lf 13422649416) (lf 88520954929289) (lf 88520954929289)) (lf 8120705065) (lf 139103053652125) (lf 3326235)) (node (lf 53328528793617) (lf 8657575997) (lf 1062977070777794724) (lf 3408215))) (node (node (node (lf 40133852274697) (lf 92369177608216) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402149) (lf 1053962173398220994) (lf 17114718383)) (node (node (lf 14161207443) (lf 126455112319016) (lf 14161207443) (lf 14161207443)) (lf 106114751766697) (lf 188022797303878) (lf 14093889002893577273406)) (node (node (lf 10404369013426366930962) (lf 16913301604) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221977629) (lf 123710025195679) (lf 3522857)) (node (lf 123705863954589) (lf 1630403) (lf 9076870068535266164902) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (lf 811043) (lf 6912811079) (lf 15638257833)) (node (node (lf 24740957921293) (lf 13087506460) (lf 24740957921293) (lf 24740957921293)) (lf 128655344124076) (lf 5436465167) (lf 811059)) (node (node (lf 99516071190661) (lf 109964048269376) (lf 99516071190661) (lf 99516071190661)) (lf 29140480991253) (lf 66526963769369) (lf 3260675)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 123710025113761) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 99135754527523827993837576) (lf 909419)) (node (node (lf 96217938911367) (lf 109961766567966) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 44535523123217) (lf 2023655)) (node (node (lf 10671546515) (lf 15436636262) (lf 10671546515) (lf 10671546515)) (lf 135252682358950) (lf 16846151899) (lf 3162391)) (node (lf 8191210140627843104918) (lf 140200686117039) (lf 13134568226422340206660) (lf 3293515))) (node (node (node (lf 10134610055) (lf 9664225296) (lf 10134610055) (lf 10134610055)) (lf 15503515783) (lf 8560262142083443769480) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 15435874339) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 14027399313) (lf 139105000063196)) (node (node (lf 119307817394325) (lf 139651399532616) (lf 119307817394325) (lf 119307817394325)) (lf 4228341787) (lf 69825498701915) (lf 3359007)) (node (lf 53328528777241) (lf 106115691323553) (lf 61029808136231) (lf 3539287))) (node (node (node (lf 84122371432583) (lf 13087473688) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289445) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 29139004465171) (lf 16912810024) (lf 29139004465171) (lf 29139004465171)) (lf 106114751733905) (lf 188022797156374) (lf 1148555360443678942)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187741) (lf 140202699612319) (lf 3375405)) (node (lf 106113677910161) (lf 5167980613) (lf 57731273498697) (lf 3391845)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 98531217785703672605851654) (lf 16712016101)) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (lf 4094009381) (lf 7449862223) (lf 2023635)) (node (node (lf 1237015) (lf 12885778496) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 136903761928345) (lf 3350935)) (node (lf 34636831121431) (lf 69823350956079) (lf 123709622460577) (lf 3260741))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 1026919682631049348) (lf 119310502125765) (lf 1958123)) (node (node (lf 1187857) (lf 10604077086) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 53331750363153) (lf 16712122584)) (node (node (lf 18143619768341) (lf 16644595832) (lf 18143619768341) (lf 18143619768341)) (lf 1107989973884518550) (lf 6510321741) (lf 3293463)) (node (lf 18144022470681) (lf 140200551866527) (lf 128108474425509) (lf 3342673))) (node (node (node (lf 13356032135) (lf 125353990062096) (lf 13356032135) (lf 13356032135)) (lf 22542605918217) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 1812127763) (lf 17046683683) (lf 1812127763) (lf 1812127763)) (lf 26941055115281) (lf 6241853509) (lf 139104060407996)) (node (node (lf 7969714099905612644488) (lf 15772418144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16845873339) (lf 69825498701855) (lf 3326241)) (node (lf 35736342700049) (lf 106115624304800) (lf 13208364209916567142438) (lf 3277149))) (node (node (node (lf 84122371432581) (lf 126454038577176) (lf 84122371432581) (lf 84122371432581)) (lf 8560081976655523119240) (lf 14027432133) (lf 16040927409)) (node (node (lf 1677893637) (lf 13087703092) (lf 1677893637) (lf 1677893637)) (lf 7084346957107568115856) (lf 991321) (lf 1148553160883421374)) (node (node (lf 981886983952621714) (lf 16644923512) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021021) (lf 1144036915530023070) (lf 3375413)) (node (lf 106113677893785) (lf 55530236715013) (lf 57731273269289) (lf 3539301)))) (node (node (node (node (lf 4630683653) (lf 3473779) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 1035941177416278210) (lf 136904835899561)) (node (node (lf 1171471) (lf 16912711708) (lf 1171471) (lf 1171471)) (lf 11879686309) (lf 14966972615) (lf 1859763)) (node (node (lf 2080563219) (lf 139650862661696) (lf 2080563219) (lf 2080563219)) (lf 846776247694688404) (lf 136354006106264) (lf 3383707)) (node (lf 86440483642843358226989070) (lf 11732417495893935505438) (lf 1013431976446263456) (lf 3375433))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (lf 11745435815) (lf 119310502125705) (lf 1639370194860933196)) (node (node (lf 82208726765350394861289480) (lf 139648580960286) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702695) (lf 14027448521) (lf 8523833435)) (node (node (lf 84628054144109948558278664) (lf 17047249022) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3557105689) (lf 139103322218715) (lf 3473689)) (node (lf 18144022437905) (lf 9371810785588751483038) (lf 1062977070778040516) (lf 3473749))) (node (node (node (lf 40133315338247) (lf 139647641436176) (lf 40133315338247) (lf 40133315338247)) (lf 3288670217) (lf 1794255) (lf 17114718439)) (node (node (lf 10403094675) (lf 13087604776) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 186923151458324) (lf 70927023726655)) (node (node (lf 972865490711117960) (lf 126459138850916) (lf 972865490711117960) (lf 972865490711117960)) (lf 9224227824150620029082) (lf 6375989279) (lf 3309863)) (node (lf 87045020344130017658339344) (lf 565315) (lf 131407143526599) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 16912678936) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 15906480325) (lf 130857723298000)) (node (node (lf 3557007381) (lf 126455917625396) (lf 3557007381) (lf 3557007381)) (lf 11289668610479358230546) (lf 8120901705) (lf 70927023611969)) (node (node (lf 51129505521685) (lf 17047576702) (lf 51129505521685) (lf 51129505521685)) (lf 106115557073053) (lf 106389051217826615441096736) (lf 3211577)) (node (lf 123705863905425) (lf 125907840344261) (lf 66527500509225) (lf 3457383))))) (node (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (lf 303139) (lf 1630279) (lf 128108608659625)) (node (node (lf 7379454313395251101828) (lf 98966515908636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532079) (lf 5436465223) (lf 129757943038128)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (lf 1466515) (lf 8120901705) (lf 3195139)) (node (lf 121506840682645) (lf 139100905971869) (lf 123710025212121) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 44535120453701) (lf 136904835670185)) (node (node (lf 87420906365063) (lf 105563719991326) (lf 87420906365063) (lf 87420906365063)) (lf 15906218149) (lf 8781650092566125265038) (lf 2040055)) (node (node (lf 87421443301511) (lf 15301640259) (lf 87421443301511) (lf 87421443301511)) (lf 16577454231) (lf 12765696389844770185242) (lf 3522833)) (node (lf 88521357615255) (lf 12953575583) (lf 15504023779) (lf 3162443))) (node (node (node (lf 10134560903) (lf 92368640737296) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 7969930299079227113608) (lf 16980484269)) (node (node (lf 7674566190327676371080) (lf 13422362659) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 14027432081) (lf 17114816731)) (node (node (lf 119307817394327) (lf 15772221512) (lf 119307817394327) (lf 119307817394327)) (lf 8120705049) (lf 1008927827197264028) (lf 3375389)) (node (lf 53330676293663) (lf 8657575969) (lf 1892455) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 98966247473176) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 1679437) (lf 16040714415)) (node (node (lf 7748434236364146507923) (lf 11275165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686313) (lf 1540282755513368598) (lf 14093889002892771967038)) (node (node (lf 87421711769747) (lf 139653278580836) (lf 87421711769747) (lf 87421711769747)) (lf 35738221912093) (lf 140202833862863) (lf 3195179)) (node (lf 88521357598865) (lf 1728707) (lf 9076870067985174806694) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 4899528711) (lf 136904835915977)) (node (node (lf 42333143965709) (lf 109961632350236) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 6375989319) (lf 203417839222834)) (node (node (lf 99516339626117) (lf 123158187999296) (lf 99516339626117) (lf 99516339626117)) (lf 4094074901) (lf 136904298930377) (lf 3293443)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 123709890961617) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 810742502202318980) (lf 99135754527527676485877768) (lf 876643)) (node (node (lf 927828394321764486) (lf 123155906297886) (lf 927828394321764486) (lf 927828394321764486)) (lf 1433647) (lf 53331750395977) (lf 2039929)) (node (node (lf 10671546503) (lf 1925187) (lf 10671546503) (lf 10671546503)) (lf 135252682358934) (lf 1810525) (lf 3211543)) (node (lf 8191210140627843072142) (lf 140200686117023) (lf 13134568226422340206628) (lf 3342667))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 8560262142083443753096) (lf 139104127393965)) (node (node (lf 1204243) (lf 1925155) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 15101206673) (lf 139105000063164)) (node (node (lf 119307280490633) (lf 125359358771296) (lf 119307280490633) (lf 119307280490633)) (lf 12819341499) (lf 6510338127) (lf 3440927)) (node (lf 35736342732817) (lf 106115557105825) (lf 13208364209916567371846) (lf 3359067))) (node (node (node (lf 92919001325703) (lf 109961363914776) (lf 92919001325703) (lf 92919001325703)) (lf 128104447385737) (lf 7315497029) (lf 16040960233)) (node (node (lf 1946329107) (lf 139649252048936) (lf 1946329107) (lf 1946329107)) (lf 12953460905) (lf 1777753) (lf 1148555360443678910)) (node (node (lf 981871590655615122) (lf 16913317990) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472891) (lf 140202699514015) (lf 3522861)) (node (lf 123705863954577) (lf 55530505183301) (lf 57731273498665) (lf 3424613)))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 127007486189767) (lf 15638241481)) (node (node (lf 918828891648401540) (lf 10469859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 3020201997) (lf 7449731087) (lf 2023603)) (node (node (lf 1677910035) (lf 15772155968) (lf 1677910035) (lf 1677910035)) (lf 103366241173668) (lf 136354476007624) (lf 3416479)) (node (lf 34636696870935) (lf 69823350956063) (lf 1013431976714764496) (lf 3211591))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 110514274869385) (lf 1925347)) (node (node (lf 44531361898505) (lf 15771877406) (lf 44531361898505) (lf 44531361898505)) (lf 7449468967) (lf 12396576851988690042896) (lf 136905708339416)) (node (node (lf 1677910037) (lf 2064451) (lf 1677910037) (lf 1677910037)) (lf 4362510377) (lf 6510321693) (lf 3326231)) (node (lf 18144022470673) (lf 12819226783) (lf 130307497681061) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 15771762704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670247) (lf 1695949) (lf 69826438291503)) (node (node (lf 3422740499) (lf 98967321215016) (lf 3422740499) (lf 3422740499)) (lf 35737416605713) (lf 6241689621) (lf 2089087)) (node (node (lf 972865490711134356) (lf 136354475212896) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819325107) (lf 8523604059) (lf 3309861)) (node (lf 53328528744465) (lf 106115624206496) (lf 128108608643239) (lf 3342685))) (node (node (node (lf 92919001325701) (lf 10201423896) (lf 92919001325701) (lf 92919001325701)) (lf 1044928033423917192) (lf 14832771277) (lf 15906709713)) (node (node (lf 3556974613) (lf 109963242962996) (lf 3556974613) (lf 3556974613)) (lf 1466419) (lf 729113) (lf 9408965512754617893054)) (node (node (lf 1286173) (lf 2064491) (lf 1286173) (lf 1286173)) (lf 106115557138605) (lf 1843297) (lf 3391797)) (node (lf 123705863938201) (lf 6778626117) (lf 66527500738633) (lf 3359079)))) (node (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 927851487757353094) (lf 128108474212521)) (node (node (lf 17043571204103) (lf 139648446742556) (lf 17043571204103) (lf 17043571204103)) (lf 12685025453) (lf 16040714439) (lf 1728691)) (node (node (lf 2080563207) (lf 13422362691) (lf 2080563207) (lf 2080563207)) (lf 103366241058964) (lf 1794139) (lf 3211529)) (node (lf 86441664234464075638292494) (lf 12953575611) (lf 1013430876934635680) (lf 3408201))) (node (node (node (lf 2617368583) (lf 3244417) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 114912455598217) (lf 1639370194860736556)) (node (node (lf 82209907429028706310520840) (lf 11274616867) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12819243183) (lf 15101206735) (lf 8523833403)) (node (node (lf 88520954929301) (lf 123158724870216) (lf 88520954929301) (lf 88520954929301)) (lf 8120606761) (lf 139103053766813) (lf 3522841)) (node (lf 35736342749209) (lf 1581121) (lf 1062977070778040484) (lf 3490133))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 89464347790445215167578120) (lf 1925327) (lf 16040911055)) (node (node (lf 12013707411) (lf 109962437656616) (lf 12013707411) (lf 12013707411)) (lf 11879702697) (lf 186922882859028) (lf 69827243663423)) (node (node (lf 17044376608787) (lf 15301697636) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 8523603999) (lf 3326247)) (node (lf 87046201075363972785569808) (lf 581699) (lf 9076870068535266394310) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 139648178307096) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318609442) (lf 13758931085) (lf 130857723297968)) (node (node (lf 3556941829) (lf 12080472116) (lf 3556941829) (lf 3556941829)) (lf 1482931) (lf 5973286937) (lf 70926620958785)) (node (node (lf 85835946946058649289785356) (lf 16913465464) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472877) (lf 106390194929471084095537184) (lf 3277113)) (node (lf 123708011454617) (lf 125907571875973) (lf 13282196222757367775272) (lf 3506535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261620684f909c9 0x261e208854f09c9 0x262603680750021 0xcae19586970665) (w 0xc7a199c2ff065d 0xa324c5c10f0446 0x421d1c3a3075a 0x1fb24c6c07100f2)) (q (w 0xde418c498f9062 0x264e41a87c29323 0x99c1e849958f3a 0xb3616680b084cf) (w 0x265e34b869d0bc1 0x5d24ccc6ab0dd9 0x5d60c5819106a6 0x1b324cdc9930e71))) (q (q (w 0x13cc26e499d8d82 0x4140868010933f 0x268e41a88329343 0x2696482899d120d) (w 0x269e482864111f5 0x1b324d4c6cd12fd 0x7c445d49ab8d22 0x56a4d6c9591236)) (q (w 0xeac14649af83d6 0x7a40ad43a18742 0x26c62d185ce8757 0x26ce28a8513127d) (w 0x26cc4ab85111291 0x21bc28788709367 0x1b424dac9b310f6 0x189c35c49b78d82)))) (q (q (q (w 0x26e648188f711ae 0x1f0c4ddc8350f6d 0x26fe27284db137b 0x255c45c81f11231) (w 0x1a8c36789829383 0x25324e1c6b50d22 0x1ad435c86a30c42 0x7fc0f488ae938b)) (q (w 0x27261bd89b6938f 0x20cc4e5c8350fb9 0x273e4de84de939b 0x1a3a4e8c4f509ca) (w 0x160a40cc71d1032 0x22e24e9c6ff09f6 0x1bec37249d583d6 0x1b041c286d093af))) (q (q (w 0x1ff440b87c893b3 0xea432e86ee93b7 0xeec19549dd8d82 0x1aac1dd832e93bf) (w 0x278e41887b893c3 0x15f426d89e58fbe 0x187c48849e789e2 0x1f0a4f4c8d9121a)) (q (w 0x27ae27289cb9396 0x24723f1c7e50fc5 0x209c3dd49ed93c2 0x13844f7c7490f77) (w 0x17a422649f1830a 0x27d64f2857c93e7 0x27de4868511121d 0x27e64a6851112b5))))) (q (q (q (q (w 0xa324fdc6c10d9d 0x27f610e822512c2 0x22024ffc5eb129d 0x1cbc0904a0183ea) (w 0x28160f081a89407 0xc62503c21d0519 0xb941464a098d2e 0x23dc28a89029417)) (q (w 0x283e17783d8941b 0x167a508c1e10355 0x14444484a138992 0x1a9c35b4a15911e) (w 0x286634485b0942f 0x1cd250dc6410da9 0x1a6c36747118e22 0x2876153828c8e6b))) (q (q (w 0x1eb250fc22504f5 0x9fc22a876b0fb6 0x288e35386b49443 0xf4a512c3030631) (w 0x87418f4a2785de 0x28ae332867e9453 0xdec3684a2d8c82 0x7a41d783d6945f)) (q (w 0x14bc1af86d09463 0x23c20bfc18102fe 0x227a0c0c1f50216 0x221c519c89d1392) (w 0xcba0c0c1811112 0x90c1954a358d56 0xf4a51cc3a7146f 0x28ee1bd821d0746)))) (q (q (q (w 0x1b4251ec24300ad 0x207c3984a3f870e 0x112c23a844c8e63 0x1cde38a87369483) (w 0x1dda521c29d0519 0x24d400847779062 0x291e32286d4948b 0x1f943bc4a498a8a)) (q (w 0x205c3de4a4b8f7e 0x16c426f8a4d8fe2 0x29464f28584949f 0x1792529c3070021) (w 0xe1c18c4a558d5a 0x296611e832a94af 0x1efa52dc3b30519 0x7fc47847bf8fca))) (q (q (w 0x7d44874a5d91f2 0x7844574a5f83ee 0x209c4124a6183ee 0x298e4f18822904b) (w 0x1fac532c8350fed 0x29a635e86e494cf 0x1324535c6410cf9 0x1a5434f833094db)) (q (w 0x29be320867e8d3f 0x9fa538c6ab0661 0x1a8c35a4a738ed6 0x184c123827894eb) (w 0x29e62a18a3e94ef 0xcc253dc49f0cd9 0x914356841b14a6 0x14a423d846494a7)))))) (q (q (q (q (q (w 0x29f62ce859f093a 0x9ea53fc2e704f5 0xf5a540c2e5043a 0xb9c3434a8385de) (w 0x1f0c2744a858c8e 0x2a1e3ee871d8e3a 0x2a2e27d8a898b06 0x19fa455c8ab0021)) (q (w 0x2a36312827b054e 0x42547c2ff14ad 0x2a2a548c12b024a 0xbbc13c4a8b8aa2) (w 0x24f45484a938c4a 0x7d41c083d8952b 0xb0c15e83d0952f 0x2a6e28088de9533))) (q (q (w 0x1f1a54ec10902b9 0x209c3d04a9f904e 0x1b0437647a18fc2 0x2a8e40f87089543) (w 0xa32552c0030ed2 0xc64553c373070a 0xc55187aa9553 0x1a6c37b4aa388aa)) (q (w 0x281e503831a9557 0x1eaa556c2290635 0xbfc18d4aaf903e 0x2ace2a884e49563) (w 0x2ad63dc88310f3d 0xe241464ab78856 0x84c2d84ab986ea 0x2af64e686e49577)))) (q (q (q (w 0x39a389c7150e25 0x1ee426c47158606 0xa8c1464abf8e2e 0xccc18d83190762) (w 0x1f943e54ac185fe 0x2b160838a249587 0x1b92563c107151d 0xa32564c3910d76)) (q (w 0x43c5474acb860a 0x14dc07e84dc959b 0x176c35286b2959f 0x84c2fd85b08bb7) (w 0x2b4e1cf83d495a3 0x24324f5c9eb0afd 0x15fa56ac91107e2 0x19242324ad793ca))) (q (q (w 0xf94342867f0932 0x272e4e5857e8c93 0x1e9256cc6c90519 0x1c6c39f4adb8fca) (w 0xf5c1be83a08e7f 0x136256ec1e307b2 0x3cc4434adf87e2 0x1c2c384800295c3)) (q (w 0x13744de8ab28e17 0xb0c15e83d295c7 0x2b9e3dc84dc95cb 0x19fc34284790ca1) (w 0x23dc1f888fa88f3 0x92c565832e95d3 0x2bb6018840295d7 0x1a82577c2ff062d))))) (q (q (q (q (w 0x1c6c3b24af186b6 0x2bce120828c8ecb 0x9fa38dc71b0ef5 0x8ac577477b954a) (w 0x1da63b4827e954b 0x115257ac24511bd 0xdac1464af78f56 0xe0c1b8828c95f3)) (q (w 0x2bee48b888906e3 0x18e434d8355140d 0x2bf64c7879e940f 0xc6257fc02d0631) (w 0x205c3d14b018546 0x2b8607b8ae08f47 0x16fa581cab509bd 0x1a2c3724b058c9a))) (q (q (w 0x1c143818002960f 0x1c161d388ba8e07 0x1cec38bc71715cd 0x1cf440b876295cf) (w 0x2c2e29b857e9613 0x2b62586c3a90ddd 0x101c5714ad98c72 0x2b340084b0f89e2)) (q (w 0x272c5594b11958e 0x1b0437749cb8aa2 0x14dc56b8ace9627 0x13c42038ab2962b) (w 0x2aa617f8aa8962f 0x23ba3a0c82d0e81 0x91446c4b198aa2 0x3f429b8ae29637)))) (q (q (q (w 0x2c7e26986a0963b 0x32a590c1c71145 0x29445674b2380fa 0x3a426e4a518a6e) (w 0x16bc52684dc964b 0x8e0118190964f 0x572594c2c50161 0x4542754b2b8106)) (q (w 0xeec55589e0965b 0xddc57c4aab8252 0xe32597c31915f3 0xbc45914b318546) (w 0x2cce07284d29647 0x1faa59ac4f710cd 0xe5c3724b37906a 0x4a41974b398abe))) (q (q (w 0x36c01680109677 0x8c259ecaef0632 0xc5c1ec810f053a 0x2cfe0fc83790632) (w 0x2d06353850f0d69 0x1ffc2d882530ba5 0x168c3d287e50fe6 0x17d457488fb085a)) (q (w 0x1a243744b4391ee 0x18545a14b458b9e 0x1acc2778b47881a 0x23f447b80690d6a) (w 0x4425a4c6a7067a 0xb406d822b167e 0x2be4146831915de 0x2ccc3504b4b85fe))))))) (q (q (q (q (q (q (w 0x18e423186371262 0xe7c1d28b4b1667 0x2b525a6c2ff0d4e 0x20d43ce842d0c2a) (w 0x13bc20684eb0f86 0x45435386b30d6a 0x24342fa8069121a 0xcc41968b4d1226)) (q (w 0x9443538b4905fe 0x2be25a4cb410266 0x2d3e1eb83d505c2 0x1a5c36785b9062d) (w 0x2d4635c86b50d22 0xc5a5a9c0db0221 0xa84367869b053a 0x266e4cd813c96ab))) (q (q (w 0x2bba5abc37b12fd 0x2d6617f8aff95fe 0x4b4097801116ae 0x2d6e49a83a70656) (w 0x2d7608881f907a9 0xcac18c8b5901b6 0x26a25b0c2ff16bf 0xa9c07484dd0a5e)) (q (w 0xbfc3488aef0632 0x26a45a583309353 0x13a43e188350f6e 0xea414689810abe) (w 0x2d5c5b0839f074a 0x25d4099825109ee 0x2d6c45c811905fe 0x132c06449a99232)))) (q (q (q (w 0x18c04e894910b2 0x4f40d2805900d2 0x20d441387390e9e 0x288204ec7c30f8e) (w 0x111a5adc16102c6 0x26a44814b618992 0x26a61a48b49067a 0x13a25a4c4bb088d)) (q (w 0x2d8e27b809d813a 0x3245b2c859037a 0x2d925b3c0e90abe 0x11c0268b670996) (w 0x4cc07480db0262 0x157c57782a5053a 0xea44c083a71172 0x2be419881150722))) (q (q (w 0xe7c4ba83a5051a 0x246417f86ad065a 0x157c0da809c96cf 0x7e40628b64813b) (w 0x13427f809d1136 0x2d9c0988949008e 0xa9418c80e901b6 0x26042af8aef053a)) (q (w 0xea445c8af9051a 0xe441d3839f074a 0x1ab4198832d022a 0x25d448c890305fe) (w 0x2d34196409d8266 0x2d9630486b2818b 0xa0c1de4b678d4a 0xe941464b698502))))) (q (q (q (q (w 0x140984b6b873e 0xbfc18c4b6d800e 0x8cc11882a316df 0x2ad4218423396da) (w 0x2dc61c2891a956b 0x31617f80c50661 0xcf44d48b670139 0xfc426f409d8692)) (q (w 0x1a0c2ec86869353 0x2d8c0d983d896e7 0xc64152829d01d2 0xa3408c855f15de) (w 0xe7c57c88b91302 0xe4416183a70752 0xcf448182ff12ea 0x36c18c4b758692))) (q (q (w 0x2de60998b778262 0x2de45bdc1f107a9 0x26025bcc05105fe 0x2d5c5bc4b7d8abe) (w 0x2de617f832f1232 0x92457c8b5d0631 0x2d7617f800b000a 0x2dfe27489bd09b9)) (q (w 0x93c5ab8ae51231 0x2dd45bc86ad16ba 0x9444ba89191206 0x2741a4833d0266) (w 0x1a4031885096eb 0x3cc2af888080c7 0x1f2409e898309d2 0x97c3b188170e7a)))) (q (q (q (w 0x36c558820f00c6 0x162c08a81310dea 0xde40d981f10402 0x2b941eb832f06f6) (w 0x4cc16382bd0586 0x1acc2f482ff046e 0x1a9c35a850f09de 0x1a8407084d296f3)) (q (w 0x2be431c84631262 0xbfc3538aef1562 0xdec4bc8af89703 0x1b5408c88ba9707) (w 0xe9c0d98591027a 0xa74153833307b2 0xc64088823101b6 0x4cc0798b8316b2))) (q (q (w 0x2cfc35386b509de 0x3a418c4b8585fe 0x22641f88af909be 0x1ef439e8b851126) (w 0x1a412f8763102e 0x2cfc27785e9046e 0x2e0410782ff0c06 0x1acc128824f0bae)) (q (w 0x1cf635386b516f2 0x46412f8b090279 0x6cc10088ad00c6 0xa7419983d9074e) (w 0xc64088823101b6 0x223c57c80f316b2 0x8dc099873d128e 0x2cfc28784ef0bd2)))))) (q (q (q (q (q (w 0x2e0410782ff0c06 0x1acc128824f0bae 0x18e35386b516f2 0xa3431c8463163d) (w 0x44459f822b0b6a 0x1acc17f8aef0632 0x18dc58f45b58d4e 0x16d457c863908c6)) (q (w 0x1441248333073e 0x18c0058005001a 0x1a9c099825105fe 0x16d63f287fe80c7) (w 0x143c47b8069168d 0x1a9c35986b509de 0xdf414645d791fa 0x15ac378473d86da))) (q (q (w 0x2c2639f813c8ec7 0xa3258fc3eb0b85 0xcf42eb4b4785d6 0x2b9e573813c8baf) (w 0x18e0318b670bad 0x229a2ebcad509bd 0x2a9c48d4b7993da 0x174c2da87a49703)) (q (w 0x168c034840d085a 0x1884488890d15aa 0x1acc48985e90c2a 0x1a627b86a716ce) (w 0x16d608a811916f1 0x2dd4031823700d1 0x8c418b4063813a 0x31204ec2830602)))) (q (q (q (w 0x20c43fc40c58d4e 0x14c02a83308507 0x36c0168a4480ab 0x1e9617f831915de) (w 0x16ba57ecafd0859 0x28825bac5d304a6 0x60a5bcc6550cae 0x1b3c4bf4b8582c2)) (q (w 0x2e264ca842c970f 0x1ad25c5c5a70bc1 0x18c4348b8d8a26 0x574013831a971f) (w 0x1a9c5c74b91821a 0x2e4e1bd887c971f 0x174a5cac2e307ad 0x1e7c3fc842d04b2))) (q (q (w 0x2e5e56887ed1062 0x2e5a5ccc6a70d65 0x2e5e2d183f109e6 0xf5c1ec83a50e79) (w 0xa3439e8ad29737 0x2e765cd82eb05c6 0x1fac216825b0b61 0x96e3fb88350f3a)) (q (w 0x219c06282370ba6 0x9442d183f1172e 0x18544394b97881a 0x13bc5cc85e9172e) (w 0x1ad42bb86af136a 0x13042cf4b978d4e 0x58c2934b9f8a82 0x2e8e31089469743))))) (q (q (q (q (w 0x1b3a5d2ca4d0b59 0x26ec4194ba78c76 0x1ff640b87fc9067 0x137a141c2830f71) (w 0x1ee62128ae909e6 0x57c04f80a10ef5 0x6dc0d081a502c2 0x1dee2898a228143)) (q (w 0x26ee5c78063172e 0x18c4dd877b10e9 0x260c2af88ba9377 0x2e5e08a8330971f) (w 0xcc40248025010d 0x1fc25d4c15b02ae 0x940ab4bab902e 0x180c35b4bad82b6))) (q (q (w 0xd3c5984baf8d4a 0x2622598c31b0632 0x7f40ad8157020a 0x2ece15e83d69763) (w 0x1b445dac69b0631 0x136426f852f01d2 0x1a6c5d385b2976f 0x2e9e18f8319041e)) (q (w 0xf641cf83a5168d 0x92c1964b4787aa 0x26ee5b389ba9773 0x219a5ddc9931041) (w 0x2e4e43d833f1726 0x13d43588bbb09d1 0xe945728b5e9777 0x2b9619f886705fe)))) (q (q (q (w 0x2c36885430221 0xe7c1464b5f800a 0xd725dfc22b177b 0x2d7c43e4bc182d2) (w 0x219c17f86910632 0xfac2234b5f867e 0x219c1288b4a9787 0xe7c5728879067e)) (q (w 0xbfc5af832d0662 0xcb25a5c33f10ce 0xcaa5afc6ab0752 0x21f259ec2ff167a) (w 0x1a4457782a70d9e 0x2f145bb8330978b 0x2cf41d3839f051a 0xbfc43c886d1696))) (q (q (w 0x2cf6572833f10ce 0x4440058b73049d 0x2cfc1ec85931697 0xa9c114887d0daa) (w 0x2bbc18c822b053a 0x21e414682ff04a2 0x2b9419f8867073e 0x8a643d8b93167a)) (q (w 0x2cfe0128027063d 0x2dce35680db0665 0xb45ae824f0022 0x2cf41148aef0632) (w 0x219c17f8b9315ca 0x21e4434887b067e 0x26ec031825110da 0x1ac453184dc8453)))))))) (q (q (q (q (q (q (q (w 0x2b9649c89a094c7 0x268259ec1ff07a9 0xdec49c8b830492 0x17cc4a14b5d967a) (w 0x7fc5d94b778bfa 0x2e4c5998af89727 0x2d3a5c9c2ff0652 0x1ab4043824f0512)) (q (w 0x54c1998511004e 0x1240ff825102ae 0xbfc18d8b9302a6 0x21e59e8b5d03fe) (w 0x1b3a59ec2a1170d 0x1b3c4bc4b4f8c82 0xa345aec6390c66 0x2e0c57783d9053a))) (q (q (w 0x2e4e1cf81ff170f 0x2e4a043c0870586 0x2cdc3e14b93874a 0xfc42758b378b62) (w 0x252c5e2c5a3081a 0x2f1e195811509de 0x8b45e4c9391521 0x25bc5e389651797)) (q (w 0x25fc107832b16ee 0x50c18c831b06f6 0xbfc2888b930656 0x2ccc5974bc7810e) (w 0xcb419883a50286 0x21c17f8bc70d5a 0x290e15f8a42965f 0x290a5e3c04b0bc5)))) (q (q (q (w 0xf6418c831f0602 0xe941cf8b86979b 0xf541bd8938979f 0x2e445c9832b1522) (w 0x2eea5c9c1ff05fe 0x1a7418b4bd18abe 0x2f5634e831a97a7 0xe8c1eb82c10ddd)) (q (w 0x185c264868497af 0x1c4e389800297b3 0x60c0c2808d16b5 0x19c21841b7836e) (w 0x2f6e1718af896b7 0x2ece1d28bb30659 0x22da043c0871725 0x2e4e08a812917a2))) (q (q (w 0x2f3e1bd8bcf07a9 0x2cbc0434bd192fe 0x2eea043c3bf1376 0x2cbe08a8129171e) (w 0x4944d0898902b9 0x2be24c4cbb10256 0x2f761ec83d7074a 0xf645ee837b12f1)) (q (w 0x21e04382cf03fe 0x93a5efc34f0779 0xcb43328be18cba 0xd545f1c6ab0dde) (w 0xee452d4be58766 0x2f9e0b18aa294b7 0x2f9a5f4c22d0635 0x6841fb809f02be))))) (q (q (q (q (w 0x1fac3a785b1034a 0x168c2428835104e 0x25b421187c30f8e 0x113c203860b09da) (w 0x24d44b984c9088e 0x6825f3c8d11266 0x1d3c26f84d902f2 0x1f1c41a88270f6e)) (q (w 0x13cc1f884e90f86 0x2f9c2f4844e97d7 0x157c5f589490992 0xb1c1964be7872e) (w 0x1b041dc86ef17db 0x2f9c4b14bef8d56 0x4c5f4820f0062 0x5140958a910636))) (q (q (w 0xbfc49a8115027e 0x226c0f588b90366 0x2f9e0fe885903ee 0xbfc19982c30661) (w 0x12c02284a697e3 0x119407386670022 0x14f42c9858902e2 0x11632086cd0a82)) (q (w 0x56418d80270462 0x129e14681f703d6 0x1f943f587ff16e9 0x17bc3e187cb106a) (w 0x23c0bf4b758b46 0x1eac17e845502c2 0x1c243ed881f0ee6 0x22c01041618e1e)))) (q (q (q (w 0x1a3c0b0800307f2 0x2d1412c86d90caa 0x207438c83c90ba6 0x1e1c3fc88370e92) (w 0x20c441388170f1e 0x1fb43f787f10fea 0x168c2f783970b5e 0x9fc26a8b8482c3)) (q (w 0x1d1c3f5876b0b5a 0x1fdc38788350fb6 0x85410885d30006 0x139408e816104a6) (w 0x119428f8b7509da 0x1064341863b0c8a 0x101c01a855f0992 0x1a120b0c5a30bde))) (q (q (w 0x58420e8629097e 0x25d44b9825112c6 0x25b44688933126a 0x1b342c9868282c3) (w 0xb2402b81610c82 0x92419582bf0596 0x129c074814b1342 0x2fc434886950d5a)) (q (w 0xabc5f7898117ce 0xd7c1c28373051a 0x24d44ba830904a2 0x25fc043891905fe) (w 0x226c0f588b90366 0x5860fe885903ee 0x191c19986910d9d 0x2fc4146417f96d2)))))) (q (q (q (q (q (w 0x135634886c50833 0x5fc11886410d9e 0x1b5c0bfc2ff062e 0x2872384c97504a2) (w 0x2fbc19986cf0766 0x1c244c086ab0d82 0xc6418b810d027e 0xbfc4ba81eb02c2)) (q (w 0x6da0b0c97f010e 0x12c4256859f0a5e 0x1d1c3ce842f0952 0x157c27287c3106a) (w 0xa3415783b71172 0x25cc1af838506e6 0x12b6468893312ea 0x1b3c15386410461))) (q (q (w 0x12b4384c3170963 0x25b420685f509e6 0x1a4435586ad1302 0x1244a48ba90656) (w 0x16442c889b131a 0x3a408581051342 0x2a440ab815b1762 0x9444bf81611722)) (q (w 0x26220b0c2ff126a 0x58416c885903fa 0x5860438919126a 0x24342e9840716c1) (w 0x97c48980670b46 0xb6648882370496 0xa6c264863b0d05 0x2845f5808d121a)))) (q (q (q (w 0x245c1c88a430596 0x83c48a89091186 0x3bc5d08aa2811b 0x121426e82390db2) (w 0x108c29785d30b9e 0x132422386cd080e 0x16bc48683f70c76 0x244c2d18bc50b62)) (q (w 0x23419686910d5a 0x1d3c3e887ff05b2 0x1d843b687b70fd6 0x1f2c41a88270fca) (w 0x2eec27487c30f8e 0x246c1b9828d09ea 0xc6c556820f0062 0x230c48b890b06be))) (q (q (w 0x4c08a89151212 0xbfc5f489110bf2 0xc642af88890366 0x2f941c6408d85fe) (w 0xdcc5f7828c8473 0x245c1288aad0472 0xbfc18c834505fe 0xb662d185d08473)) (q (w 0xb6448986ad1771 0x1ffc05083910dba 0x1f2c41387e50e9e 0x13d45dd84e90f8e) (w 0x2ab448d8373051a 0x245448488c3122e 0x2fa44888013022a 0xc642af888905fe))))) (q (q (q (q (w 0x2474046825705aa 0x7f40a2884b0472 0x17e409488a703ee 0x26845488be91222) (w 0x21c17f890b0256 0x2a445c88161068a 0x5841a282ff1216 0x1ab4199408d810e)) (q (w 0x1a44253838c8473 0xcac198869f069e 0x2fc45ef44858092 0x1a5402244a78666) (w 0xdcc1468bf10d22 0x7dc0f589171216 0x9440ac80270462 0xbfc18c831b0546))) (q (q (w 0xccc34a80e6808b 0x1141c6834f06a6 0xc6418d82a303ee 0x1214008404585fe) (w 0xc641518027008a 0x245c12881590636 0x1160fb890b05fe 0x18ec3208b751221)) (q (w 0x137429786cd06a7 0x13943e188350f6e 0x157c27a8057080e 0x1ab419589130592) (w 0xd145f882490d22 0x1214553817e890b 0x229c48b8251090b 0x268448d86d7068a)))) (q (q (q (w 0x114074810d0296 0xd140f5808d1216 0xc6a022c161010e 0x27ec48d44ad9602) (w 0xbfc5b88317054e 0x245c355833314b6 0xd14022869f923a 0x116046808702c2)) (q (w 0xfac56a86410b85 0xedc453855f13a2 0x3a448b8315154e 0x170e4868913081a) (w 0x1c2236cc8230d61 0x246c2e1c2ff0b86 0x1a4c35586ad123a 0x1245d4832b0d22))) (q (q (w 0x2eb408289a1131a 0x2ec4022815702b6 0xd1448582ff011a 0x116043825102c2) (w 0x112046cb030859 0x2f0c4a440459446 0x1b763c7878c82c3 0xcb2384c3970791)) (q (w 0x2fac356824b0722 0x13645e2817d1226 0x1edc1078aa70bae 0x20d418d83191112) (w 0x13a448d87c31622 0x2fa42af891115aa 0x4ac0a18a91114e 0xbfc27781150252))))))) (q (q (q (q (q (q (w 0x6ba3a3c9171216 0x1d261db832b058a 0x157c453876183d6 0xaf4195476b8a92) (w 0x199c3418a430edb 0x150429e858f08ca 0x1dac27283530d9a 0x1a443568913081a)) (q (w 0xc64553837317e2 0x242c17f84ef0636 0x27dc2fe8747122e 0x144428989190aee) (w 0x21c48d8087008a 0x9440c9848486a7 0x163c34344858dae 0x191c11586d50c52))) (q (q (w 0x934553828d062e 0xccc1988bf10762 0x2d54146476b85fe 0x2fc43b583b1154e) (w 0x161c368476b8666 0x9240278aa7035e 0x1a4c35685c30656 0x1214453876b0d22)) (q (w 0x17f43a3891704a2 0x144c48c857713ee 0x4340a680e90a22 0xd4c4d08045029e) (w 0x21c48d80871216 0x121652d833286a7 0xc5c4fd8143054e 0xbfc5f78aa70632)))) (q (q (q (w 0x168c2e945c38d56 0x246a3c6c40d0e8f 0x245c1a9891d0b86 0x2faa1a9c087008a) (w 0xe5c44d89630372 0x22e45888be90abe 0x4a409581431522 0x1eae49a82ff022a)) (q (w 0x9c342859502a5 0x144428982310c52 0x1b342c786828b2b 0x16562ca86410c53) (w 0x16523e1c2c7057a 0x1f0c19582bf0596 0x2a9c5f886910d5a 0x944256831b0632))) (q (q (w 0x170c4c087ab05fe 0x15dc4da897f12ea 0x1a0a2cac5130266 0x12742cd87c38d96) (w 0xb2c02b841d0932 0x1ab419582c9057e 0x15e5538bf10492 0x5fc3b586910961)) (q (w 0x268417f8057062e 0x16540a6810d029e 0x25fc2e189810f56 0x24d44ba851104a2) (w 0x144c0998577136a 0x2fc456084a680af 0x12120bfc2ff0632 0xd1402b441d8d56))))) (q (q (q (q (w 0x116043804506a6 0xc5c0fc802d16a5 0xbfc1bd8bdd0632 0xb3c43c887d00af) (w 0x164c5a58330810f 0xa9c36786d50d22 0xb41cf83a5051a 0xc6418b83d303f2)) (q (w 0xb3c128837b17ba 0x21c43e82ff10f2 0xea43558332810f 0xd24043886886a7) (w 0x1a2043c0450452 0x114434822904ae 0x2a9a034c0871232 0x1bba242c2ff17de))) (q (q (w 0x1854119459595b2 0x7c409880db0636 0x2d3435983d700a2 0x9445ab80c50d4e) (w 0x21c0228229059e 0xf4a119c06905fe 0x15c4bf476b859e 0xf4a02bc2cf12ea)) (q (w 0x9441198057169a 0x21c0228229059e 0x384350405780d2 0x1eae48b8b808467) (w 0x157c5b181b317a1 0xc5c152831901d2 0xe4416782ff0232 0xe7c14683a71172)))) (q (q (q (w 0x21ec4ba876b074a 0x1dae1a9898116ae 0x4440058b67049d 0x2d6418c83d903f2) (w 0x3143538bf11706 0xbfc02b80690ed6 0x11411482cf04a2 0xe841eb4057810e)) (q (w 0xfc412d406983e2 0x21cc20685a30f1a 0x17a45b3861510ea 0x316028832c810f) (w 0x8dc1298b971789 0x1854043887510e6 0x8a62f486a716ce 0x26d2129c5d9049d))) (q (q (w 0x1acc35a84ef0452 0xd1443d86a70aee 0x15c1a1804505fe 0x15e27984e8808b) (w 0x2e52114c8270ff5 0xdfc1b7828d074a 0x15dc52e88f104b7 0x11419f8901068a)) (q (w 0x2f94095832e8bb3 0xea4171828d060a 0x1764482476b853e 0xa322ecc045067e) (w 0x23c23e5c37f06de 0xd142bb8a5d168e 0x1764022833f1202 0x25d412d897e8bb3)))))) (q (q (q (q (q (w 0x240c19b891903fe 0x25fa3e8c5d9008a 0x26345a447e58f96 0x13bc4a483eb080e) (w 0x13744cf84e109da 0x20d441387b70f8e 0x3f4050874d0e9e 0x150429e889b08ca)) (q (w 0x25cc36a852f0a86 0x2344499893512ea 0xba4150885912fe 0xe7c1d2828d051e) (w 0x1f441ec83d50722 0x24640ff89750abe 0x4540228903066e 0x4c09488b9024a))) (q (q (w 0x2862ec89351522 0x13863e582c11625 0xf5a276c69b0ddd 0x26041d483d50ed6) (w 0x7fc4ba82510142 0x11448183371232 0x1db41eb40a18bb2 0x25d43f2474f874a)) (q (w 0x7fc050876b8e9e 0x11448183371232 0x7fc4ba8b470bb2 0x11448183371232) (w 0xb8c3e540a18bb2 0x24644ba897f0edb 0xf5c0228903066e 0xcdc48c81ff07aa)))) (q (q (q (w 0x176448180a1064e 0x2cf41464327808a 0x25d41ec83d5073e 0x284348874f0ed6) (w 0xcdc48c81ff064e 0x2862ec80451206 0xcaa193c40d09c9 0x10345a145d9874e)) (q (w 0x2823b5c8f709e6 0x1e3c3a840a18ef6 0x18543b588fc8ea3 0x219c1a489028ed7) (w 0xcfc19e887a8f8f 0x1daa3e3c7c70fa3 0x9745a086b316ce 0x114353834300c6))) (q (q (w 0x11405087c710ce 0x95c04386b280c7 0x2d0443784f31376 0x1143e383370d4e) (w 0x1160508063067a 0x5142758407088d 0x199456c4063822a 0x1e4a043c6f50de2)) (q (w 0x2861fd8455155e 0x95e17f812913c1 0x9765ee8bdb168d 0x1dae1bb82eb07b1) (w 0x2f3434d86330d9d 0x1e4e1bd83d50632 0x1bce37986910de9 0x1bd64a583f112c9))))) (q (q (q (q (w 0xa9601582a50461 0x2ca2166c4a50599 0x18d433647e5809e 0x108e1f284228cdb) (w 0x107a2d4c3e90b51 0xf9c269441f87ca 0x10161f1840489a7 0x100a200c3e30801)) (q (w 0xf94210440387c6 0x194631986508843 0xcca3f6c63514f5 0xf8c57647ef8d4e) (w 0x1fd608589908fe3 0x18fa31ec62b0c79 0x82411d463f8c56 0xbf610582fc8477))) (q (q (w 0x10521fdc3dd07f5 0x81c10d441587be 0x196e316865a8437 0x169232cc62d0cb1) (w 0x4bc51c45a58c5e 0x1fee0398a768fef 0x2cea40ec4f11565 0x17b43c648278d4e)) (q (w 0x24d61c28b548f1b 0x2a324c4c9b31371 0xf8c53e498d85ce 0x26862788ae29323) (w 0x19224dcc6ad15d5 0x13c45284649850a 0x28761f28a529377 0x2b0251cc62d16f1)))) (q (q (q (w 0x1c3c0014a5197e2 0x1c1e38380028e1f 0x82001c70d0005 0x1ca406c40218e32) (w 0x9fe3b3827e81b3 0xbf214dc76f0535 0x1e9c22a42fd8ee6 0x1c663d484548e1b)) (q (w 0x1152394c7ad08a9 0x1f3c29344558f5e 0x16963f485a48a4f 0x1d32347c81b0d1d) (w 0x20d4293474d906a 0x1a3e418868e8a4f 0x1d2a392c8170e49 0x1e3c393474b8f1e))) (q (q (w 0x863c780208e4f 0xa6a06cc78f01b1 0x20b4396429b8f1e 0x1c36416870c8e5b) (w 0x1c1a3b3c82f1009 0x20bc13f4707905e 0x1c66417871884ff 0x1e623adc81f0eb5)) (q (w 0x2044407476f903e 0x1e3e40887948ee7 0x1c3a001c8110005 0x1f6c394470f8fb6) (w 0x1c8e3c187228e53 0x1d7a3a2c7830e89 0x1e0c3aa475f8f06 0x1e0e49880108eab))))))))) (q (q (q (q (q (q (q (q (w 0x421f3c3e70021 0x231400843e387c6 0xf6e1ed80108f2b 0x421f2c3e50021) (w 0x118400843e987d2 0x1e6646e801088c3 0x423d3c9290021 0x242c00847a99242)) (q (w 0x1ebe49c80108f5b 0x423e7c93d0021 0x21b400847db925a 0x201649280108fd3) (w 0x42407c8f50021 0x22340084811909e 0x3e00784648023 0x1192004c00908c9))) (q (q (w 0x8342d2400d801a 0x16964dc832a88cb 0x2a2a40bc4f11639 0xf2c270481b8df2) (w 0x13862f68bc48797 0x207e09581250f59 0x2502416c2130b65 0x8c2417c5fd0bf2)) (q (w 0x20c618d84ad004e 0x24006800f1489 0x263c2d7483592ea 0x13241ff844e909f) (w 0x4941f1486d8c2e 0x494522488d8256 0x1ab42f148c58256 0xe2a47ac24511bb)))) (q (q (q (w 0x1b3434386c505ce 0x242e30c86410daa 0xc62490cb310659 0x1a6c36484ad071a) (w 0x894181831a924b 0x24b652d8a349253 0x24c626486250899 0x18ac149846f1441)) (q (w 0x23f2237c5af0b62 0x19fa49cc8f7081a 0x241249ec60d0cba 0x156439449b98676) (w 0xfc44a64a538aba 0xf942254a7792ce 0x29ee092812b111a 0xbfc53ec2230635))) (q (q (w 0x2bd435683309517 0x17ac3d48943060e 0x1bec4c14a8d8bee 0x2ab627a84e89523) (w 0x2abe47b85f711f5 0x9dc19683b31485 0x1974306899704f2 0x265a560c2450d56)) (q (w 0x1e62571c65d0c1a 0x203a575c12b024a 0x1782576c12b024a 0xf5a57ac65d048a) (w 0xf2e3e583cb075a 0xf5417082e91779 0xe941eb4b0187b2 0x2c043e582e11607))))) (q (q (q (q (w 0xf2e1e583d49623 0x274180802d062d 0x24d415f828d013b 0x2c763c983d907aa) (w 0xa9618f82a50321 0x1bc2594c9e309bd 0xdec58e4b3b8d82 0xb41538230963b)) (q (w 0x1b4434d83170632 0x27418c4b3d8daa 0xb84146409d8602 0x15345344b4185d2) (w 0x2d0e1808bc094d3 0x153453489cd0afd 0x3a426f49cd8a62 0x2d2e29884d89693))) (q (q (w 0x1536298854d0afd 0x2d361d383a91179 0x15fc38bc7170fbd 0x11fc174809a96a7) (w 0x11fe24086d085d3 0x24006800f0f59 0x2400687ce96ab 0xe643724b5792fa)) (q (w 0x8342d788ca96c3 0xf7426c4b63840e 0xacc15a86e696e3 0x1c34401863e8567) (w 0x1c343d84b758c56 0xeec59d47b1896e 0x18d41638aa696f3 0xf4c1bb80869703)))) (q (q (q (w 0x10c2e94b858752 0xad415882d8972f 0xdec1bc889c8563 0x2ea61bd8b6e9743) (w 0x2bba5cbc041172d 0xd4c4c14bb186f6 0x24ec4ee892a9773 0x16ca4eec9371212)) (q (w 0x1b825e0c46d08e2 0x275a5e1c6310c5a 0x16b25e2c3930d7e 0x13343404bcd88e2) (w 0x2f6e2d18b9697a3 0xf8a5efc63b0d99 0x191c1184be58062 0x2fce018840497cf))) (q (q (w 0x24007800d0f4d 0x2fde56d882897eb 0x67c0d2834d02c9 0x2fe61c886e4869b) (w 0x246a5aac91716a9 0x18bc2d64bfb8dfe 0x198c5504bfd8c56 0x300632389fa97ff)) (q (w 0x2741464c03870a 0xb441698a72980b 0x198412585e085a3 0x2e14175808685a7) (w 0xf4a5c2c6ab0752 0xe9c1e94c07874a 0x160c3d084309813 0x300c52d86f08f43)))))) (q (q (q (q (q (w 0x1afc3724c0b8d82 0x30121c9ca210726 0xec41464c05954e 0x151429f8834981b) (w 0x304636286d2981f 0x1652609c3a3010d 0x165617582e30746 0xf4a60ac6c31069)) (q (w 0x130c41a4c178722 0x292441a4c19897a 0x307636286ce9837 0x2b341c3823115dd) (w 0x2bbc5ac8230983f 0x308e33085e49843 0xa3455386470d9d 0x309e0068be4984b))) (q (q (w 0x2d5e4be800f16ad 0xa32614c2a715dd 0x25f2171c2eb05c6 0x30ae31a86390dda) (w 0x442616cc030745 0xb8c1e94c2f830e 0x2904202844a9863 0x16a631b85a89483)) (q (w 0x113622680290889 0x2ac457783870221 0x11fe23f89fa9867 0x1b3a61ac4851841) (w 0x121461a8c299852 0x2746184c358d82 0x2bfc5f383169863 0x2f9e34886970d9e)))) (q (q (q (w 0x1efe3f987bf09b1 0x247a3f9c20f0635 0x30de1ef83dd0856 0x2bd261cc23d0659) (w 0x3d426d4af58c1a 0x127420f4c3b87f2 0x3942694c3d80a6 0x31062a988a2987f)) (q (w 0x23b2621c7e31051 0x13641f585bd0c82 0x42c5474c458d26 0x14dc4768885188f) (w 0x17a42f588e3188a 0x1ab447287bb0d62 0x13c4412811910ca 0xc39981208f77))) (q (q (w 0x136426e801d01a2 0x311646d88bf0266 0x312634b810b14ad 0x312e3488b4f17cd) (w 0x28e2585c5031615 0x16bc2d6829107ee 0x2f6434188e30c76 0x10342e488df0992)) (q (w 0xf2416784f509ca 0x22fc34486df0d7a 0x263c41586dd11b6 0x268c5e289931046) (w 0x194c625835f1042 0x2e7c007817297b3 0x237c2b485650a22 0xb1420681af0352))))) (q (q (q (q (w 0x4a427a832b09ca 0xe441cb88a303d6 0x268c4c98bd90dca 0x2a9c1b98c491042) (w 0x1a125ecc8e91896 0xaf426485d10bd2 0xcac46f82371702 0x4543448391081a)) (q (w 0x13a437086e709ca 0x268c532899317b2 0x23944748aa71042 0x2f6662584f50d5a) (w 0x2f665ec86a711d5 0x31262b484bb0b39 0x6b40d582c90161 0x288a0d5c45d0aca))) (q (q (w 0xdec4764c4d8a22 0x298e27a8a62989f 0x23a41d287cb168d 0x414038879898a3) (w 0x2e44575815702b6 0x314e19d88d705fe 0x14446298c5111b1 0x572628cc4d11d6)) (q (w 0x23b262ac079021a 0x1aac5894c5198a2 0xf543b683d698af 0x31444768c5311b2) (w 0x3134475851111d2 0x23b43e185968edb 0x182c211849d093e 0xb3c264844f088e)))) (q (q (q (w 0x1b7437d87088f87 0x18c24287cd11de 0x1f0c1af88e90992 0xc64575831b0062) (w 0x23ac27a814505fe 0x228c0ff88d91446 0x4ac28881b303d6 0x1b42031c8ed027e)) (q (w 0x27cc53147098b12 0x154368852f0b26 0x4341de879906b6 0x129c074814b020a) (w 0x23a40bf8bf1065e 0x23b446b806305fe 0x288c47586fb0dae 0x7fc46c851103d6))) (q (q (w 0x17ac5a788e28f87 0xb2c53649f38d62 0x17a42f5832b11c6 0x4343cc86b10492) (w 0x1b32536c8d7020a 0x5c429e8c4d8c82 0x1c4418879901ce 0xdcc536815900f2)) (q (w 0x13d45ec89f3154e 0x1a5435688e50abe 0x23a437d87c30d22 0x7fc46c8a2311d6) (w 0x6cc0f588a303ee 0x235c03182ff0a22 0x121461447c391da 0x1f0c477892d0d82))))))) (q (q (q (q (q (q (w 0x235c17f806311da 0x236451188eb0676 0x23a4288876d03fe 0x24b415389fa80c7) (w 0xcba3b6caef05fe 0x1a443628bf1077a 0x1db425887c385fe 0xc645778aff027e)) (q (w 0x7fc0f582ff11d2 0x27ce2af8bea8963 0x4fc5758be911c6 0x29b60d982ff022a) (w 0x17c42af8bd90d61 0x23ac47286fb0a0e 0x29b45f886a70d5a 0x2a9c24288ef072e))) (q (q (w 0x228c44288d90962 0x6cc0f581f703fe 0x17c435844b191d2 0x1bec3568bd911ca) (w 0x2f6626986a094db 0x41404e853d0b6e 0xef457786cf0da2 0x2fc419784a702fe)) (q (w 0x129e3e182ff11d2 0x16de3538a6d11d5 0x64c1df84f3094e 0x298a253c8ef0abe) (w 0x1bec2f886d30a5e 0x23ac4728aef054e 0x1a9c3568aa7051a 0xcc41db83b10d22)))) (q (q (q (w 0x1f0e17f88e90656 0x238c0d7822b1819 0x299427287470a92 0x17c435888211326) (w 0x144c20688eb0df6 0x2a9c0ad88e515de 0x924024824d009e 0x4343cc87c3046e)) (q (w 0x13cc47480e9020a 0x15243a447c38962 0x294418c85b7154e 0x23a425388a30f86) (w 0x12c427988ef05fe 0x264c2a484e4894f 0xedc0558821035e 0x103445188470d62))) (q (q (w 0x23940dc81cf0be2 0x2a9c356888511d6 0xc640bf8a8f0a26 0x13cc17f88e902ae) (w 0x16de25384b1077e 0x1f0c44281b91145 0x129c1e385b70216 0x129e03188df11de)) (q (w 0x1db22dbc8e904b9 0x16dc46c84a7090a 0x18c46f84b111d2 0x6e41cb89f2894f) (w 0x221447188d911de 0x2b345f48ba90b86 0x2bac451810d1722 0x12c425381150252))))) (q (q (q (q (w 0x18c46f88e905fe 0xea435583ca80c7 0x96e12d8b468797 0xcec46c84a783fe) (w 0x18c46b877b11d6 0x20ec373406391d2 0x2fa457583328963 0x23b22dbc2ff1662)) (q (w 0x141c358406380c6 0x1db624c841e8b87 0x1f0e354865d0b29 0x169c3568049178d) (w 0x17c42fb88e511c6 0xcc4024815894a3 0x15fa5c8caeb14db 0x10344f54bc7950e))) (q (q (w 0xf4c33989fa981b 0x30a658986650f96 0x2c62621cc430d61 0x3102628c8e90796) (w 0x2b3a620cc5103d2 0x314e3ef8c5193c6 0x140c0fa88851616 0x23b412d88e11882)) (q (w 0x2dfa620c06311d2 0x316e08a8c598a6e 0x211c084807502b9 0x228c0dd81c5110a) (w 0x31760d98aeb0252 0x211c12780ab0351 0x6ec0e886ad1146 0x37406f8885065e)))) (q (q (q (w 0xcac02487990206 0x31740ad8157175a 0x1aac6144c5f8366 0x310437c88ef11da) (w 0x18c4708c5f11d2 0x2c642788bc69883 0x318651188ea98bf 0x23a412d4c419882)) (q (w 0x319629b8b5298c7 0x6cc0fa8b151109 0x140c37c88ed18c6 0x228c2aa8a2311d6) (w 0x31041d483a711de 0x1eda58ac06311c2 0x185435b471d8e3a 0x318e4c989849883))) (q (q (w 0x2c5446c833b18c1 0xdf45eb873c962b 0x228c2a98bc697af 0x140c08a812918ba) (w 0x42c54788ec98bb 0x1a8c4774c6191ae 0x3182633c6fd0d6a 0x1a8c62f4c61962a)) (q (w 0x14dc08a8c4118bf 0x154c6064c4183a6 0x56403f88df1536 0x23940e985371882) (w 0x1d43cc4a9b975e 0x55c0ae8123024e 0x2a6c4518c0d83ce 0x79c093815a9537)))))) (q (q (q (q (q (w 0x186c50b4c4180da 0x154c4f5840d11be 0x228c5d788e509e2 0x43408287991882) (w 0x2a6e0e985371536 0xfc435b862111bd 0x1f7c4f184d90d4e 0x14dc27885530afe)) (q (w 0x211c54d88e303a6 0x2c5446b8c61110a 0x1e6254dc06311c2 0x3104606810d020a) (w 0x211c54d88a3175f 0x271254dcb1511ae 0x16142bf84b50aa2 0x13c426e89e30fbe))) (q (q (w 0x27160e9853701d2 0x317c418811502b1 0x1ae435a86150d2e 0x23844e281d30a6e) (w 0x235c630888500c6 0x23b24e2ca9b162a 0x1d40ac4a9b9552 0x1d65d6810d040a)) (q (w 0x74c2a98c431615 0x238444288a30a06 0x10c4f18c44981b 0x2c2c4f58bc70fbe) (w 0x64c28185371632 0x2c945c84c4184ae 0x16dc54688e2964b 0x564554820500fe)))) (q (q (q (w 0x2c943cc810502ae 0x154c58587df13c6 0x140c0e988e917e2 0x317403a88a305fe) (w 0xefc47088850a6e 0x1eec5e34075981a 0x1d42a98b0b0fc2 0x23ac2818c411146)) (q (w 0x14dc58a88d7138a 0x221403188e103a6 0x319c475407598c2 0x18c47080750dfe) (w 0xdec30a8be680eb 0x16de35c86b511da 0x30b44fd86411861 0x23bc47689c586f6))) (q (q (w 0x16dc47586f9151b 0x23a44e24b2591d2 0x1dac1d183d4938b 0x228c5d788469723) (w 0x2ab25d7c1bb03a2 0x45409388a30aa6 0x237c2f888e4981b 0x27164e288ec9863)) (q (w 0x2c5446b807511b2 0x43459f81589883 0x1e640828a24988b 0x2942512cc4f188a) (w 0x1f8441286b10bd2 0x211c46f84b50b0a 0x140c0ac806d00e2 0x3a42818b5280db))))) (q (q (q (q (w 0x2c945d78a2500da 0x2f1a036cb190a6e 0x310403681151632 0x236459285370a06) (w 0x31844428baf00ea 0x18c4708b1511ae 0x1b42db88ea80db 0x2c5446b807511b2)) (q (w 0x1d612b88a280db 0x23842c2cb190aa6 0x2c7447645b780c6 0x4a45904a2591d2) (w 0x18c47086ff178e 0x1b428a88eb09de 0x2f542e04a51822a 0x17a4512822d162b))) (q (q (w 0x278c26c83eb1776 0x2e42512c4e90f8a 0x1be447788ed06f6 0x16dc52888d9144a) (w 0x23844748153022a 0x145447584ef00c6 0x23622dbc07900da 0x23a437f86f9151a)) (q (w 0x4cc1df834a944b 0x2a36266820494a3 0x5dc52881210326 0x1cbc3be872b0202) (w 0x17a438387030892 0x137435883eb01a2 0x10c4f1882509b2 0x27ac3ef87e1080e)))) (q (q (q (w 0x236c45f8bc70afe 0x289418484ef0266 0x2384036851511d6 0x6cc03c801300c6) (w 0x18c47085850b6e 0x23b454788848b6f 0x23842db8a518a6e 0x294447045b780c6)) (q (w 0x12a42244a5180c6 0x15ec2f483eb1643 0x278c3ee8bbb09b2 0x228c3e289930aa6) (w 0x4540938053181a 0xfea592c07102a6 0xc623c8c7030f22 0x2c943cc8303189e))) (q (q (w 0x13bc28a88eb144a 0xb3437b4baf91c2 0x1b45288bae859b 0x1c1a5d7c5b700c6) (w 0x1df426c84dd003a 0x47c3ef834b13c6 0x154c5e3857f023a 0x2ebc0d981e91146)) (q (w 0x4cc46d88bf077e 0x23ac512830909de 0x18c470806d0a2a 0x5dc5464baf94a2) (w 0x1cac09081010326 0x1c1c38184490e5e 0xfac00e80d10bd2 0x209426c84dd0d62)))))))) (q (q (q (q (q (q (q (w 0x1f84203804313c6 0x2f1c2bf89eb0fbe 0x6cc47088db117e 0x23ac277813302a2) (w 0x2fc454d41518a2a 0x5fa546c8e90d56 0x1cbc0908a8d0f76 0x136426e801d0e0e)) (q (w 0x1f7c3f0804313c6 0x76c5e3857f13d6 0x1e6403f80cf108e 0x16140a88b2502a6) (w 0x29445d788d915d6 0x236c45f88e90b6e 0x289418484ef0266 0x2384036851511d6))) (q (q (w 0x16142bf415180c6 0x278c3ef8a2503a6 0x42c442853709ba 0x1454475806311c2) (w 0x1b4277815101d2 0x32c17480c68b6f 0x211c4518449014e 0x101c0e881bb0952)) (q (w 0x2214272857f0af6 0x2b457c83d4814f 0x154c45183af035e 0x236405385491632) (w 0x278c4c987df0b6e 0x298c26e85e90f6e 0x41444287990a6e 0x50c0a7810d0216)))) (q (q (q (w 0x28940a880e9029a 0x13bc03188e111d2 0x2b6036851511d6 0x13c1628be10ded) (w 0x27844ef81af0d36 0x1aac45181e90252 0x154458c8553169a 0x93a0a8c8e10a92)) (q (w 0x6a419782c50d5a 0x6ec45183a70656 0x40c06e80df110a 0xb8c1e841a98f32) (w 0x924502873d02d2 0x23a41d3832b009e 0x32e17980ca858b 0xa345a080930199))) (q (q (w 0x13c054832b073e 0x228c0e288470196 0xbc0d480a7058a 0x15ec20384a90892) (w 0x264c3ef84e50afe 0x13742f487b713c6 0x3a40a1814f14c6 0x145447584ef11d2)) (q (w 0x1e5c24884148127 0x3fc4d187070dce 0x15fc5a980430fba 0x23bc0e289cb178e) (w 0xe441d383a91146 0x22fc2e386ad065e 0xe0444240a791b6 0x17ac53180fd11da))))) (q (q (q (q (w 0xcbc34985c111c6 0xa0454c83a5045e 0x1e6418388d7049e 0x172435840a991ca) (w 0x1f844d188250dce 0x7142bf89eb0fba 0xe441d388ef1146 0x2394054832b16be)) (q (w 0x110403f8847014e 0x54c06783070886 0x235c2128aeb0f32 0x14544758093164a) (w 0x128405940a789de 0x31c066844905c2 0x15ec04883eb0952 0x1f74442884709b2))) (q (q (w 0x3f42f481c513c6 0x2eec45187c51326 0x4a42748b7f178e 0x29c03c8153022a) (w 0x23ac2778093164a 0x2212048c8d70a2a 0x6cc0fa857f18a6 0x13bc47081510122)) (q (w 0xea4614409191ae 0x23b4053c6ab0127 0x23a437c88ef0153 0x22140fa825a8167) (w 0x2cc048853711da 0x2b446b833b11b2 0x2384474851511d6 0x6ba048c06d00c6)))) (q (q (q (w 0x1a6c16640ad8162 0x228c1758a308163 0x152458c85531826 0xfc44f340b391d2) (w 0x14dc07e84b511c6 0x2214423861511ae 0x7d40fd86b31752 0x23b412d81b3029a)) (q (w 0x145c47486a70166 0x2384036809111be 0x264c02b40b380c6 0x32e30488e4818f) (w 0x1b9441c8a9f130a 0x1b0435988ef0dfa 0x2afa0a7c6910d76 0x180c471815187e2))) (q (q (w 0x261447286a50d66 0x6a63ef87dd1326 0x228c32383b70519 0x2384474857f038e) (w 0x236403684ef00c6 0x1f144c242c58166 0x18241f88abf11ca 0x1a8c32086b311c6)) (q (w 0x6a416286fd11de 0x53c36786d10a5e 0x1b4277806311c2 0x2cc46c809111be) (w 0x1b403185170722 0x14bc5a942c58122 0x228c36880e9038e 0x1bfc46b83b10632)))))) (q (q (q (q (q (w 0x13bc03188e10676 0xd6c05988d900da 0xec445142cd86ae 0x18c470857f038e) (w 0x2cc46c806d09de 0x1bf41d988ee85c3 0x1b4429781a905c2 0xb141ad82cd11d6)) (q (w 0x1b4277806311c2 0x2cc46c809111be 0xb165b388e48353 0x13643db8993130a) (w 0x14bc32088e307e2 0x228a166c6cf0da2 0x53c4778397104e 0x2384166869b0d82))) (q (q (w 0x237c03684ef00c6 0x6a405988d90122 0x24403680630a2e 0x6a633786ec829f) (w 0x1b0435189fb0d66 0x235a166c5491632 0xb34475833b0b0a 0x236403188e1029e)) (q (w 0xc442d8414f8166 0x176c2f042cd89be 0x263c16642e18bbe 0x154c2c142cd93c6) (w 0xeec37842e9838e 0x154c36086a31146 0x18c47085491632 0x110e16687c486af)))) (q (q (q (w 0x238c4c283f10b46 0x17a4304861511ca 0x13bc47086a70d66 0x18c048851711be) (w 0x26f456f44a180da 0x23944718585930a 0x272a2dbc6090c2a 0x2394477840d0dfa)) (q (w 0x16dc35986a50d46 0xe1c442853703a6 0x145c1ab84a111ae 0x1b4277806311c2) (w 0x2cc46c809111be 0x169c2df406d829e 0x1ef45d585b08123 0x53e30a86b28167))) (q (q (w 0x2fb2036c06d11d9 0x14145e343578596 0x2a9c5f8811503b2 0x23b447482ff0632) (w 0x235c1a388eb0d4e 0x14dc03688650672 0x235c250ca8f110a 0x23b403688650672)) (q (w 0x15fc08a8a868b6f 0x2214553853717e2 0x7644748acd16b2 0x23b41a388eb0d4e) (w 0x219419c88d70a0a 0x319444245db80da 0x14142ed8799020e 0x235c0ec85b701d2))))) (q (q (q (q (w 0x16de03688650672 0x3a428281d916a5 0x1fba2edc06d10ca 0x31617f86a7018a) (w 0xa341ad86410da5 0x1cbe474822b17e2 0x12a4329861514d5 0x1f7441d85830dce)) (q (w 0x45427489931586 0x8ac52d88ef0e5e 0xc542ed852f167a 0xe4435381d911d2) (w 0x235c6198505018a 0xd1c47588ed0672 0x2c002806d10ca 0xce446b84a10b6e))) (q (q (w 0x1286476806d10ca 0x23bc47686151869 0x1a9c25086fd0d66 0xce41a388d711d6) (w 0x1286036886511d2 0x141631085190d69 0x30a22dbca650f19 0x13b45af45db985a)) (q (w 0x93a276c24b0cd6 0x23a4054472f80a2 0x1e62054c4a111b2 0xcbc19680db00a2) (w 0x1aec55e857e8f77 0xa9c36a86cf0a5e 0xe7c451828d0382 0x23a41c883a7074a)))) (q (q (q (w 0x1f8462587ba8fc3 0x2a447786f90a1a 0x128446c8bb11752 0xd0446b82ff15fe) (w 0x23ac476806d10ca 0x23ac1a088d7189e 0x128446c806d10ca 0x1a9430186b28153)) (q (w 0x45c08d87128943 0x53a286c45509d2 0x1aca3f0c6411356 0x211e35388258c42) (w 0x1ad42bb806d0a31 0x1a9c05486b30c42 0x26ae2a980a98152 0x2b624dec6a31675))) (q (q (w 0x296c37986f106ae 0x314129832c93cf 0x26ac45183bb0de6 0x23a45cc89e70502) (w 0x235c17f80a90a92 0xd1c47586a70672 0x94e036886511b2 0x17b44d5c3f1149d)) (q (w 0x94c58c4a058b46 0x2c6405442538152 0xebc59d88ec944b 0x2a42a485531146) (w 0xebe51286a304a6 0xe9c47785551145 0x313c1294a258752 0xebc475834111ae))))))) (q (q (q (q (w 0x2dba528c06d10ca 0x1eee17f8aff0f76 0x289458c86ab14a2 0xebc475834111ae) (w 0x1b443280a904a6 0x94e4c984ea8153 0x1a4436282a70831 0xebe57786d10daa)) (q (w 0x289608c855f16fd 0x44406d83af11d9 0x238447481f90b22 0x2dbc17f8aff0152) (w 0x290a528cc4f00da 0xf545ee8a6b873e 0x313c57788e914a2 0x1b542978a2494a3))) (q (q (w 0xa3445182a711da 0x23a41d283a7073e 0x313c5b780e915de 0x23ac03688650a12) (w 0x27144778a511446 0xcac15e824e8a13 0x7e4088800b01b6 0x1eec1ea83d30d5a)) (q (w 0xbfc5b78aff0a12 0x313c05488e100da 0x1eee5358aee8a13 0x137a451c4c90d0d) (w 0x4e427549c5974a 0x1e7c3e28139885a 0xfc42d1840d059a 0x185430488e311ca)))) (q (w 0x143c46f84ef0bd2 0xd0447580a911c2 0x1b4432850911ae 0xd0447586a70d66) (w 0x1b4432850911ae 0x144b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(16,130868728892618215167950853),(17,66497856775238581375541381),(34,1843241),(42,135253286338695),(43,188022797180950),(49,123706333667368),(52,8634089642526913167519),(54,11275542568),(58,9408654721493670101022),(67,1148553159809417388),(70,31435318265738591692029960),(72,1062977070912282788),(73,1148557009711087809),(78,1026924081684324520),(80,2150183033198643116711202311913476),(83,140204713001153),(84,11275083816),(86,4503205020737253030085446568378502),(88,631423777164660390964994629766),(89,12581147888163075162148),(98,136901949825159),(99,227055459966998),(101,1121524411595014184),(108,15975105562108967944211),(156,846850122625727631858994806809),(167,16712122597),(168,1878056576125435977),(176,614083549154545128489636921413),(186,544759509646406076895413289100),(191,76775866397561095762133140),(192,544742282195181601953025523740),(212,9408965512754550874334),(213,557139212270719285252192338054),(219,25942836127355921462632720756362311845709443399697),(269,10773132750418941878276),(276,3449191),(281,9224480046619869487251),(284,127006345175190),(285,1324083581899038726),(297,227055057289238),(299,140199880548505),(301,139103925969056),(302,128655813943456),(307,58337681405923517195878537),(319,14499618255385133416482),(321,2941269),(333,130870204740245898366582796),(338,564567155771003225575670390932),(344,13208337187768912715823),(345,14093889002891697856559),(354,136900472782888),(358,126034354072509867390173237),(360,122105418783587037975224354),(361,1108013067185963183),(364,13208364209916567396390),(368,9187586565073144701154),(369,128655813984433),(372,106390194929467784755159071),(382,1819486138784964626),(403,1540287703718494281),(405,12752044182),(409,135252682383510),(422,47525620721578901624694724067850338318),(425,140200686035094),(427,135255970693295),(440,1053946228801650845),(457,34894779011849069705544278768967055766617581781026),(464,1053948428495978655),(465,1148546560793501868),(469,7969862721992052097160),(471,9335106464568734818454),(485,1148557008905445536),(493,80273342496835),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(509,11953940561512800755716),(512,112163609419908),(513,125357748953220),(514,125358017388676),(522,12027736546106405347334),(524,9076852028844633587862),(526,1148546559988039830),(527,113263121064070),(528,126457260597382),(529,126457663250566),(545,103669226409639227658108981),(550,8560262142083443769477),(554,15053020595190753755202),(560,120406322233476),(562,1837524729771876418),(567,3969674219586581375372662935562599130225475618),(572,76171108339870595208839340),(575,1148557009979285692),(578,1148557008905412789),(592,16711999717),(595,1139539363686260889),(598,99517749108884),(600,15790989457674050715710),(617,14631461010),(618,9335183033458511675542),(624,3800484191129942917142),(630,9408947490106751041711),(642,1121531562783670424),(644,106115020161064),(646,465523892125557326702786892617929470451716),(659,15237560095721850101786),(678,106390195064580722116984864),(706,31133566534280437654290505),(714,9408947493957793226929),(722,1053969319149797526),(724,15436906723),(730,7084351434311667490839),(731,1860043277731438630),(737,1693423836756508745),(747,102767107283366575902031892),(748,106114013454486),(749,9408979023553231331509),(788,76473782534648618863501488),(798,200118431940684),(799,200118431744044),(804,8781695134059420057773),(808,1135037413527748780),(812,1648378493358686254),(813,1648386740299874350),(822,1144045712428351662),(839,229256362475570),(847,864790644324810816),(876,1873567821851328600),(878,3547457),(889,140203706269886),(890,138553767559237),(897,14351864145614343290884),(898,138551418675230),(899,14499438098204019703812),(900,9335178524913900683425),(901,14647012050793696116740),(902,14352044320389790793794),(903,14942159955973048942596),(904,3318039),(905,15089733908562725355524),(906,7748447747163028619411),(907,194069977038868),(908,14499618272979467206722),(909,3547445),(910,187473041489942),(913,3350799),(914,3481873),(915,3547409),(916,14942340130748496445506),(918,3186967),(919,1035923583082487959),(920,3252503),(922,139104060145843),(923,3350807),(926,1053948428361777309),(927,3547417),(928,3186971),(930,3350811),(931,13208337187768912887846),(932,999895335282401430),(933,3547421),(934,3383583),(935,106114617442454),(936,3547423),(938,3350817),(941,3252519),(943,3350823),(944,8302034728504513470614),(945,9408965512753745215647),(946,3547433),(947,3219821),(948,14610298719827390726178),(949,106115020202144),(950,114912388505734),(951,3252551),(953,3285359),(955,3416373),(957,16711950489),(961,129202415255684),(966,1612345298226061350),(967,3285317),(968,2028429149014349121198275170451460),(969,1139516820744831124),(970,80273342496803),(972,756685010740740136),(976,21269757543346214365297005674463756296),(977,3481929),(978,9150431836805820104824),(979,1026900988382969956),(980,900800198816596040),(981,864795044452089920),(982,864771401797632064),(983,138548264091780),(984,262470492148165809933201719312),(988,12544812889798481444884),(989,8633945526240131063985),(991,196269000294468),(993,1148546563343655089),(995,136351522684969),(997,1139539361538744494),(999,1143994578694602878),(1000,136349642825769),(1005,1035908187637710950),(1008,139104932896988),(1009,3514721),(1010,113260906021007),(1012,684627416702812184),(1014,1144045712428294318),(1015,136901949825174),(1016,125357748953253),(1017,99517748903973),(1018,869294245831483545),(1019,106114214781063),(1021,1040442026653720711),(1022,3481959),(1026,1008886589873487968),(1031,810728206269186100),(1032,657604719426961424),(1035,572010483688054813),(1036,227057339220018),(1037,4686017983608820858902),(1038,188025011970118),(1039,864775251229179968),(1042,16712122569),(1043,1121500772766572697),(1046,107598382910851808959569961),(1047,1026930674324283433),(1048,8412530547011919970441),(1049,3137877),(1050,1117012568181407864),(1059,2040009),(1063,15385071003414905503780),(1078,8449622214435878797445),(1094,108312164229252),(1105,1062977070509400240),(1109,711649014467035166),(1122,1116976830361927800),(1134,1044962122311188646),(1146,1044962122311188649),(1157,626466878999079603339101806748),(1168,623996135822102931948101140628),(1170,77078319289954831235776660),(1172,1031423831812767891),(1174,1148546559786713238),(1176,8302007721203017785480),(1178,139100369068205),(1180,1035937877538168884),(1182,1148547662855143593),(1218,1540287703919870025),(1219,1540287703919820879),(1220,54407307126829604659429416),(1221,846776247090651269),(1222,1071967223843987592),(1223,3416421),(1224,70730462455180858096132256),(1225,3383639),(1226,2810185),(1227,1071984270166614182),(1228,140204511707358),(1229,103668635803040358059900936),(1230,140204713017564),(1231,186923151335444),(1232,572010485164589076),(1233,3383679),(1234,1062970470419120180),(1235,130304208306228),(1236,1531279404549349396),(1237,31435797993684394764959764),(1238,1134995623226376222),(1239,8302007698110253547656),(1240,13208364209916567396422),(1241,977365239832772680),(1242,977347096280104984),(1243,140204712886460),(1244,138550545686593),(1245,4722803376017522294813),(1246,1148557009912316094),(1247,3468402265406323589140),(1248,9150310206077084893214),(1249,1121526064084385918),(1250,32644834507279763644121108),(1251,869283249036984350),(1252,1148557007965921461),(1253,38690312137562603112677408),(1254,38690312137562053356797984),(1255,188572150300692),(1256,544987236656513044),(1257,106389936675054051356319776),(1258,9150598458997050638366),(1259,115457101795697489711996990),(1260,1148557007965823149),(1261,2941271),(1262,1107954784411344960),(1263,140198873915542),(1264,140199679221910),(1265,3416405),(1266,2892117),(1267,9408947491757964542124),(1268,8597047484457519939624),(1269,38689205319407381657468960),(1270,7084351452459381538880),(1271,2793757),(1272,27807802878564067291856908),(1273,314467298048935734743797047318),(1274,103064505213886385210654752),(1275,8006751703237483102272),(1276,9371923354684687646792),(1277,140204713017532),(1278,6863004042621361627236),(1279,8412724170455587283040),(1280,7121168378863580069916),(1281,14462382474972792766470),(1282,3800484191129942917140),(1283,9261116804849248575636),(1284,135802303979668),(1285,8633945523490613739689),(1286,8006697660043565269044),(1287,106115489931424),(1288,67101249760377172994998414),(1289,1013430876934578336),(1290,8006589573650897764380),(1291,16712007896),(1292,13134635780416750518308),(1293,139103590645948),(1294,8523301094991663906948),(1295,8560320674033514651784),(1296,2150158270771006118241827568320546),(1297,2040024),(1298,119309965000744),(1299,106115624304809),(1300,846776247359185044),(1301,1148547662922252463),(1302,9408979015856314253487),(1303,1139548159443738805),(1304,1148524019664019609),(1305,8117436686676557545500),(1306,140200484683926),(1307,104464947265671),(1308,2576140873485644109582156943425570),(1309,631425893227580086235621040293),(1310,7305671843998910709895),(1311,1139548159443640477),(1312,70126110225834137407783044),(1313,1053947328648847525),(1314,1116972980930379896),(1315,139102986543292),(1316,139101979771037),(1317,2793781),(1318,2924885),(1319,31435797993684394429415444),(1321,14942340133497141215263),(1322,1071984270166769830),(1323,1139510223473713300),(1324,104465350074518),(1325,140203437580460),(1326,6641553030194527731764),(1327,725165861937872960),(1328,725165861937872926),(1329,576527279736979476),(1330,3383655),(1331,2941285),(1332,14093889002891899527230),(1334,74356907701464393149743239),(1335,1139541563179573424),(1336,140199679279254),(1337,14905446625006743552034),(1338,17114800344),(1339,1144039663100477509),(1340,1139548159779184797),(1341,70125667436395982534803588),(1342,815249400431542405),(1343,1044930232648499336),(1344,8560158544446727987336),(1345,106115624149152),(1346,1139538263033618601),(1348,38689205319405182097031190),(1349,99517144924293),(1351,139100368904340),(1352,1144052852475240513),(1353,905329639316308104),(1354,1143998428126150782),(1355,1139516820409262233),(1358,7969714102104837128325),(1359,3449175),(1360,1148557009711120606),(1361,2150158270771006118228631549427716),(1362,125906699329709),(1363,1139539361270243502),(1364,1139539360733315220),(1365,9408947493956987642009),(1366,188024609292310),(1367,8412616116501197168692),(1368,12148048020),(1369,1540300898059354182),(1370,103064763441275221303656456),(1371,103064763441275221303672900),(1372,1139539361270186141),(1373,107598235323386771133603881),(1376,1148546563343458440),(1377,3514711),(1378,103366241001619),(1379,139100368904339),(1380,14094442980832518856798),(1381,128654874362028),(1382,139100368904325),(1383,1531277205525930013),(1384,107598124629397786098835497),(1385,106115490078880),(1386,1026930679088717888),(1387,103065648925530853865095200),(1388,140204578291884),(1389,3514697),(1390,1053948427489239197),(1391,1531279404817907785),(1392,98966515687445),(1393,1148544910586355878),(1394,1135006622168555654),(1395,27808540622222377347088392),(1396,1026930678283411508),(1398,810732055700734004),(1399,12617949348),(1400,9076816013242425368754),(1401,8634116660276118233255),(1402,1148553160413692073),(1403,14610298737421724516418),(1404,1053948428361834670),(1405,7084401004151520624668),(1406,107900466719729889510457352),(1407,103366241173637),(1408,1053948428294553745),(1409,106114684674208),(1410,9335097462319832473764),(1411,14093889002891697963059),(1412,130869466744369514490789896),(1413,106390195037559124553629725),(1414,1148555360443678913),(1415,896286151345405972),(1416,1139539361538506897),(1417,1148557009711120574),(1418,8560320682280187363476),(1419,188029844054113),(1421,1040437078246555688),(1422,76473192193778621430956192),(1423,1062975421308764229),(1424,8560194582591139020881),(1425,7674606730971398152334),(1427,267426484283635825973005680660),(1428,229254080528404),(1429,7969898756287098986644),(1430,188026622509126),(1431,76776087393675866914365544),(1432,76169411045732989051043988),(1433,135255702257815),(1434,98966247776308),(1435,12654934864457913368612),(1436,14093889002893577035807),(1437,1148557009710989502),(1438,9335079442970970595496),(1439,103366240837765),(1441,75564874335441879479607453),(1442,7748766872050519959116362566647870),(1443,128655814000800),(1444,186926976663620),(1445,1531277205727543364),(1446,106115690905630),(1447,139105000005820),(1448,9335174023512826806453),(1449,38689205319407381657157652),(1450,981897982156210240),(1451,1144034165945630846),(1452,12617949317),(1453,812120101089506725772176728081),(1454,1925308),(1455,140200686010534),(1456,115457138711704185023717407),(1457,1603406818918072355),(1458,16712122599),(1459,2040039),(1460,1144019871287582878),(1461,128655814025388),(1462,86871620378757),(1463,12617949332),(1464,186923151458371),(1465,1040435979675148435),(1466,4021795574921199894572),(1467,1035937873579024425),(1468,1148557009710989471),(1469,1013416031782666399),(1470,1144050652847792159),(1471,423388948413464596),(1472,1139542110049312935),(1473,106115557138606),(1474,140202632290485),(1475,869296994812018848),(1476,103669226351078687398985736),(1477,9076870068535266418854),(1478,136905708282009),(1479,139654889455711),(1480,9408893426020166049952),(1481,71030037286159940137721960),(1482,106115624198304),(1483,13208337187768711176199),(1484,2040040),(1485,1053948427489247389),(1486,128655813771421),(1487,9335065929974206242976),(1488,106115557138460),(1489,136904970149960),(1491,881489779466072385641662685252),(1492,139101174407316),(1493,3481957),(1494,972865490711134341),(1496,139101174407332),(1497,1107991623152033952),(1498,138001327235220),(1499,12544925484194460270660),(1500,1135013221117378686),(1501,576527279736995862),(1502,1053948428495995052),(1503,70730609925541309286039717),(1504,13134550210374026240036),(1505,1720445434923409502),(1506,14093884495993535733819),(1507,38689205319407381657157654),(1508,138548733993092),(1509,9298190436981158387863),(1510,107598235323386772811522116),(1511,139101174407328),(1512,8781713156154645151889),(1513,124807187701924),(1515,631424986976121887215433547933),(1516,9224480046622554079378),(1517,13208337187768912502791),(1519,139104999932013),(1521,9408965481964265341062),(1522,108312969494662),(1523,9335165015761937146024),(1524,1031423832416747653),(1525,250092300385911634847986851862),(1527,140204712542383),(1528,135252078354582),(1529,125358017388709),(1530,8634103167071704154212),(1531,3088713),(1532,14094172730220193202270),(1533,1135012667871666273),(1534,1603340298196131908),(1535,1148557009710989519),(1536,140204712624301),(1537,140204712566957),(1538,76473192193772023891460264),(1539,106115489988783),(1540,106115489988767),(1541,9408979023553231569077),(1543,9335169515514481582200),(1544,1139540462862303419),(1546,9335183041156771053688),(1547,106115489988671),(1548,1117012568382709880),(1549,76473708657583836319948920),(1550,139104060145851),(1551,9335079421529420005533),(1552,1026924081281597608),(1553,9076843046385531347110),(1554,9335178529859219923118),(1555,70730204155725630730969234),(1557,135255702618238),(1558,9408979016953410085045),(1559,8154186043692512592004),(1560,8486403086198965608488),(1562,9408979016955758813352),(1563,12101964889459450839107),(1564,1107989973884592297),(1565,12544240884268300181509),(1566,122608969900183),(1567,14631461015),(1569,1589841045326987352),(1571,139100368904345),(1572,8302007724501753921695),(1574,139105000005852),(1576,1878054376833458205),(1578,7969898762884168753285),(1579,140204713033918),(1580,3579091737045083799572),(1581,5571353611107091849236),(1585,1860043277463175241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef44c987a30271 0x2c4209cc4df0f6e 0x289435a4a518402 0x235c1a088eb0d4e) (w 0x142603688650a12 0x4dc558820f09c1 0x10341f8813901d2 0x28961c18aa48273)) (q (w 0x237c09c861511c5 0x1a9c35a84ef0a1e 0x2e642f480a911c2 0xd1c475833911ae) (w 0x1b4432850911b2 0x23641a388eb058a 0x1b603688650a12 0x2ef2054c4c90b39))) (q (q (w 0x2a7209cc3d3180e 0x74c4e542c580ee 0x74c2bf45098a6e 0x13c42a886fd0a6e) (w 0x2a1e267859a94d7 0xc7a546c5f90b61 0x2540ba4a99844a 0x5d65fb842c812b)) (q (w 0xd6433185670de5 0x15040b78171001e 0x241ed416f8a86 0x2a6e25f86f3801e) (w 0xf841ee82131519 0x2a761c086d4951b 0x2a5a552c3810da1 0x14dc5b84abd85de)))) (q (q (q (w 0x248c4458503157f 0x2a6a281c1ff03ea 0x3a44e84a9b898a 0x2c4632089fa95d7) (w 0x1b3a58cc7471255 0x19343608b2586fe 0x2e9604c80329683 0x137a5d7c9931039)) (q (w 0x13c44914bbd8f6e 0x79c03e815297ab 0x33617880cc83cf 0x10b254dc92f1535) (w 0x6cc0d14bdd95b6 0x2fb630786b297c3 0x1aca5fbc04511b5 0x1bc13c4c0d8bd2))) (q (q (w 0x30a60ff85989827 0x12fc54dc00d1535 0x1b342cf86c3098a 0x1bca619c92f0c82) (w 0x190460e46f3801a 0x12fc4978a9a9883 0x24bc3794a9b88ee 0x31162d385c08de7)) (q (w 0xf741ef81750d61 0x167c0ff890882eb 0x20c4184c4b8df6 0x314e1c38a1a989f) (w 0x3176343849b0cfd 0x19fa62fc5d31255 0x198c33e4c618cce 0x1bc03b83da98cb))))) (q (q (q (q (w 0x2afe4f18abe98cf 0x12d444581f31099 0x2b6c3f1842b1616 0xf741ef86b11052) (w 0x290a634c1b30a16 0x9e4198832b060a 0x24ac46d824504ee 0x31ae49785f10bfa)) (q (w 0x242449d8093126d 0x24e49786ff0df2 0x1242e0802707b5 0xcbc195869d060e) (w 0x31be082892898db 0xcec46d88f318ce 0xc1c1984c71868a 0x24ac46d824518ce))) (q (q (w 0x113a639c5f10bfa 0x95c4544c758992 0x31de2a885531276 0x236c1128aeb0635) (w 0x23cc17f8c77068a 0x31e61ee83df0676 0x222c2728abf0f89 0xf7c17f87f518ee)) (q (w 0x31b41d54abf9246 0x13ac45481150757 0x1aac1d489930aa6 0x3f449d87b713a2) (w 0xf741ef8817159e 0x4a41d54c6d89f6 0x24ec4548b4d0d56 0x8a1d5c5510aa6)))) (q (q (q (w 0x14bc49b83db0702 0x57426c8047024a 0x7d44e880e902ae 0x23cc1ee8c6d1116) (w 0x13943e289e3157e 0xf7c63c89090756 0x24ea011c92309f6 0xeae37c80930d56)) (q (w 0x24ac2f8886d123d 0x18c1138277048a 0x264c41086b1008a 0x4ac09284eb07b6) (w 0x2ef2436c3df022a 0x171255fc0e907ba 0x89418b841d0556 0x11403188f305fe))) (q (q (w 0x157c49d892f0676 0x242455f899309ca 0x5644d781ff1152 0x8c1ef886d02b6) (w 0x2afe5a4815690db 0x2d225decc7110d9 0x7fc55f4c6d87ba 0x208c4f18bbd1212)) (q (w 0x24aa55fc02307ba 0x17c46398bbd8d5a 0x1140318083123e 0x21b40118abf0d62) (w 0x4946338bf6957f 0x21b6011886d157e 0x89c55fc24504ed 0x17f42f888db1256)))))) (q (q (q (q (q (w 0x8dc1228c5e98e3 0x114031822704ee 0x24da031c3e107be 0x1bca62fc92f04b6) (w 0x150429e8a9b18ca 0x24ec49b86411866 0x2a6e62f89090df6 0xa8c34e858913cd)) (q (w 0x2d3c2e285bd0d9a 0x24dc35586c10c82 0x7fc48486fb1276 0x21b254dc92f1536) (w 0x8e0118a9b09ea 0x8e0118a171265 0x8a436c12b14d9 0x2d240ac4a6d8c2a))) (q (q (w 0x5d4411805913c6 0x141e28383dd0b86 0x2a6e28183451211 0x248a5a4c6170045) (w 0x31961d58c33808a 0x17a430c88db0a0e 0x24cc5a4891f0046 0x186446d450794da)) (q (w 0x1ac41d58923008a 0x13ac4c9882118ef 0x247c27e8507022a 0x8c2f483df1692) (w 0x247a011ca6d1266 0x96c48445078a22 0x222c54788f30676 0x248c5b88537126e)))) (q (q (q (w 0x24bc638891f0a22 0x278c0a481470286 0xf7c27784eb0f8a 0x4ac09283db022a) (w 0x18c1d5892294db 0x1ff40a48a6d0d62 0x13ac4c988210f92 0xf6c08a83df09de)) (q (w 0x31da031c12b024a 0x264c41080630bd2 0x4541ef84ef09d6 0x526353814e80c7) (w 0x8c0318a6d9266 0x24bc52d85a49693 0x31e6320893698ef 0x16f2635cc7318d5))) (q (q (w 0x31ce30085a718f2 0x2424112833b11e5 0x140c30c827718f3 0x8dc12c815311b6) (w 0x299426f85d301d2 0x208c410805913c6 0xf741ef85c302ea 0x242212cc5f107c2)) (q (w 0x248c49b84a7894e 0x24bc12c83ab0df6 0x31ee0ff8c5e84b3 0x14f437686630de5) (w 0x190436685870a82 0xeac49189370d82 0x1b0462646f38d56 0x2dc4297893718fb))))) (q (q (q (q (w 0x1bcc2e1882313c6 0x17c427782591276 0x1bce5fc832a84b3 0x1aac37b83bb1151) (w 0x15242a986530d82 0x13942e789371276 0x31fe4c98a651566 0xf841ef86b11042)) (q (w 0x278434d86f09903 0x1aac4548c838776 0x139449d85490aa6 0x2422642c3df1566) (w 0x140c4798c878676 0x24dc4458153151e 0x2dc426f853701d2 0x20c64287c513c6))) (q (q (w 0xeac64085f311b6 0x96448f85111246 0x2d2401184ef07ba 0x8e5368c731256) (w 0x29b611b82451631 0x24ec454865d1555 0x1ab42a485510aa6 0x1bfc37c89dc9557)) (q (w 0xf6a4eec92b0d5a 0xcc4111812b024a 0xa3419d830511e6 0x9dc17382df1212) (w 0x91404182791526 0x17dc2fc891f11b6 0x20844ee86b10bd2 0x1ab455584e51326)))) (q (q (q (w 0x13ec49783df1256 0x8dc4ef88a89557 0x1d1c49d8553022a 0x299455984e509d6) (w 0x17ac27d83df1326 0x24242818c5e9153 0x1edc41086b10dfe 0x13ec55585eb1152)) (q (w 0x16b42978bde9153 0x24dc3608b711557 0x1fac3db83e107ba 0x2d26186868e9633) (w 0x2ac436688f30d76 0x3a449b863b041e 0x137c2d685b10a5e 0x1f141f083dd16e2))) (q (q (w 0x1fac58c893b1566 0xf7c63f83df0f6e 0x145435a4b1987c2 0x1a9c58c85ed123e) (w 0x2d944954b1989e2 0x22a449986a71632 0x317e01188a9924e 0x1be449d83a91211)) (q (w 0x1dec4914c738dfe 0x113a642cc5f18ff 0x247c46d84c90106 0x8c49385f70bf2) (w 0x32144998c5f1246 0x322e63d89089913 0x129a644c5e91911 0x317c491892f0676))))))) (q (q (q (q (q (q (w 0x129e49b8c851266 0xd72645c33b1915 0x296c4db856302de 0x300c2428c0b184a) (w 0x1aac360825717de 0x242449b86fb1276 0x317c491892f18f6 0x23cc17f8c851266)) (q (w 0x1fcc2d8416f894e 0xf744f1898f18da 0xbfc011892707c2 0xcc2253c4a711e6) (w 0x129c36c4c6d848a 0x5be0b78c851266 0x129e64284f51265 0x249c2fb85071911))) (q (q (w 0x24cc62f89230046 0x8e253816f190a 0x5be014802f02b1 0x13d4499877b17a9) (w 0x141e1ef8a6c894f 0x17a42f88bbd18d5 0x53c58c89268db3 0x2d9c4958c7f0d4e)) (q (w 0xc14165828c94db 0x91411083310656 0x31a40a94b19925e 0x136461b80e90af2) (w 0x1644f18adb09be 0x1ac40ba88231052 0x247c36c84a707ba 0x24c0baca6d1266)))) (q (q (q (w 0x19845df83328af3 0xcfc1a288f31212 0x29b449986ad125e 0x5642a88aea977b) (w 0xf7c0ba8435086e 0x29b4499802307ba 0x242419b88f2886b 0x24ec63b83a90456)) (q (w 0xf6c183832f086a 0x2ef42ef85e1049a 0x1ab453689330126 0x30cc011888d0b4e) (w 0x2bbc5f88af88127 0xcfc1a288f31212 0x29b4499892f0126 0x24e011888d0d5a))) (q (q (w 0x2c641838c6704ed 0x236c12285e10662 0x1ab4011888d0126 0x2afc5fb40938b4e) (w 0x8c04980290062 0x10d42bc8922886b 0x29b449983ff0d5a 0x242221ac0230126)) (q (w 0x57421bc9e30a06 0x13ac03187c5068a 0x2afc46d8435022a 0x24c014802f0062) (w 0x24cc253802307be 0xd1421b409394da 0xbc0ae84eb0f8a 0x45444680630052))))) (q (q (q (q (w 0x24cc253802307be 0x110448f406394da 0x8c0ab815304b2 0x1ac212cca6d1266) (w 0x96221ac4a718ca 0x278c26f80e91536 0x17cc03184351046 0x29b449984a707ba)) (q (w 0x3204638891e80c7 0x4944468c6707fe 0x18c46d84a70046 0x24cc1d580931256) (w 0x2a4c63c443594da 0x41418d443784ee 0x7d412c4441844a 0x205c4e8888b01d2))) (q (q (w 0x884496893b0aa2 0xcec48482ef04f6 0xf6c183844111e6 0x24bc1ef84370486) (w 0x20c01183ff07ba 0x24cc1d5843502ea 0x24ac03188db14da 0x20c0ad41758126)) (q (w 0x7fc1d5c51104b3 0xcec36c8909123e 0x29b449984a70d62 0x10de14f827a886b) (w 0x140e5368c8b1265 0x110447981751246 0x24ac03188db060e 0x7fc64344418126)))) (q (q (q (w 0xf6e22083da8af3 0xc45588c8b11e5 0x29b44998023005e 0x321a0bac1751246) (w 0x89452188f3073e 0x1bc195827704f2 0x5d444683db0486 0x24c495806311b6)) (q (w 0x29b44998023125e 0x24aa0bac6190127 0x5d446d80630c02 0x24e45480638126) (w 0x3f40bacab111e5 0x7dc4f1888b09be 0xbc275815d0f8a 0x4944468be50052))) (q (q (w 0xf741ef81150256 0x248c28884a70046 0x313c0ac43db8126 0x27442a485968883) (w 0x110407483dd07be 0x11d423d8a6d1266 0x14441ed816f080a 0x8c03180931246)) (q (w 0x15e40ab46d985fe 0x248c2888a6d1266 0x1b6447983db0126 0xc1c3758a348af3) (w 0x44c312867d1276 0x56c0fb85971896 0x2a3446d8083086a 0x1ef44f18bab1046)))))) (q (q (q (q (q (w 0x23cc2bc80e909be 0x11ec23e84750db2 0x14441ed816f080a 0x8c1ee80931246) (w 0x249c5368933094e 0x1fc4558409380c6 0x18c0498403005e 0x140c47943db8046)) (q (w 0xbc442643db87b6 0x141c61b8271096a 0x20844148a6515b6 0x2c4a21ac91f0bee) (w 0x1fe42e786ab0ca6 0xb344ee893b126e 0x10d42e186f918e6 0xf741ef833f11b6))) (q (q (w 0x17dc3f884a707c2 0x249c5368933123e 0x18c04984030052 0x5d41ed89230046) (w 0x24c20187f1005e 0x2ffa011c02300c6 0xd0443540298ace 0x89455840638046)) (q (w 0x113423e84048127 0xed45a14175888a 0x8941808316876b 0x100e208881c87b7) (w 0x19fa21ac2dd1415 0x1b5455c866105be 0x90416f8278889b 0x140e356832c894f)))) (q (q (q (w 0x113c24f804b0845 0xbc2024445888a 0x2b3c0dd8ad68a0f 0x95421645798a6e) (w 0x17922e1c78d081a 0x23c22f2c65d0d52 0x3cc07b8889147e 0x8be018822e8db3)) (q (w 0x8ea375c3871111 0x1fc62e785d3056e 0x3042426c5a711e9 0x1c4a445c28d1572) (w 0x1fa2454c0f101fe 0x21e4004800d001e 0x247e52d8c5691b7 0xaac491c34f0519))) (q (q (w 0x15fa493c6d10d9a 0x2ba495c6ff09f6 0x1f94195804d0252 0xb40128270809b) (w 0x12d40e28582815f 0x24de08684ac925f 0x54c0ab807f0a2d 0x2136303884c80ff)) (q (w 0x277634c83810d9d 0x1cf45eb869b1765 0x282e35583a907aa 0x20c403883030f29) (w 0x1c628a815d18aa 0x17ac45f80931195 0x276c273415d8be6 0x2dfa273c40d0f1a))))) (q (q (q (q (w 0xe144694a358a5e 0xc6406d879494db 0xcb411e8aa716b2 0xbfc46787ef018a) (w 0x13bc35a4a8d8d4e 0x2b5e0578a8a9537 0x231c46684ff09cd 0x189c308855f1196)) (q (w 0x11c43182790c3a 0x13fe08a82090256 0x184446384e71199 0x1a9c35982090c4e) (w 0x232c54d8aeb8abe 0x13fc3ca80db1252 0x24a608a86a715ae 0x2fa254dc6a71535))) (q (q (w 0x4943ca8ad7821a 0x218a58cc2ff0256 0x2ece58c8b438686 0x1ad428789f3118d) (w 0x12d403888c693e7 0xac0648845040a 0x4342548ab11062 0x4ac09287951512)) (q (w 0x1bf42aa834310c6 0x220c0dc89f31192 0x2a6c5d988cb183e 0x228446a8929117e) (w 0xafc1dc88c3022a 0x2fc41db82c30592 0x1a9c17f8281074a 0x13bc35b40718722)))) (q (q (q (w 0x27427f8aeb04da 0xc5c35383bf077a 0x228419281151196 0xc6406d8795025e) (w 0x1c45538b5905fe 0x2cf2161c6d7119e 0xf6408884ff030e 0xc9416188c30f76)) (q (w 0x1e5409788a10256 0x2d6417f831901b6 0xb0e4678071154e 0xc5c52d821d1869) (w 0xbfc4678071154e 0x16a41ad823289ff 0x90c122828d0f2a 0x1a9c17f88cf043a))) (q (q (w 0x8cc5b2824e8467 0x13fc46a82c30662 0xc645ac83170d4e 0xbfc4678071154e) (w 0xebc0a68c2e9063 0x1a9c46786b507b2 0x211617f831916b2 0xbfc18c8b590221)) (q (w 0x13bc2a88b529253 0x1bf40e985370d6a 0x220c494877b1192 0x2c42288c301d2) (w 0x8cc602829d1062 0x1a9c46a82c30662 0x2a9c18c8b59062e 0x13fc17f88cf00e2)))))))) (q (q (q (q (q (q (q (w 0x24a40858b429253 0x20c400588451186 0x8cc45f8c05053a 0x13fc46a82c30662) (w 0xc5c18c8b590d4e 0xbfc4678071154e 0x2d0a038c6a7029e 0x1c454688bf0a2a)) (q (w 0x22fa119c6a70d6a 0x230c0388a8d0686 0x23242aa84e68587 0x824094877b1142) (w 0xb0c43144ff822a 0x233411988c709fe 0x2ea455488c30496 0x232c17f832d0fde))) (q (q (w 0x233c0a48c3511aa 0x1ad42778071151a 0xdec16141498d4e 0x50c3ca886316b2) (w 0x31435a814901b6 0x1c635380710fde 0x2ba0a4c29f04e1 0xe9461c4233853e)) (q (w 0x82420685d28587 0x144c53a44ff841a 0x1c603888d28a27 0x83410383f10b61) (w 0x99452d832c9063 0xbfc467831b095a 0x9b409c48458d56 0x233c1bd8bb1043a)))) (q (q (q (w 0x263c418492991a6 0x231c28586b11046 0x17a430c86251196 0x234449488c30dfe) (w 0xd1c461450b80e2 0x90c095833093e7 0x2114082810d0f2a 0x22fa422c2ff0d56)) (q (w 0x1c4468850b068a 0x220c29b8a62951b 0x2ea454dc7f501d2 0x17a417f8a8d1186) (w 0x234437c886311a6 0x2d3c6024a8d80e2 0x233c2428bef1806 0x2a3446a86c105fe))) (q (q (w 0x22fc1a4850b11a6 0x142e03888d10a16 0x23244948045117d 0x20c446349298a16) (w 0x17a430c86251196 0x2a2a546c823131e 0x4943ca4aeb821a 0x2a343584b438256)) (q (w 0x211446a86fb09ea 0xd1c0228863117e 0x142c46489291186 0x142e03888d10bd2) (w 0x1b4c4c7863b16c5 0x234c358852f1046 0x230c2f586fb14c6 0xc5411287bb1196))))) (q (q (q (q (w 0x1bc195827904ee 0x4343ca84f50486 0x234446780e9020a 0x2354348850b00e2) (w 0x211635688cd0d56 0x232437c85510b05 0x13bc28881b30952 0x20c22081530892)) (q (w 0x174c1f588c7080e 0x29943f185b109fe 0x208c4108829131e 0xbfc10682070412) (w 0x57435588d50a16 0x24c46586ad119a 0x13fe03888d1108a 0x13bc27e8441118d))) (q (q (w 0x24a603888d105fe 0x230c546cba911a5 0x24a435886fb16c7 0x2114049815d09fe) (w 0x1aac46a807111a2 0x29f20aec6ad119a 0xbfc0ae8b43021a 0x13fe5758b4282bb)) (q (w 0x1074146839f02fd 0x2fc44678ab1043a 0x21160ae84ff0666 0x24a6082810d0f29) (w 0x13fc1988243108a 0x2bc20aec2ff02ba 0x874112828d0b52 0xd3c18b44ff919e)))) (q (q (q (w 0x29b418b484585fe 0x38427f8845051a 0x9141998bf1119e 0x2bfa27fc2ff0662) (w 0x9ec422828d053e 0x13fc3ca8223004a 0xcc45f883330486 0x13fe28582ff119e)) (q (w 0x2116111802504ed 0x9e418a87bb13e5 0x21143ca804704ee 0x1c446888cf064a) (w 0x36c0ae88630a16 0x230c5d888d28f77 0x1443ca8223068e 0x13fc06d87bb065a))) (q (q (w 0x218c03888d105fe 0xbbc46144ff82ba 0x1e540238279068e 0x142c06d8329108a) (w 0x23440ae886309fe 0xbbc09c44ff80e2 0x4e64678315043a 0xc5c57c83a514b1)) (q (w 0x13fc17f88cf0272 0x233c55388d28273 0x234409c89f289ff 0x4e60ae886300e2) (w 0x38e12180e30261 0x218c038834711a1 0x4e609c8b6302ba 0x22fc54683451185)))))) (q (q (q (q (q (w 0x57603888d10272 0x142e03884f511a1 0x2e2a3cac4c90d01 0xd2443147bb8496) (w 0xe945a1832a93e7 0xd1443188c3021a 0x22fc03888d10692 0x27ca536c15d0272)) (q (w 0x57453682491252 0x4e445f807111a2 0x92631d85ae82bb 0x2dbc198824d1251) (w 0x218c4618b1915f2 0x232c3568349068a 0x233c2f985f9119a 0x22fc03888d105fe))) (q (q (w 0x2a32494c15d0272 0x218c49482ff1536 0x230c02288c90692 0x234409c88bf068a) (w 0x16240ab492980e2 0x5760ae84fe8b13 0x232420e86f911a9 0x1aec3678045054e)) (q (w 0x14bc26e87b71032 0x2bfc0748b43075e 0x82c4698319062e 0x22fc17f820d119e) (w 0x57428589290272 0x22fa0aec07111a2 0x1c4468813913e6 0x8ac582407182ba)))) (q (q (q (w 0x5760f483d48273 0x83632e86a91625 0x1aca1d7c0dd06b9 0x11f420044ff8c46) (w 0x24a635186b28a17 0xf6a120c2411845 0xe8c5ca436b86d6 0x1dae5c8876b15f2)) (q (w 0x54a4f9c3a91505 0x20c2536c12b00de 0x232c466878d14ce 0x188430a8609118e) (w 0x2302104c5e90412 0xf52418c0710682 0x2b4c21a48c783ea 0x233c54b81f51197))) (q (q (w 0x232e46583d8919b 0xcec46188cf04b5 0x220a533c0711182 0x7fc0fa88c9159e) (w 0x230419d88c314ce 0x14445094a8d80e2 0x13d454688d29427 0x2332418c83110c6)) (q (w 0xcec45f88c30702 0x233603888c1067e 0x145a546c5111655 0x2a6e0ab81530106) (w 0xf4a418c83111a1 0xc4c1d482ef06be 0x220c37c80fd11aa 0x218c0ff81f51192))))) (q (q (q (q (w 0xd0453388bf1186 0x81c105833f0676 0x2c2a46ac0711182 0x7a446488a10aa6) (w 0x220c46581b303fe 0xcfc45f88cf119a 0x1c4460834110c6 0xd7c07e83129143)) (q (w 0x218c46688a11106 0x235419d83411186 0x1f044f1871b0fbe 0x81c10588d11062) (w 0x1c603888c111a6 0x1aca103ca4d15bd 0x1c603886a70412 0x552104c6650f95))) (q (q (w 0x1af434741558106 0x1eee35687ba8417 0x1002418c52f0da9 0x131434348638062) (w 0xe4459d48838c8a 0x8e011886a9143 0x141a1f0c3e108c9 0x1aa45b2446588f6)) (q (w 0x1d1e2f587468a0f 0x2f6a435c5eb05b1 0x1a9417048bf8bd6 0x1a963548af485c3) (w 0x902253c60d094d 0x1b0449242418c1a 0x11fe360847e9183 0x302a270c4f309c1)))) (q (q (q (w 0x1ab427648c38d56 0x23260fa8a0a89db 0x2a22465c6ab13cd 0x183422648cd8aa2) (w 0xd161a2806c889b 0x13b2467c4f516fd 0x1bf446644ed8772 0x112c0178a40919b)) (q (w 0x17cc2fc895c91a3 0x23ac0398a4491a7 0x249610e8bb091ab 0x279e002800b185d) (w 0x282e298853508a9 0x314a520c5a31575 0x3c6134a678a86 0x2aee5bb8c309513))) (q (q (w 0x1362569cb4909bd 0x2ad627983f1156a 0x295a3c8c0710f21 0x3cc36c88890d36) (w 0x1dec48746d981d2 0x2bd62a1888894af 0x295c43480f30db2 0x14fc51f46d9921e)) (q (w 0x13fc59e4a578d86 0xe1c51f8a1b0d22 0x83c05984da89ff 0x14045478aef01d2) (w 0x24444868ad50b46 0x182430a86211226 0x243c5cc83870bd2 0x2ce27f852f0a86))))))) (q (q (q (q (q (q (w 0x2eac26dc5c30b61 0x1edc3de8a650f46 0x13fe2d184f315be 0x23642f485c38a5e) (w 0x1824489890d0c46 0x1854488862115aa 0x247432a85ce95f3 0x2dd4366840b0d82)) (q (w 0x16c42d682110c76 0x168c4848bab0ffa 0x1ef427985d68423 0x14dc29c86d90422) (w 0x2b5457c84ff0a66 0x23642f480b31112 0x244430489130c46 0x2ce310890d0c2a))) (q (q (w 0x2e62108c47d0da9 0x11ec43140b38166 0x19043f085bd0b7e 0x1b663118b988817) (w 0x16642cd84c90a39 0x2be63558b788fc3 0x173a58cc10d103d 0x2d0e2d18b2b881a)) (q (w 0x2d264a786f912cd 0x1a825b1c96117e9 0x1b525b2c6c10d56 0x22ea5bbc647070a) (w 0x241443e898304ae 0x1bc121827696f3 0x2e462fc88ee9717 0x2e5600580050225)))) (q (q (q (w 0x139408b84111545 0x1582551c07109d2 0x13aa2b0c7190fb2 0x7840b947d9881a) (w 0x4020b9c1af0362 0x40603887030e56 0x6c62a985511179 0x2202381c23f04e1)) (q (w 0x2102395c84303a2 0x1cae39581bb038a 0x166a421c5430da5 0x248a5d9c4bb0ace) (w 0x62c0c682c90552 0x1b820c5c1ad1422 0x1052491c6bd0aae 0x964036479b8f36))) (q (q (w 0x1b32508c511008a 0x11ac2bf4bbd8c9a 0x1c40db4bbf8b06 0x28e60388a38836f) (w 0xa237c07108dd 0x1c4383400380e2 0x1c4e03887128e0f 0x1c3a385c0710e15)) (q (w 0x1c4539470f80e2 0x1da6038876894e7 0xe4a13fc07104fd 0x1c4510439380e2) (w 0xb4603882d09443 0x22a2286c0710a19 0x12a4343407180e2 0x12dc4c286589153))))) (q (q (q (q (w 0x28843d9880b05ae 0x160c5df848b0e32 0x202e15a80230c5a 0x2f56037824304f1) (w 0x202a5ebcb690469 0x1f8c3c383c909e2 0x1dd43bc87771326 0x1afc53486e7038e)) (q (w 0xe5c37e85550dca 0xcdc36c806c8eeb 0x16b423885808eef 0x85c51083ef095e) (w 0x25244b186550cae 0x1834312861912da 0x1e1c3c5898f0fc6 0x17a431686fd0792))) (q (q (w 0x1bf4278892e87df 0x318c3ee44718aaa 0x11c64b6894908e2 0x1dc416d860d0c4a) (w 0x1b9c15a862d04fe 0x1bf42aa86e50d7e 0x1b9c1f78291072e 0x8c35f868914d2)) (q (w 0xcdc03687750626 0x1b9419d87770672 0x1bf40e38555160e 0x11c442c43ef872e) (w 0x9cc03e8083048a 0x21ec2aa82cf04f6 0x11cc14b8a2088e3 0x252425a85810182)))) (q (q (q (w 0x2912060c0590106 0x56c10281030212 0x13c4274429782b2 0xa5e2bb8297022a) (w 0x10c08e801f0e15 0x2acc27484df15ee 0x30414b84ef177e 0x15540c986550cae)) (q (w 0x21ec5c580230c5a 0xcc200fc0b5041e 0x2afc4cb8077118a 0x9ea05ac6ad048a) (w 0x7c42c807d05e2 0x1c943f180b512da 0x1e243c5899313c6 0x11c41e487850f0e))) (q (q (w 0x83c3bb887b07de 0xcdc03687750626 0x71c1df833b0672 0x29a43738653160e) (w 0x1bf42aa86e50d7e 0xf4389401f872e 0x5e407681a10346 0xf40d140c181f2)) (q (w 0xf603881650342 0x11543a280c101e2 0x15fc2c18bbf0916 0x1f8c3c2874d0c5a) (w 0xcdc03640c18f16 0x1c3c3ae823a81db 0xa5e0688b9701f3 0x694069803f01f1)))))) (q (q (q (q (q (w 0x3e62e582970342 0x34e06880d30341 0x122c22a87450079 0x1d443ee8583177e) (w 0x3f431687cd1326 0x1c2c406403d81e2 0x2acc248840f0cb2 0x3fc07882b5130a)) (q (w 0x15543738023007a 0x1ec416b8a20852f 0x68a1f7c583177e 0x1d440b282d7014a) (w 0x1f9c39087430ed2 0x124402183ef0e16 0x18b414b8ab309d2 0x3fc07880fd056a))) (q (q (w 0x1b9435f8023007a 0x15540e386e714d2 0x3041e483970dfa 0x1b9c0e383390046) (w 0x155437286bf14d2 0x13c400f83970dfa 0xf64cb8330803f 0x169c12286070bc1)) (q (w 0xa5e17c83128183 0xad64a584b510b5 0x115217cc5011291 0x100c20984df00e2) (w 0x11241f589cd103a 0x25b44b980230846 0x25fc445889a88e3 0x101429b82210b76)))) (q (q (q (w 0x14bc4ba84490062 0x115c58b887b0106 0x9e4122823d08e2 0x21ec5ea808304f6) (w 0x26c25280c888e3 0x115c320888b0d02 0x109c2e9409b846a 0x263c2f685a30b62)) (q (w 0x32641c8229106e 0x190404d866d0d01 0x3244b18221044e 0x91411e896d12fe) (w 0x9ec13c820f046e 0x2524497885900fa 0x2efc29784a908e2 0xc24278857f0b06))) (q (q (w 0x20dc4f185550dae 0x20ec3f18839153e 0x25d407683c9059e 0xce419d877710f6) (w 0xe5c00f883d0dba 0x9fa04dc6fd038e 0x173c3b880f9052e 0xa4c1fa842705b6)) (q (w 0x32415885af0b62 0x12d4306896d0b46 0x20f438d87510aaa 0x20e41148837131e) (w 0x18644b185e912e6 0x32431289488193 0x16b43b3863e8193 0x174c16d84270ee2))))) (q (q (q (q (w 0x9c42d182370562 0x2164306807d12da 0x18944a484b5095e 0x258c064820f0522) (w 0x8a441b898f0c32 0x3262f482cf1072 0x3242c1862505f1 0x8c3bb887b0136)) (q (w 0xcec19c833701da 0x20ec36e87e30792 0x1bf41cb801f107a 0xcc200fc1c70aaa) (w 0x222c348869b047a 0x8f4146409b8da6 0x1a4434d86c50662 0x3e6320809a8193))) (q (q (w 0x8a62a884f116a5 0xfc4148c2cd0ff1 0x2d4a149c5a31686 0x56a14bc54b0a62) (w 0xb144628a4500de 0xb6e2d189aa8563 0xbe632284c30cf9 0x10aa1fac71308a9)) (q (w 0x236a22bc4ab0812 0x2c4c59d85290946 0xdec4fd89c90902 0x1a1a238c3a90d56) (w 0x120626484738c82 0x122e37c887d10e2 0x12ae29786d310f9 0x151a108c47b0421)))) (q (q (q (w 0x12be36786d50d86 0x111a104c2091625 0x1ec3f4450188ee 0x1ee30987fb04f2) (w 0x9e13c802704e5 0x1b3227ec4fd09c9 0x1f1c03645558d36 0xab415581908b03)) (q (w 0x172e5798a548b77 0x13a22e7cafd0b59 0x102427e45d389ee 0x1c41f047218ab6) (w 0x280a392c40d081e 0xa1c1c547438e0e 0x344080438b8502 0x153c2a58af68e9b))) (q (q (w 0x24b411e8aca8a97 0x296c37b454f8656 0x1d9e1f683f48def 0x179a3b8c6ad18d9) (w 0x18e43674775848a 0x218c2df47778c66 0x18dc319845b0b7a 0x30635680c08ef3)) (q (w 0x179a3c2c04b083d 0x18dc31a824d00aa 0x2bdc3b784148f0f 0x49409587828edf) (w 0x1e2e1a089008f13 0x18e42a386cd12f1 0x116e231845b0c66 0x116c5ae838112f1))))))))) (q (q (q (q (q (q (q (q (w 0xcba22dc8e9008a 0x13fa3d8c32d0e5e 0x2e0c3bb480b87e2 0xcb23bbc28912f2) (w 0x1cbe17f83330e5e 0x18e43678b830f15 0x1e2e4bc86330512 0x1bba406c2ef08b5)) (q (w 0x1c4c3cd483d8d52 0x18cc31c86cc8f37 0x16f2431c52f12f2 0x1782445c5bf045e) (w 0x91431a86370d5a 0x54a501c96b1357 0x4343c14a218212 0x13c0b94a69820a))) (q (q (w 0x1b2027c00b00a2 0x1b4c4bc4173808a 0x3a426e8acb8a5e 0x18d41704afd8632) (w 0xd144ba42e18c6e 0x203448b82e1160f 0x25d41a2891685c3 0xb8640682e10c12)) (q (w 0xa244b089fd0b7d 0x27f631b86330516 0x1e1c17f833b1201 0x182c3088975083e) (w 0x1ab412289ab0bce 0x245c31b845f0c6a 0x1dd2170c2e1101a 0x1dd631b86350d5a)))) (q (q (q (w 0x20c2888129135d 0x2c5e1a388790f0f 0x76c5aec2f110ad 0x2f6e406891712aa) (w 0xef416d8b17128d 0x1e24074820f0656 0x2bfc18c8aef0bd6 0xd1c480887913fa)) (q (w 0x245c14582890676 0x1a5c170896b101a 0x2b2c4954b1786be 0x2c5c4aa8bdb0aa2) (w 0x245c319863906be 0xc6a565c6d7101a 0x4a4085815304d6 0x22dc44c88791202))) (q (q (w 0x70c0e781d50676 0x2d7456583c90366 0x1a5c4068917059e 0x20a43f1882b0dba) (w 0x756094832a8387 0x22dc0ea834710f1 0x245c0e18391072e 0x17ac4fe41c3901a)) (q (w 0x245c19d86b11202 0x9ae170896b101a 0xd7c319863915f9 0x70c355897c93fb) (w 0xcec48b41c384d6 0xcc2565c80d04d7 0x70c57ec2ff1666 0x16ba0e1cacb1202))))) (q (q (q (q (w 0x70a14ac2950532 0x1e2419841c389ea 0x21e417f8aeb0d56 0x2b2e19d83471202) (w 0x245c0e186fb12fa 0x1acc4ba41c3901a 0x70c4ba86a70386 0x2bf63538afc8387)) (q (w 0x9da58bcb290ff1 0xe32594c0770446 0xa1418b831b0216 0x4a42b94bdb8516) (w 0x25825f2c46308be 0x17d443187791016 0x1334170896b128e 0x70c47482f50cfa))) (q (q (w 0x18cc1448635050a 0xeec2b941c3901a 0x1bbc231845f05eb 0x18d431c86a30dda) (w 0x245c58387798aee 0xcc2405c251101a 0x1aac17f86ed17ca 0xcec1a3890110f2)) (q (w 0x203448b86350c72 0x188c4ba4b078aee 0x70c40588e9160e 0x245c56581729017) (w 0x2b2e4058955101a 0x10341f8844309c9 0x251c27989010b46 0x18743138afd12c2)))) (q (q (q (w 0x1bb42a485e902e6 0x255456589750d46 0x25ac31a86391016 0x2402221c1c305c2) (w 0x203448b80ed15fa 0xc5a405c1c30c46 0x73c44c46978d2e 0x27f41c38b5d0792)) (q (w 0x1a5c36e89e317b6 0xcc441588230722 0x13d45c986b10656 0x9b4480887905fe) (w 0xb3c1a2833b068e 0x25d437d81c30bd2 0x25f440689171016 0x9842df41c38886))) (q (q (w 0x70c31b863304d2 0x14442068946839f 0xbfc534831a84db 0x98448088790486) (w 0x245c1a2833b068e 0x134a221c1c3101a 0xbfc55886a101c2 0x18dc23186390d4e)) (q (w 0x70c221897504c2 0x70c1348a1689a7 0xa42405c44312ea 0x17b41f8878d0b46) (w 0x14540e7894712c2 0xb844b5880b09de 0x70c2218975046e 0x21e20e7c4d31202)))))) (q (q (q (q (q (w 0x203448b81cf0672 0x3b40e7c4d31202 0x13fa076c80d122e 0xbfc5ec42918bea) (w 0x118c31c80ed1202 0x1a9c127800b0c6e 0xb840e18289039e 0x2a8a005c44312ea)) (q (w 0x83c13940ed87f2 0x73e4c987d88387 0x116a0e1c1c30b5d 0x23a2170cb990c46) (w 0x2ebc3ee44438db2 0x116c431857a88b7 0x1de44be85510dfa 0x12a4170891709f2))) (q (q (w 0x2c31986350d06 0x18244b58ba3081a 0x5cc4aa42e19732 0xb86221825105c2) (w 0x1b32221c5151445 0x1aac586445b8b0e 0x245a269c6350c72 0xb844ba88790f16)) (q (w 0x161e02c827889f3 0x85610a83f90b61 0x13e2311c01b0b61 0x21e41708975068e) (w 0x18e41c3884289f3 0x4d453146378c66 0x46c38947799776 0x101c3ba411b822e)))) (q (q (q (w 0x14c20f478b92d6 0x1dd4309832b1017 0x203622f89ab048a 0x18e437782f51855) (w 0x1aac231845f0c6a 0x18e44cc42f592fa 0x1dd44b548438c6a 0x21e61d383d690c7)) (q (w 0x1f9453481e7049d 0xcac0d786ad009e 0x117c14582890666 0x1f9627c812908c6) (w 0x18a24ccc5431539 0x2c31986350c72 0x1bc534462992f2 0x26ae27c815702b6))) (q (q (w 0x90c53487150f05 0x5c4199832b0d2a 0x1e244d581eb077a 0xa2c144863715d6) (w 0x25d231bc4f908c6 0x1c5627c82e11726 0x1b5c314863712f1 0x1b32314c77702e6)) (q (w 0x1f144f1899f0a5e 0x25d4319863909fa 0x9b4431463785c2 0x18da136c4f9080e) (w 0x226445b80fd0abe 0x2c319899910f2 0x13e4288894703fe 0x9b6480897904da))))) (q (q (q (q (w 0x16430c8ab512c1 0x28440ad867f128e 0x14bc2548b7f022a 0x13d42af8c290b3a) (w 0x226445b857501fa 0x117c31a899910f2 0x1b5c005863308c6 0x245c13684f903fe)) (q (w 0xb844ba89010676 0x25544bc81730c52 0x18e422d8aa084db 0x1aac4bc86330c6a) (w 0x210c599858888b7 0x1b3427c82ff0d56 0xc7a2c4c6390c66 0x16240ac838d04c6))) (q (q (w 0xcc40fb824314d2 0x13e414582851356 0x1e22142c6ab05fe 0x5cc22d828515d6) (w 0x9b44be895509f2 0x9ac48042858eee 0x134c1708975050a 0x251a135c26d12fa)) (q (w 0x18d42fe826d8f2a 0xb844ba800b0c66 0xa1613585e912aa 0x18cc31a85f104d9) (w 0x255417089750016 0x23a4501826b0bd2 0x9ae13585e9050a 0x13344e981db10ad)))) (q (q (q (w 0x9ac17089750952 0x18cc31a86250d02 0x26144b5426d8016 0xa164c9826b101a) (w 0x251c55989850f15 0xb844ba84fb04da 0x20844c9826b0aa2 0x19fa136c8290fc6)) (q (w 0x25ac4c289470c4a 0x116e55984070eea 0x93c136c26d0d61 0xccc0f486ad122e) (w 0x1be427d82890fca 0x13c170897512fa 0x15c427c81290656 0x118c22f826b0aee))) (q (q (w 0x18945e8404f8516 0xa140d78947009a 0x23a448b882103d2 0x240419f833b0d62) (w 0x2c3198635009e 0x117c2bb857109f6 0xb844ba86f908c6 0x4a4135897d0aa2)) (q (w 0x9b41a2404d89f2 0x13ec02683a7122e 0x25f417089750df2 0x5c4073404d84d6) (w 0x2bac5348783151e 0xcac34a89790486 0xef41a287150666 0xa2417f8777122e))))))) (q (q (q (q (q (q (w 0x1be427c84630516 0x9ac4be82e112ea 0x264c22d404d809a 0xcfc35888e91042) (w 0x18cc31a804d1202 0x25d437c84fb0016 0x9ac4be855105c2 0x13436b82f4809b)) (q (w 0x2882026c26b0aee 0x83c138404f80ee 0x18d433f4171846e 0x1342f4800b0c66) (w 0x1c343e9853a8017 0x9ae021874c809b 0x13aa136c56b15f1 0xa1608d87130826))) (q (q (w 0xa261fb8bcd09b1 0x112c22484c90a35 0x121c2988af68517 0x274c2728bbf1256) (w 0x2d52170c6ff09ea 0xbd63f08a490ad2 0x222222dc37b0dd5 0x247222fc89f06a6)) (q (w 0xe9c1994463936e 0x25bc48d88bb0d5a 0x2ec4016811089a7 0xdec59e44f99752) (w 0x7e42a187e089f7 0x16261a4806c8ae3 0x22ba2cec5d91175 0x2592314c1e303f2)))) (q (q (q (w 0x278448346339752 0x1aac4b84635914a 0x241a31bc3310d5a 0x229448288f904da) (w 0x1a06007880e8c73 0x25a17ec70f05f9 0x147425d84cb0012 0x1664156864b0d86)) (q (w 0xe04368859b0322 0x2c0fc85431332 0x2400686808323 0x24744ec841c855b) (w 0x1072265c00b1236 0x41440246818016 0x1ab41988aff049a 0xa92375c2ff16de))) (q (q (w 0x1a1a152c10b06f2 0x23ea38ac6410c2e 0x1dd6482890718fa 0x1dde1f9840907e9) (w 0x14dc42f852f147d 0x311c444478390fa 0x311c44f47899236 0x246c22d84628f17)) (q (w 0x1cdc000812088c7 0x11b40118a0b0142 0x311c44040a18a62 0x2e842d58b3c8f2b) (w 0x14dc297886710fa 0x21f4238887e8fcb 0x7d4152447190ce 0x2e8459e889d054b))))) (q (q (q (q (w 0x210e1d4832e901b 0x1fd242bc2a51465 0xefc22f886385fe 0x7d40fd88409133) (w 0x221c3608aa4916f 0x14bc27d895891d3 0x12bc280893e89f7 0x8c44a8864705b6)) (q (w 0x83c232814d0296 0x2cf458e8aff0dd6 0x311c1bd8bb11752 0x264c272840712b2) (w 0x137446787b7022a 0x21c427a85ab09f6 0x13ee00582ff0b12 0x14bc4ac837b1435))) (q (q (w 0x8ac34884188a03 0xdec5d88b4f1882 0x1404467811512b2 0x23e448784fb129e) (w 0x1e2443444198016 0x13ec40687e489f7 0x140629b852f0b56 0x124408e87131415)) (q (w 0xe441d386e7114a 0xe040fa83d50086 0x16044788905110e 0x13945e183f90a02) (w 0x278c4c989a309be 0x1ac45dd88231042 0x8c27a86af0df2 0xd1420c85370b12)))) (q (q (q (w 0x215c2384501808a 0xe0446346eb89f6 0x241c44387898752 0x1bac2c088f1120a) (w 0x14bc29b85010dd7 0xd1420c85890d5e 0x111a280c5ab008a 0x2ea44a6814d0296)) (q (w 0x217423284b506a6 0x15f425483531752 0x2cf458e81b303f6 0x11c45dc837b0016) (w 0x29c48347e58d3e 0x1f94406c8f1120a 0x264c3ef84e5080e 0x1be43db89e3022a))) (q (q (w 0x140453184dd119e 0x10642c484f50b56 0x14060058045068a 0x178a26ac00b09a9) (w 0x19042554857849a 0x21f442f8a2509aa 0x12ae29b8ba110e6 0x28ba152c2a51125)) (q (w 0x231e5d8822b09aa 0xa9446388631139 0x1be45dd81150956 0xa9629b852f0b12) (w 0x2bfc082812b0021 0xbfc5b788990fea 0x13ec5d082a508e2 0x106429b85010b12)))))) (q (q (q (q (q (w 0xf52152c045068a 0xcba255c6d11592 0x140634886bb17f2 0x1fd60058b6b065d) (w 0x1ac441089a30955 0x7d44db89070df2 0x23c448288870702 0x14bc29b82a50b02)) (q (w 0xd1420c84f50d5e 0x13545a742a5808a 0xdec577822b0957 0x203434f8bb90fca) (w 0x264c3ef84e5080e 0x1be43db89e3022a 0xa9453184dd119e 0x13d402283450832))) (q (q (w 0xfd2152c00b0b12 0x106607d85330a72 0x2a442c0c2ff14e1 0x20362c089828fcb) (w 0x218e318862f1031 0x2dba44cc78b10fd 0x196437448c79742 0x1152374c4530d7a)) (q (w 0x2ea44ac490187da 0x1141a2890f122f 0x251e18482a501d2 0x11524aac6bf16c1) (w 0x1b9c37284910d7a 0x1af4248804c8dcb 0x258637d89d70dce 0x1ddc39286bd1031)))) (q (q (q (w 0x206607883f107da 0xf524b5c00b168d 0x2c12d4975874e 0x246a4bcc1ff04b7) (w 0xcfc47c497d8df6 0x1d0a4a3c947008a 0x8c58580fb0376 0x13ec478499981a2)) (q (w 0x267e5d4886689f7 0x1b9424381950b05 0x26ae5e185351416 0x48424887371415) (w 0x8c35f89550dc2 0x2fa35fc0431786 0x1d4c1ce81dd0566 0x160c38887310f02))) (q (q (w 0x1b9424384930242 0x2f0c0118a0b1356 0x2fe35f85350086 0x267c03f8ba91091) (w 0x776463890480ff 0xace15982b704bd 0x2960528be100fd 0xb5420a85cd04bd)) (q (w 0xacc53980a5125e 0x2965e185770dce 0x1fe4cf88b700fd 0x66c53982d50179) (w 0x1e5c052839b032a 0x45401187290e32 0x160a052c0431786 0x1fc05281c5090e))))) (q (q (q (q (w 0x1cdc0b2812103ba 0x1afc05f87230e8a 0x13645a5853509f6 0x5400e80190036) (w 0x266407480d10202 0x10c1a2833f054a 0x264c4d187e309ca 0x1d943a8872713c6)) (q (w 0x208c4108829022a 0x1be43588bbb1056 0x13d435789470aee 0x210a03fc5890046) (w 0x10241fd40a58d56 0x1f4c3ea870d0f1e 0x252a05ec46d0a76 0x14440ab40bf9426))) (q (q (w 0x66e005891e832b 0x223a0eec00b14b5 0x171212fc93f0a86 0x243a159c6410c2e) (w 0x124c0d142b795ea 0x5f60be81790832 0x23e216ac58111e1 0x150c440439d922e)) (q (w 0x240426c43fb9176 0x23e44e48958882b 0x31f4488449392b6 0x96c48845819236) (w 0x117e22f88868b9b 0x1364272801d04d5 0x208c41089e31326 0x8c27a86b11776)))) (q (q (q (w 0x24442428b1084d7 0x2c478891d1236 0x1c3600580a68d7f 0x1c34388cba9120d) (w 0x2ee45e58ab08e47 0x11c4391890512ca 0x3a41a287238d7e 0x1fc2c4833f054a)) (q (w 0x1d4e0e387428e4f 0x1bae29785370dd5 0x260a34fc69f11e1 0x29c48247118e22) (w 0x1c441a980a78016 0x121457f469f8d3e 0x21a448d881f05fe 0x1d9600588f1123a))) (q (q (w 0x15cc254849d088d 0x6cc0a3852d0afa 0x1e412e8b8517c6 0xbfc09581250f5e) (w 0x2de44a581930752 0x11c438880a71752 0x2b7c26c83eb0eca 0x1f144c989e30fba)) (q (w 0x15dc34f811509d2 0x1abc00585ab0dd6 0x251c03f858909ea 0xcfc15280e90e4e) (w 0x150c44b4079868a 0x103c3bb407f92a6 0x144405442a587da 0x14b60f588808153)))))))) (q (q (q (q (q (q (w 0x220434fc3811435 0x2d52375c8a71162 0x131425f86c312f2 0x7ac2e6859b189a) (w 0x243c34f88908e4f 0x644439469f929e 0x1a7c393886910be 0xea459d41918dd6)) (q (w 0x7fc1e5469f8d56 0x254c4bd891512ee 0x2272375c00b10ee 0x260c48d887d1192) (w 0x2be445347278016 0x1aac1d486f08ecb 0x157409084ea8eef 0xc22a8733091e))) (q (q (w 0x3c407f802300e2 0x1e3e3f088708f03 0x25644878bb111f1 0x1f5609588048f2f) (w 0x414402812b0955 0x2ea456b837b0456 0x253c48788f90f2e 0xcfc2c4887112b2)) (q (w 0x25ea255c345008a 0x135462648b79186 0xbfc47c48c796ee 0x12ae19f80450956) (w 0x6c2464c70d120d 0xf540f4813f06a6 0x11c45a688c906f6 0x2de41a286bf0e46)))) (q (q (q (w 0x162425585530aa2 0x1eba255c33f00f2 0x2f2420e46bf8256 0x260c17f8be9095a) (w 0x2c482887d12ca 0x150401482ac883b 0x23e448387750a7a 0x2c45b42ad8016)) (q (w 0x22de24f867c8e47 0x2326483869f11e1 0x652480c6990b79 0x3bc20c419583d6) (w 0x247412b88a6923f 0xa943cd494790d2 0x542184999803a 0xe8e00583a293fb))) (q (q (w 0x2642146c00b0519 0x2c1d049918016 0x280e0058a3a8743 0x2b722d2c00b0b49) (w 0x2c23c4a178016 0x28860058ab888f3 0x1cf21b8c00b06e1 0x2c554473d8016)) (q (w 0x28ce0058b9a944b 0x290a12ec00b04b9 0x2c0344a3b8016 0x1f2e00587ca80d3) (w 0x5fa521c00b154d 0x2c242417f8016 0x24b6005892c890b 0x2252dc00b1581))))) (q (q (q (q (w 0x2c58e40098016 0x2a960058b0094d3 0x3a006c00b0019 0x2c461400f8016) (w 0x165600585949187 0x176a553c00b1849 0x2c17145db8016 0x2aa60058c3485c7)) (q (w 0x30b23b5c00b0ed5 0x2c3e14ab58016 0xf2e00583ca8f87 0x232a55cc00b1739) (w 0x2c52848cb8016 0x249e005892694a3 0x113221ac00b0869 0x2c0c5444d8016))) (q (q (w 0x2a260058a888317 0x1bda04dc00b0135 0x2c2e546f78016 0x2b060058af28b97) (w 0x153a104c00b0411 0x2c064454f8016 0x2e00580f88193 0x12aa07cc46b13f9)) (q (w 0xbfc4f644ab84a2 0x4943ea49ed914e 0x8c068874293fb 0x2b2e5c1831e9593) (w 0x271c43881f110c1 0x7d40ff889095bb 0x2bd6004880e95e7 0x227a57ec12f0655)))) (q (q (q (w 0x1bda580c88104ae 0x2cec0d84b0786ae 0xdec1ea8be703d2 0x23244a38b4d08e2) (w 0x9442a9855116f2 0x157c4ad4b0d8a92 0xcfc2c48b0c9623 0x12ac2d5825100f2)) (q (w 0x27ec58889c6961b 0x8c414082a7170e 0xe741bd802d013a 0x25643cb887111f2) (w 0x16240228b0d121e 0x16ac128833f00f2 0x124c48740798956 0x124e4648904873b))) (q (q (w 0x137a255c1050f59 0xd5c5214797923e 0x1b0425683190dee 0x65237bc2ff0d56) (w 0x25645c7894b165e 0x774378419590fa 0x2764586c6ab1193 0x21fc43e8b118d82)) (q (w 0x12ec5ab4b1d90ce 0x343ed44bb8982 0x1e2260c009001e 0x219203cc251068a) (w 0x2b2a2c4c0790b12 0xa1422a4b338446 0x13645b880eb07ee 0x3ae27a8c3b09ba)))))) (q (q (q (q (q (w 0x21e25a3c6651705 0xddc5774b4b85de 0x2d5e17f88cb043a 0x194206cc15f01b1) (w 0x1a1c2248a8108fa 0x11f617784c90c4a 0xde4328c1f9141d 0x2d865ab858896bb)) (q (w 0x1796122860d0bc9 0x260c2a48b611235 0x2dae1a0890496c3 0x21f25c2c0f71209) (w 0x2d865b08b6b96d6 0x21a25c3c6c90869 0x2e6e4788b938682 0x2e76483834110fd))) (q (q (w 0x22ea5d1c07911d9 0x2d845d182ef1462 0x2564546894a975f 0x123c244842a9787) (w 0x260c5d7891a8913 0x2f2603c806c975f 0xe8c23c8b4707a5 0xbbc04186251502)) (q (w 0xf641bb83a288f3 0xe8c1ea4b4787ae 0xb741728b831797 0x25640ff8b47968e) (w 0xb941c74bcd9792 0xf5c1ea8bd18d92 0x1c9c1d4877702ee 0x2e8c099895903fe)))) (q (q (q (w 0x2ebc2a98549179a 0x31d25b0c98316c2 0x2cb25d1c0830c4a 0x24c40ac8b2d880e) (w 0x165a5d7c5110106 0x18942648c7508ca 0x4ac12182d4979b 0x2d865b0891a85ab)) (q (w 0x2c5611286191629 0x18a444881f11101 0x2f8611e8b8297b7 0x2bd25c2cb8510f9) (w 0xe8a57ac00f001a 0x2f8e1ea83d905ca 0x2f9652e80fd15e5 0x186411086430b89))) (q (q (w 0x4a41dd854e8c87 0x1aac0948c8297eb 0x100403b827a97ef 0x79c05881ae97f3) (w 0x29b409483bb13c2 0x152434f40b18d56 0x10d41e841e796c2 0x3022602c3a117ff)) (q (w 0x227a605c1b105de 0x304643f80f30ae2 0x2dee45e8b4d16f5 0x7e452b84bb0b35) (w 0x20fc38044bb8a86 0x12ec27c80cf0e16 0xec02f8065129a 0x4640de8ae709d6))))) (q (q (q (q (w 0x264c528885d16f6 0x304426e8a630f6e 0x2e741bd8c0b12b6 0x1abc0f3887f1276) (w 0x16245b0854909ea 0x280c1808434837b 0x12ee1bd831f0632 0x2f8c380c36f0869)) (q (w 0x20fe45281e91462 0x280e1bd8ab5144d 0x28c61d1843507ad 0x295e5f1837f06de) (w 0x7fc52b4ab594ba 0x28060f48a0095cf 0x7a412d4b7b94ae 0xdec5074c0b8362))) (q (q (w 0x1f2c21a8b029823 0x307e5078b0386de 0x30964ad8c2383fe 0x6f40f388ef1816) (w 0x22220decb6100f2 0x15243b241e7951e 0x8744654c0b8aa6 0x2e6c17f848515de)) (q (w 0x247403c88d90a92 0x2c2613cb61037a 0x168c2d74c2983c2 0x154c3b2891c9857) (w 0x30b60de8b610a92 0x3a4617c48516dd 0x26dc1c48b0c9863 0x23c407e8889056e)))) (q (q (q (w 0x2c3636085491862 0x41408682d50f59 0xc2403c88d9185e 0x2d840de891d184e) (w 0x8dc04182709867 0x244c149886b121a 0xa845aa89110cd2 0x14f42a0864d054e)) (q (w 0x236427a892713f6 0xb2c32986c100f2 0x243c55087b714ca 0x1b0435586f103ba) (w 0x13d458684dd0a92 0x15040148b548543 0x1aac36086cd0a7a 0x77415082ab121e))) (w 0x30cc47886ab0de2 0x309c48e86c10a92 0x6f60de8c2d16c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(5,626466878998989520350699823254),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(15,4685909879624235917343),(16,130868728892618215167950853),(17,548888),(19,1044931881915957381),(20,1148557009711014095),(30,9076870068535265902742),(34,1843241),(38,262472305979671133941301526556),(39,6235720159176139391109),(42,135253286338695),(43,188022797180950),(49,8120721461),(52,1013416030843011231),(54,1376296),(56,1842008535035191302),(58,9408654721493670101022),(60,8121024553),(61,571989053166296435671879008280),(63,1139532208941039644),(67,1148553159809417388),(70,31435318265738591692029960),(72,1062977070912282788),(73,125906229469332),(74,4462669916623847844076646281920645),(77,626468994619173845951755559062),(78,1026924081684324520),(80,144296340892049231935111367390089493798918),(82,140200686010518),(83,140200686026804),(84,1013431975439237273),(86,4503205020737253030085446568378502),(87,792726454291046533),(88,77077212115997645555835028),(89,1139547607808778304),(90,614090199132145361420754821240),(94,17614299422823098871850617961630105604),(95,9298172444022790103112),(96,130857387729065),(98,136901949825159),(99,227055459966998),(100,1139548705978130582),(101,1121524411595014184),(102,7674606730970861240456),(105,86441664369572614550757395),(108,130868064787318511960752147),(113,6235751684923421032599),(117,56831393138683924976347901421247119385),(118,3813571725788170236971808441367844780341665798),(124,6652887869636691537966286678171653),(128,163423802254450952530827460612),(141,1842008533156159492),(156,9335097462319832539309),(164,6973648475517619568776),(167,16712122597),(168,1878056576125435977),(170,65289410611503914898604180),(174,869299194304913561),(176,614083549154545128489636921413),(183,972885831676248197),(184,792726452276879397),(185,1843368),(186,71637415128356456089854150),(190,3189150858733768977521452437874959907559718918),(191,9372053980518049562772),(192,544742282195181601953025523740),(197,4503239673990855957787666187206804),(200,344406965895098727778896629113835508432920),(202,42208100399860140904923431356848472088),(205,140204713033900),(212,9408965512754550874334),(213,557139212270719285252192338054),(216,139648580722783),(219,3166850113202627131669033295454382120826470417),(222,4649124499310699577408),(225,7221112276277194897570290918531170),(231,1860043276859023382),(234,104464746012825),(238,17114325164),(243,9334917291941223202844),(259,1607840598483206217),(260,9408979023550479843517),(261,1878070870179274802),(262,140204712976574),(264,139101979844796),(266,13134550210374361489413),(269,10773132750418941878276),(276,4722938493354809491476),(279,887308094182588581),(281,6973648475517619445893),(284,127006345175190),(285,1324083581899038726),(288,1108012515215138985),(292,13135149190774271000612),(297,227055057289238),(299,140199880548505),(300,7969898756287098986646),(301,16980123808),(302,12953493664),(303,9335047906772287815708),(307,58337681405923517195878537),(309,2596448042192460588517744590389269),(310,140204712927391),(319,1769972931565568044),(321,2941269),(322,1012738319093443747898858815492),(324,107606942200102012205072461),(325,74961961010689599970934920),(326,12483674284),(328,3800484193328966434857),(329,33249297426095926753697845),(330,13134550210374361653293),(331,4722803382067185057812),(333,130870204740245898366582796),(338,32039854962522750940889106),(342,76473634699426769270472756),(344,614083547715527965501539106936),(345,1139536613296603300),(346,1135017066924613713),(347,9335047902374241239068),(353,1107991623152033961),(354,7969754636151019479173),(358,126034354072509867390173237),(360,14905446628855839596585),(361,1108013067185963183),(362,77076105311349373080698932),(364,13208364209916567396390),(365,31435871794171488485277716),(368,65803926046321381885117773951621668896),(369,12953534641),(372,106390194929467784755159071),(378,2821381865111109449723478826477169143526391872),(380,1139541563179376841),(382,19949416080169151068422148),(403,1540287703718494281),(405,12752044182),(409,135252682383510),(418,11275280449),(422,47525620721578901624694724067850338318),(425,140200686035094),(427,135255970693295),(437,1031430430090764457),(440,103915996954781),(453,864795044384989340),(457,4259616578594857141790073091914923799635935276),(462,8265132206215576158260),(464,106115691282591),(465,140200686117036),(469,8301940149613870915734),(471,75564874335441879278198931),(474,77078245219249011094184093),(485,140204712665248),(493,1031427681311695017),(496,224307217989731),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(503,2157849512194005692042686141509236820315312206918329942048),(506,262470492037476332790507159556),(509,1013431422796677148),(512,112163609419908),(513,1540300898462081103),(514,125358017388676),(517,9335174025162966974664),(522,8276064949556524417626995826434114),(524,262471398731795987425350795270),(526,9297825615170408710168),(527,113263121064070),(528,126457260597382),(529,126457663250566),(538,106115355779241),(539,8560140525649903517832),(544,564565947324798962360032346260),(545,16711753881),(546,72241878047170969931948228),(550,9335115477817450897565),(554,15053020595190753755202),(555,99135754568064471581401156),(557,1139514621720789020),(559,5756059760215013621788),(560,120406322233476),(561,8117432183074916401180),(562,125359158239381),(567,484579372508127609298420768501293839138852),(568,869278299422359576),(569,1139538264443191472),(572,631425590774800289088237019289),(574,5111731788787628916499424881221768),(575,140204712763580),(576,9335097462319765594288),(578,140204712632501),(580,99135754559057272326660164),(581,4706086065340196616688798272528408),(585,999898081778991156),(592,16711999717),(595,127005338443912),(597,58035117751989548841205824),(598,99517749108884),(599,9335115473968086614172),(600,15790989457674050715710),(605,9408978994412616229012),(608,1035947774888738918),(613,8117432183076527521856),(617,9297974247152385785886),(618,1139548706582134934),(621,487343506729484181095382454189089465335849),(624,463926291855605782),(627,31133566520766338961817622),(630,140203236270255),(636,9334921795541388165266),(637,864726316317114392),(638,1540297599323021382),(639,31435871794173687508795433),(640,115461676840445294014357598),(641,127006345150630),(642,1121531562783670424),(643,17114800359),(644,38690312137560402881421341),(645,130305551278212),(646,56826646987983072107273790602774519812),(649,140204444491929),(659,15237560095721850101786),(662,8301759998481479745564),(677,14610298741271156064322),(678,106390195064580722116984864),(679,1148522370128224406),(682,139104060407987),(688,2555846082366163931527589801771038),(696,76473708689117830140108952),(700,38689205319405180285083677),(704,1148538864144252992),(706,31133566534280437654290505),(707,1044931881915957257),(708,92369178271848),(714,1148553160883183793),(718,1135013220110745630),(722,127006345101462),(724,15436906723),(730,7084351434311667490839),(731,1860043277731438630),(733,8744747577974843482260),(737,66796988920401885345120297),(741,71939646596761015184359593),(742,1139536060788539456),(743,2190757759251544668348219971371016),(745,188022796787734),(747,102767107283366575902031892),(748,106114013454486),(749,1148557009710751925),(754,140203236311209),(785,107598235323386771133341701),(788,869283249305419806),(793,1026926830060470372),(794,6641629589740938756126),(795,801732003204415590),(796,810717208602116126),(798,200118431940684),(799,200118431744044),(801,125907236135081),(804,8781695134059420057773),(808,1013416031648293021),(812,1648378493358686254),(813,1648386740299874350),(822,1144045712428351662),(832,140199880654998),(839,229256362475570),(843,135802303979684),(847,140204712902849),(850,140203236540585),(863,1134991228871524484),(876,2039977),(878,3547457),(882,67798375982450341819159346552366448702),(884,945896811412457682159788343342),(885,567512383363743768),(889,115458540767839879129153630),(890,138553767559237),(891,1148557008100040852),(896,1139516821281841321),(897,6494042136800291520647),(898,138551418675230),(899,1769950938648330244),(900,9335178524913900683425),(901,1787965337157812228),(902,17114833089),(903,1823994134176776196),(904,1144020418157330484),(905,1842008532686258180),(906,1139536613766406320),(907,194069977038868),(908,14499618272979467206722),(909,3547445),(910,187473041489942),(912,1540300899669893193),(913,1139532763663155307),(914,30226798274494133749325845),(915,1134976379625111576),(916,14942340130748496445506),(917,711654512695975969),(918,3186967),(919,9076834016645147377832),(920,3252503),(922,139104060145843),(923,3350807),(926,106115557081245),(927,3547417),(928,3186971),(929,19948382936384840604368900),(930,3350811),(931,13208413748962578186278),(932,999895335282401430),(933,3547421),(934,163423802254450953630540414980),(935,106114617442454),(936,3547423),(937,1967557159285659863264795627143172),(938,3350817),(941,3252519),(943,3350823),(944,8302034728504513470614),(945,9408965512753745215647),(946,9408979010356272168990),(947,2150158270770895451292580360273924),(948,1783483730447679532),(949,140200686035104),(950,114912388505734),(951,2150187984958800258232302042628102),(952,127005539770518),(953,3285359),(954,990890882524545076),(955,140204511576257),(956,38690090808160015769411609),(957,16711950489),(960,56826646990458952185835531306115702790),(961,9224187271956723900440),(962,113263121064073),(963,1013420428419653785),(964,1148557006153687193),(965,9372085499666247958556),(966,1612345298226061350),(967,74961592161355625025765400),(968,247610980104290664207699984388),(969,1139516820744831124),(970,9334867739701273673756),(971,6896281736640668729075604004249606),(972,756685010740740136),(973,252563344724350999821138575364),(976,21269757543346214365297005674463756296),(977,3481929),(978,9150431836805820104824),(979,1026900988382969956),(980,900800198816596040),(981,864795044452089920),(982,864771401797632064),(983,138548264091780),(984,9076834016644946051240),(988,12544812889798481444884),(989,1071984270167023791),(991,196269000294468),(993,140203236270257),(995,136351522684969),(997,139101174472878),(999,1143994578694602878),(1000,136349642825769),(1002,8264830478787793682528),(1004,1540287703315718166),(1005,1035908187637710950),(1008,9150598492536651907224),(1009,3514721),(1010,76169005104756331037794369),(1012,684627416702812184),(1014,1144045712428294318),(1015,136901949825174),(1016,886453928013460644046087454726),(1017,99517748903973),(1018,1107991623152009366),(1019,106114214781063),(1021,1040442026653720711),(1022,3481959),(1026,1008886589873487968),(1029,113263121064087),(1030,1135006623040979070),(1031,810728206269186100),(1032,657604719426961424),(1035,572010483688054813),(1036,562167573797939605874769175981462533611526),(1037,4686017983608820858902),(1038,188025011970118),(1039,864775251229179968),(1042,16712122569),(1043,1121500772766572697),(1046,107598382910851808959569961),(1047,1026930674324283433),(1048,139104060145757),(1049,3137877),(1050,1117012568181407864),(1054,1148555359906750654),(1055,631425891714888518797667762206),(1057,1148553157863162006),(1058,8560104494653659848837),(1059,2040009),(1062,127008962560169),(1063,15385071003414905503780),(1067,9076843046387410583687),(1073,27716837426),(1077,13208413752811003355174),(1078,9076770959651415163015),(1084,106114684551327),(1089,1139538264174731440),(1093,71335183677961894102401192),(1094,108312164229252),(1100,9372085499664435216408),(1104,1148557009710989375),(1105,1062977070509400240),(1108,129757942775889),(1109,711649014467035166),(1115,1062977069368598727),(1119,13208413748962577801223),(1120,9408969986663605567636),(1121,140204712902837),(1122,1116976830361927800),(1123,1139536614571548822),(1124,1148555360443547820),(1125,140202632167596),(1126,38386973837475527985987606),(1127,544987238132531220),(1128,70126110225834137407889544),(1129,1035953266741813289),(1130,74960817064825511073480744),(1133,981897982155882520),(1134,1044962122311188646),(1140,77078356043831939894247452),(1146,1044962122311188649),(1152,1130533264413204676),(1157,626466878999079603339101806748),(1163,1008912431550988384),(1167,32039965665502439871258630),(1168,623996135822102931948101140628),(1169,1720445434923434075),(1170,1139516820744937641),(1171,1139548159443722414),(1172,17114800360),(1173,106389936675054052161626144),(1174,140199679328406),(1175,871548476862227118710610714641),(1176,8302007721203017785480),(1178,139100369068205),(1179,815249400700018821),(1180,1035937877538168884),(1182,1148547662855143593),(1187,7084364945110549643288),(1194,14093889002891697938463),(1200,34894767853309693674704912139076398827576660312092),(1205,12953551008),(1210,106115489857695),(1212,139103321989273),(1214,1135012667871715449),(1218,1540287703919870025),(1219,1540287703919820879),(1220,54407307126829604659429416),(1221,846776247090651269),(1222,1071967223843987592),(1223,3416421),(1224,8302007725051375820960),(1225,3383639),(1226,2810185),(1227,1071984270166614182),(1228,17614339972782491530958064045432913926),(1229,103668635803040358059900936),(1230,140204713017564),(1231,9334921779597931872280),(1232,572010485164589076),(1233,3383679),(1234,1062970470419120180),(1235,130304208306228),(1236,1531279404549349396),(1237,37272551673409786611934120211424960327099275796503),(1238,1134995623226376222),(1239,8302007698110253547656),(1240,13208364209916567396422),(1241,977365239832772680),(1242,977347096280104984),(1243,140204712886460),(1244,138550545686593),(1245,4722803376017522294813),(1246,1148557009912316094),(1247,3468402265406323589140),(1248,9150310206077084893214),(1249,1121526064084385918),(1250,32644834507279763644121108),(1251,869283249036984350),(1252,1148557007965921461),(1253,38690312137562603112677408),(1254,38690312137562053356797984),(1255,188572150300692),(1256,544987236656513044),(1257,106389936675054051356319776),(1258,9150598458997050638366),(1259,115457101795697489711996990),(1260,1148557007965823149),(1261,2941271),(1262,1139540463332106397),(1263,140198873915542),(1264,140199679221910),(1265,3416405),(1266,2892117),(1267,995384038536683655),(1268,8597047484457519939624),(1269,38689205319407381657468960),(1270,7084364958308850204702),(1271,2793757),(1272,27807802878564067291856908),(1273,140200685936800),(1274,103064505213886385210654752),(1275,8006751703237483102272),(1276,9371923354684687646792),(1277,140204713017532),(1278,1008890439305035872),(1279,8412724170455587283040),(1280,869283249036443676),(1281,1148557006153883817),(1282,3800484191129942917140),(1283,9261116804849248575636),(1284,135802303979668),(1285,15053020599040051101762),(1286,8006697660043565269044),(1287,106115489931424),(1288,1013420427815624854),(1289,1013430875927609497),(1290,8006589573650897764380),(1291,106114684543133),(1292,13134635780416750518308),(1293,139103590645948),(1294,8523301094991663906948),(1295,8560320674033514651784),(1296,139100905914525),(1297,2040024),(1298,139100369043604),(1299,106115624304809),(1300,846776247359185044),(1301,1148547662922252463),(1302,9408979015856314253487),(1303,1139548159443738805),(1304,9408708774586079322272),(1305,106114684551325),(1306,995347200601145364),(1307,104464947265671),(1308,314470321470415540720478142508),(1309,105015844151461),(1310,7305671843998910709895),(1311,1139548159443640477),(1312,107598235332395619655786537),(1313,139100905971886),(1314,1116972980930379896),(1315,139102986543292),(1316,139101979771037),(1317,2793781),(1318,2924885),(1319,31435797993684394429415444),(1320,139103321989265),(1321,14942340133497141215263),(1322,1071984270166769830),(1323,1148557006153785504),(1324,104465350074518),(1325,140203236073608),(1326,6641553030194527731764),(1327,725165861937872960),(1328,725165861937872926),(1329,576527279736979476),(1330,3383655),(1331,1139536614907093149),(1332,9335079428127093751968),(1333,1585336894332870685),(1334,761196308224704647),(1335,1139541563179573424),(1336,140199679279254),(1337,1819512527466643500),(1338,17114800344),(1339,1144039663100477509),(1340,1139548159779184797),(1341,70125667436395982534803588),(1342,815249400431542405),(1343,1044930232648499336),(1344,8560158544446727987336),(1345,106115624149152),(1346,1139538263033618601),(1347,1013431976714305681),(1348,981897982156251301),(1349,99517144924293),(1350,8301940149613870915732),(1351,139100368904340),(1352,1144052852475240513),(1353,905329639316308104),(1354,1143998428126150782),(1355,1139516820409262233),(1356,1031427680908943508),(1357,74961665718648338935627924),(1358,1139540462862344349),(1359,3449175),(1360,1148557009711120606),(1361,465523892308108917260798054164442099269636),(1362,106115489857681),(1363,1139548157161939118),(1364,1148557008502694056),(1365,881489781753121847771413585988),(1366,188024609292310),(1367,8412616116501197168692),(1368,12148048020),(1369,1540300898059354182),(1370,5172640904928366745990497261060148),(1371,103064763441275221303672900),(1372,12953321629),(1373,1035937876733272169),(1374,1139516819939500185),(1375,1044962118485704840),(1376,1040433780048076967),(1377,3514711),(1378,103366241001619),(1379,139100368904339),(1380,1106912743459423043588),(1381,869294245563105428),(1382,139100368904325),(1383,1531277205525930013),(1384,107598124629397786098835497),(1385,1032544755960121347877407989797),(1386,1026930679088717888),(1387,1031423832416788613),(1388,140204578291884),(1389,3514697),(1390,869283245211238424),(1391,1531279404817907785),(1392,98966515687445),(1393,1148544910586355878),(1394,1135006622168555654),(1395,9408979012005607579801),(1396,1026930678283411508),(1397,99517144965253),(1398,810732055700734004),(1399,12617949348),(1400,9076816013242425368754),(1401,869283249036984348),(1402,981897982156111924),(1403,14610298737421724516418),(1404,140204712902815),(1405,7084401004151520624668),(1406,104464746012807),(1407,103366241173637),(1408,6678424000345822969884),(1409,1139516821281775776),(1410,9335097462319832473764),(1411,77078245480477030733963436),(1412,130869466744369514490789896),(1413,106390195037559124553629725),(1415,896286151345405972),(1416,1148557008100360373),(1417,1148557009711120574),(1418,1031432078955454612),(1419,197368243322900),(1420,7084364959959796064320),(1421,1040437078246555688),(1422,8191345244216402280472),(1423,1062975421308764229),(1424,8560194582591139020881),(1425,7674606730971398152334),(1426,1139548160517480621),(1427,267426484283635825973005680660),(1428,8560104494653659881605),(1429,13208364209916567371849),(1430,188029844250712),(1431,76776087393675866914365544),(1432,76169411045732989051043988),(1433,7121258459653295210629),(1434,98966247776308),(1435,12654934864457913368612),(1436,14093889002893577035807),(1437,1148557009710989502),(1438,9335079442970970595496),(1439,103366240837765),(1440,1148557008569901229),(1441,13208364209916567396425),(1442,7748766872050519959116362566647870),(1443,1148524019999645856),(1444,9371972933313453039716),(1445,106114214789279),(1446,106115690905630),(1447,139105000005820),(1448,9335174023512826806453),(1449,38689205319407381657157652),(1450,981897982156210240),(1451,1148539963723653289),(1452,12617949317),(1453,812120101089506725772176728081),(1454,1013416031178530973),(1455,140200686010534),(1457,1026940575633997924),(1458,1148557008368713906),(1459,2040039),(1460,1144019871287582878),(1461,138550545940601),(1462,86871620378757),(1463,12617949332),(1464,186923151458371),(1465,1040435979675148435),(1466,4021795574921199894572),(1467,139102986346669),(1468,1134976378819821592),(1469,77078355922221554003591196),(1470,1144050652847792159),(1471,423388948413464596),(1472,1139542110049312935),(1473,106115557138606),(1474,138550545940501),(1475,1148555906642223273),(1476,103669226351078687398985736),(1477,1044928033289609351),(1478,136905708282009),(1479,139654889455711),(1480,9371702663459204046949),(1481,864774699459543093),(1482,98966516703367),(1483,13208337187768711176199),(1484,2040040),(1485,864790094703173696),(1486,1144013271600185465),(1487,9335065929974206242976),(1488,106115557138460),(1489,8302007721202883567769),(1490,4138096883630202113681146359382149),(1491,881489779466072385641662685252),(1492,139101174407316),(1493,3481957),(1494,972865490711134341),(1495,103371459517200407838490712),(1496,139101174407332),(1497,9408852908468201922720),(1498,138001327235220),(1499,12544925484194460270660),(1500,1135013221117378686),(1501,576527279736995862),(1502,1139548160047939757),(1503,106390194929471083827011616),(1504,13134550210374026240036),(1505,76168562355878614786637896),(1506,14093884495993535733819),(1507,38689205319407381657157654),(1508,11275280488),(1509,1148524020469432480),(1510,564568668182813985003892023432),(1511,139101174407328),(1512,5172638446578192265074828335456412),(1513,124807187701924),(1514,1044931881915850887),(1515,628942455813101224312129699972),(1516,9224480046622554079378),(1517,869283245211238428),(1518,129661131472793214655168520),(1519,139104999932013),(1520,869298644079419559),(1521,1148524020469407904),(1522,58337312349436052207304725),(1523,9335165015761937146024),(1524,1031423832416747653),(1525,250092300385911634847986851862),(1526,136905708331209),(1527,140204712542383),(1528,135252078354582),(1529,125358017388709),(1530,1148512474322165913),(1531,140202632011929),(1532,574465840824801729019882274969),(1533,1135012667871666273),(1534,1603340298196131908),(1535,7121298999747663962272),(1536,140204712624301),(1537,140204712566957),(1538,58337607609941672504590495),(1539,106115489988783),(1540,106115489988767),(1541,9408978993857222664256),(1542,16712122473),(1543,9335169515514481582200),(1544,1139516820744904864),(1545,8560081976655523029127),(1546,9335183041156771053688),(1547,106115489988671),(1548,1117012568382709880),(1549,76473708657583836319948920),(1550,139104060145851),(1551,139101174309024),(1552,1026924081281597608),(1553,1139534413736255641),(1554,76776124467317896710701152),(1556,77077212115997095665803412),(1557,13134568226422474448932),(1559,140204712566932),(1560,140204712566805),(1564,1107989973884592297),(1566,122608969900183),(1567,14631461015),(1568,139103590383803),(1569,1589841045326987352),(1570,1044962122512498852),(1571,139100368904345),(1572,8302007724501753921695),(1574,139105000005852),(1576,1878054376833458205),(1578,7969898762884168753285),(1580,3579091737045083799572),(1581,5571353611107091849236),(1582,129757943029936),(1584,1062977069301235887),(1591,1031423831812808851),(1594,8560302678878136598664),(1598,140204712960220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7419681a701c5 0x1aac2a7828d060a 0x218407b88a481c7 0xa8605888ba834f) (w 0x22ea586c34710f9 0x154c2a48b0d17ee 0x3112586c983037a 0x14440aa4b618c0e)) (q (w 0x21c407b88f882ab 0x1ebc1b8898a984f 0x4bc0968c2d847a 0x1aac1dd89e1065a) (w 0xd1c0de4c3385fe 0xc7c15488ca986b 0x4943d782230066 0xbfc355886d02b2))) (q (q (w 0x20c5e680830a22 0x23b41f586f50a22 0x17944b742a980f2 0x25ba2f2c407081a) (w 0x1f943b882370e8e 0x1d1e17f84eb022a 0x21b628880831261 0x101c2f28c379296)) (q (w 0x299441186b10e8e 0x13643db89e31326 0x16ac61a887d0552 0x23b40de854909ea) (w 0x2c344ac898300f2 0x1d1e5c587ae8bcb 0xd1c43e8c6f15ae 0x17944b282250c32)))) (q (q (q (w 0x1e447681bd05fe 0x290a2f2c1bd1372 0x19042e249b98cca 0x230c43f4b0d8c32) (w 0x17940de8549068e 0x30ee20784ea986b 0x223c622c1eb1519 0x14445d14c4b9102)) (q (w 0x2f362888bcc9747 0x2bdc2b0815f0e15 0x133c06645258a4a 0x1d447740cd83fa) (w 0x1b043558b0680eb 0x6c41db81d4960f 0x290c03a823d160e 0x298c0748319095a))) (q (q (w 0x152403c85530dfe 0x27e4220407585fe 0x259c26c8adf14ee 0x16c45d78a768883) (w 0x1edc3de89931756 0x83c4b385a30882 0x256c27a831b0126 0x110617f877112e2)) (q (w 0x157427580d50e85 0x22c0478525091e 0x61404480cd10ba 0x264c1e283c70306) (w 0x1edc01a806f0e96 0x137453187cf0f82 0x2a5422080e9020a 0x2bac461878b12b6))))) (q (q (q (q (w 0x4cc01180751792 0x6f42a484f5186a 0x3f443340758bca 0x16f2044cae110be) (w 0x14b444840cd8c32 0x2be40d343c594c2 0x149653185530a92 0xcec296cbf71149)) (q (w 0x1bfc29285530a92 0x27e651086d48a4b 0xcec530c34710cd 0x13641418b42975f) (w 0x16ac27a8ae911ee 0x313e31288a2986b 0x191c17388fd186a 0x23e415681dd0cba))) (q (q (w 0x194c355807911ae 0x1aac5508b3b0676 0x6f42f280750a4a 0x78454d45258a92) (w 0x17962bb81b10252 0x149461ac33b120d 0x227203ac1bd00ea 0x290a0dec8bb1866)) (q (w 0x27242314525960e 0x2c1e1c389b688c7 0x118c583834710bd 0x154c2978589037a) (w 0x2de2231c0750a6e 0x118c0998b01188e 0x118e03a85530a6e 0x2242580cbc311d9)))) (q (q (q (w 0x189413c4bc39896 0xd1c1ce4c3385e2 0x118c03a852f10e2 0x88c4fe8680873b) (w 0xe142924c53843a 0xe74629895915de 0x118c2a4807911c2 0x77461c439d85fe)) (q (w 0x1aac17f838315f6 0x7741b88a288707 0x52418f45258772 0x5140ee821d1453) (w 0x1aac17f8a71065a 0x315e1218a7095f7 0x28a610e80771451 0x23b262fc12b18ad))) (q (q (w 0x246a631c0791622 0x12144db4c65868e 0x3192634c89d18cf 0x318c58e8b1116ae) (w 0x1aac19286f0963b 0x20c288815896af 0x16c407d821a98cb 0x1fe44f1898f09be)) (q (w 0x31944a586f50f1a 0x168c5ab8681051e 0x2bec11b824512de 0x2304049807909ea) (w 0x4cc20e81ff03ee 0x4fc62b87ae8437 0x1d5c10d8105021a 0x7dc634853914a6)))))) (q (q (q (q (q (w 0x2de40118c6305fe 0xe7458e81331622 0x86e2a480750a5e 0xccc19681251859) (w 0xbfc085852514da 0x28a43d7439d8d56 0x29c4196812503ba 0x2f723abc6ab05fe)) (q (w 0x10340a987ff00b2 0x9144b78b570f1a 0x2c041f88757046e 0x13d420e8a6d1182) (w 0xe761ce813300f2 0x4140868c5f0f5d 0x2c4410d8b47073a 0x118c17f8c63163a))) (q (q (w 0x86e03a852f0a92 0x2f8c1b6837d1461 0xdf6288893086db 0xe76203884d1271) (w 0x5e408f809f0339 0xee44934179923e 0x1b04231c6f1033b 0x2412514c6ab0eaf)) (q (w 0x152410d86ab0eae 0x28da10dc0750a5e 0x4244024a318256 0xb9c1464a378206) (w 0x189413a8afb85be 0x2c4619d886884eb 0xd0443e8af910c1 0x2c7610d85530a92)))) (q (q (q (w 0x2c745abc34110e1 0x7844534b1d8436 0xa844764bdd9402 0x236405888a68543) (w 0x2c65ee82a10796 0x22ec48d87f70f5d 0xeec51842a191da 0xf2c46c88a70f5a)) (q (w 0x2f7408181090542 0x2dec44440b18162 0x2c60588885113a 0x1d429b80790676) (w 0x86c2a48b1d0aa6 0x243c52f83ca963b 0x1a7c19d890e96f7 0x2c744ac821b0a92))) (q (q (w 0x7940fc88a6963b 0xdb60fc836c985b 0x21a262fc85f10d2 0xcec631c87d0d3e) (w 0x31a610d85490682 0x31ae0ff81f71111 0x2432636c84d1225 0x2b624fbc9f704b2)) (q (w 0x2f441eb4c7185ca 0x1dde1d48a0f0eee 0x14bc2a48a290e4d 0x2f46634813300ea) (w 0x2f4261dc11f1875 0x246a5e8c21b0676 0x1d429785491452 0xcec6348b1d03fe))))) (q (q (q (q (w 0x1a7c46c4b1d8436 0x1ddc48d4c6991da 0x1e463486ab0eae 0x5dc184852f0a92) (w 0x2c7403a8bd10436 0x2bba10dc21b0676 0x8743fa4757844a 0xa323bbc31f1412)) (q (w 0x1fc258ec3b70762 0x21344b847f18b46 0x47427587d9080e 0x24ec1f98a770e16) (w 0x2f4627a8c3b084a 0x1fdc44f8ac70f9d 0xdec57f81b10a6e 0x36c27c4c7385fe))) (q (q (w 0x28bc60880c903f2 0x1c444928c7312b6 0x24744c1852f120e 0x7e41c08a0e8e23) (w 0x1c06380887898e7 0x23bc03a83410e21 0xd1c10d887f00f2 0x2ffa388c21b10fe)) (q (w 0x227c0d6838102d2 0x14dc5a681e90252 0x30942a485530362 0x1e2c61a4b4d923a) (w 0x260c3888b4d0a6e 0x1d410d807911de 0x319461d894c97ff 0x24ec27a80e9123e)))) (q (q (q (w 0x20c5e68c64984b 0x29dc58b8b2a979b 0x168c32d8bcd129a 0x31345218967055e) (w 0x30945bb80c90da2 0x25c4297854909ea 0xbfc5758a950ee2 0x204c2ae807911de)) (q (w 0x256c0f588bd14a6 0x260c3c5853917fe 0x86c49d80750e22 0x31345e68a768cb7) (w 0x2ddc0bc80c909be 0x278c41086b10786 0x1f343e289930ea2 0x22f442e855d0cb6))) (q (q (w 0x13d40d981eb03fa 0x2d3449d852f0a92 0x1e2c5ff895b00ea 0x23bc4c18aeb152a) (w 0x5e610d871100f2 0x2f442548ab709bd 0x28444a6859b081a 0x13d457b8561184a)) (q (w 0x24ec290852f0a92 0x1e2c29c8bff12b6 0x2a543b8897100ea 0xbfc388898315d6) (w 0x5e410d807911de 0x15861db8a428a43 0x259c11b875703aa 0x122232dc9b10baa))))))) (q (q (q (q (q (q (w 0x2844463894d14ee 0x22f432d87ff15b6 0x13d424784950aba 0x2a543b8897112b6) (w 0x1e447782ff15d6 0x10ac6268a768913 0x2ddc20684a90192 0x1e8c508894d0b36)) (q (w 0x5e424485210f92 0x2bac54a877112e2 0x14bc2a484f505fe 0x1e447789830e22) (w 0x86c5ff895b00ea 0x1d43888b4d186a 0x86c4c1807911de 0x1b440c3845e80eb))) (q (q (w 0x2dbc07488cf022a 0x5e60de86c108b6 0x21a20dec115119d 0xd4c4f6421b88e2) (w 0x5e407988cf022a 0x2e6a0bcc21b0b12 0x289a053c179014e 0x227448d85251742)) (q (w 0x5e422d8b6e82f3 0xea41c08a2682f3 0x5e45cd890515c2 0x46446780e901e6) (w 0x29e2c4821b014e 0x29c49586ff1885 0x233a053c4f50366 0x2dbc0748a570b6a)))) (q (q (q (w 0x1dac48d445f88b6 0x117e17f845f08e3 0x454244c3530b69 0xbfc22f80f3119e) (w 0x123e52b890488bf 0x162410d845f1736 0x1de43a940a7814e 0x1394495801d0086)) (q (w 0x264c3f184d916e2 0x208441480d113c6 0x1ac45dd8a631046 0x29e27a80a70dfe) (w 0x117e4e48b071111 0x90c09880db02f1 0xbfc1a981e316be 0x162422f891b113a))) (q (q (w 0x241224ac5370a5e 0x14bc24a88f111d2 0x11c224ac0a70a6e 0x117e29b852f08be) (w 0x125422f848f11e1 0x217a22fc0a70b12 0xd1c433887d160e 0x29c297853708be)) (q (w 0xb9407140a780ea 0x38e1d483d305ba 0xdfc04481bd0a9d 0xea436080e30702) (w 0xd0443e8a5710fa 0x6f618485891736 0x1b041e5838101c5 0xd04434887d10be))))) (q (q (q (q (w 0x29c0de85370b12 0x2a8c48941bd80ea 0x24344f4861307f2 0x11c607f8ac888bf) (w 0x29e053833b0379 0x137449581d304d5 0x221a0dec6ff09ea 0x13ec0bc8905157a)) (q (w 0x280c4a341798266 0x20fc478426b8266 0x9ae0998b7904d6 0x241415a809308f1) (w 0xbbc10483d288f3 0x11e424ac6ab0752 0x30bc478447983f6 0x2d1c24745219236))) (q (q (w 0x6ec2be8479091f 0x1f740bc826b0a42 0x13a4467899301d2 0xd2a2dacbc909ea) (w 0x5e407d80030efe 0x2f2403c802301d2 0x2ee448240038266 0x1aac06f88428cb7)) (q (w 0x44e23c83530226 0xb5447884ab0a41 0x7d4089857c85ab 0xb5432d8a570366) (w 0xd2c3be87070026 0xc26e89e30fbe 0x454135811f023a 0x1e401184f50b6a)))) (q (q (q (w 0x123a001cbc90266 0x4cc27d81790302 0x2f24001852f0a6e 0x44e24a889c8007) (w 0x44c0bcc1f51571 0x1e443ac87f08227 0x127445041818e0e 0xd404f8423034a)) (q (w 0x112448984070302 0x2434041862514b6 0x212c2548469096a 0x6cc5ee81f30afa) (w 0x22241f581330046 0xe24524409f8d56 0x15b42b78bf516aa 0x222448d80b1114e))) (q (q (w 0x20c31284488163 0xfac2038427121a 0xb1440f41818952 0x127c376426b82ae) (w 0x212a16ac423093a 0x12a4266857d038a 0x189452d82d50892 0x2c413585170106)) (q (w 0x1b04355809f14da 0xfac089891b1112 0x278c3fe87dd09b2 0x3f407f80f10ea2) (w 0x1f143e4899301d2 0x13a4467806d0f9a 0x1e42bb84f50d5e 0x2c60d98a9a813f)))))) (q (q (q (q (q (w 0x20a407487e30afe 0x13d435786b114c6 0xa8c2a7426b8aee 0xea404183d304f6) (w 0x1c3415a82ef0c4a 0x27cc0d981fb0afa 0x44c56789e30fbe 0x128c2b942b589ea)) (q (w 0x153a1a5cb3b1626 0x1614486447983ba 0x123e30c86251222 0x130c24ac53f16a9) (w 0x2614444890d133a 0x1f744f18993159e 0x292424a44ab8fbe 0x15be3238389133a))) (q (q (w 0x212c2b684c716a9 0x6ec0e888a70eca 0x12ac2be856f1112 0x2a1433f84a90936) (w 0x191c49e8913091e 0xad448d847905ce 0x13d404f81151792 0x23b43c48884813f)) (q (w 0x1e408982b591b2 0x11e4323899c8227 0x12ae312844a891f 0x168c16683eb15aa) (w 0x51452d891305aa 0x16ac355812b028e 0x19c433289f8898f 0x15b44c6819a8adb)))) (q (q (q (w 0x189416683eb0892 0x1f1426382c50a2e 0xb5427a86af09d2 0x168c36086ab0256) (w 0x207c03b8a5b1226 0x22242c0848f022a 0x14dc15a81131236 0x1e4001809f0a5e)) (q (w 0x45413540038aee 0xb04521409f9776 0x130c17c86cf0d0e 0x199434141138c8a) (w 0x11dc1b98a4315f6 0x1b0432286cd0d9e 0x29c03a800284d7 0x278c19d81bc859b))) (q (q (w 0x1ac441487e31046 0xcca0dec6ff09ea 0x2414355810b0a4a 0x235a263c8ed113a) (w 0x2a122b7c885188e 0x12a449788f70c4a 0x7cc4e988a51092 0x15ce37f81b303c2)) (q (w 0x1c2c32683f911f5 0x71c08e86d305c2 0x203c12189df114a 0x3a4084810309be) (w 0x11e41c485731536 0x8c2bb86af160e 0x139402181150266 0x2bba2b9c6c109ea))))) (q (q (q (q (w 0x1a041c28581843a 0x15bc2b988870b0b 0x21222b7c115098e 0x76e22481db099a) (w 0x208c4f180790add 0x20844c988290fc6 0x1bfc5dd84f50d62 0xb340de85370a5e)) (q (w 0x29e03a80a70266 0x191c13d82a30da9 0x29a2b7c62505ce 0x253a053c2cd0676) (w 0x23c2166c8f90126 0xe0c5b7457386da 0x25622dac17716ba 0xdb61b688f9151e))) (q (q (w 0xdb404484bb1139 0x3a410d852101e6 0x16240538075119e 0x45417f84888977) (w 0x15ce2b988f88913 0x4541a9848910d1 0x229434d87628913 0x23e408c83a90c6a)) (q (w 0x1aac244886711e2 0x29c25d8489822a 0x3a41b685208977 0x38c5c383d286db) (w 0x18d61d48379141e 0x1eb402a80730515 0x175c31285b5020e 0x243c1c187571316)))) (q (q (q (w 0xdb426f83eb0c6a 0x5dc27a86af05fe 0x16242b985890d56 0x38c63883d286db) (w 0x2d7c11e8b471706 0x246a2b9c2ff0752 0x15ce297857318ce 0x11e4223805305a9)) (q (w 0x1f2c1bf88f709da 0x16342c5805900ca 0x295c09e80e31092 0xfac0da86c114a2) (w 0x137c31c8493120a 0x23c4044888711f2 0xdb4355857310ce 0x1f343e2873f13c6))) (q (q (w 0x12242c484f509d2 0xdb605380750976 0x8f40ff8c531595 0x122617f8b5f168e) (w 0x2f2446780e90a42 0xccc25681dc8927 0x1eb225dc2ff0d56 0x90c25d8105021a)) (q (w 0x124c08a8a7106a6 0x2412249cbc905fe 0x13b65e488f1156a 0xd4c244813f168d) (w 0x148458c84ca8913 0x13b4249852f0912 0x184c21144899792 0x1634223844f00a6)))))))) (q (q (q (q (q (q (q (w 0x158c5aa44938ace 0x13b632585670997 0xdb2290c1670315 0xdb603a80a70912) (w 0xd1c0748c2f10f9 0x161443e4489919e 0x16242448115068e 0x1fa2244c07506da)) (q (w 0x15ce42f8107021e 0x14bc1a38c6710f9 0xdb4530836d0912 0x161617f8c568913) (w 0x1dc42a8c6f1021 0x203a2c5c06f00fa 0x62c03b806f02ce 0x14444d7418b82a6))) (q (q (w 0x16d661888ce8b1b 0x1a046298385062d 0x16d408a863585fe 0x16d603c88e112b2) (w 0xfac37a84930551 0x24c6178145028e 0x24c61786f48553 0x2a341548c648cb7)) (q (w 0x3a44f184d90cb6 0x13a446783450f8a 0x343cc42a989ea 0x159c2b18541020a) (w 0x230c4ec84ad126e 0x1e447682ff0d02 0x12ee08a84ba8cb7 0xcc41218c030f5d)))) (q (q (q (w 0x43435582ff0d02 0x45432d84bb020a 0x2b7c45842a98552 0xaa42da44bb915a) (w 0x1d4053836d0912 0x16d61f58ba28553 0x278c2d584d915d2 0x13d427487c5055a)) (q (w 0x241447c807911ae 0x13d456f82ac8cb7 0x2b8a156c8f7120a 0x139449c8771048a) (w 0x13d415687b71326 0xab603c88d70d56 0x264c27284071261 0x144407484dd0f6e))) (q (q (w 0x454156808318ca 0x235c27a86ab0cb6 0x122415488f900f2 0x1f52154c075014e) (w 0x18d4575831b01b6 0x23844ac82ff18a6 0x29f43d742ad80f2 0x18d617f81250256)) (q (w 0x196e26486250d09 0x18d65e48c2f0c69 0xc5457d867704f5 0x1b0436689b706e6) (w 0x50c0a0859f0d7e 0x18d409f8105021a 0x2fac4a541419792 0x4cc5bc84c7083a))))) (q (q (q (q (w 0x5045e48c65185e 0x1eba263c0790a5e 0x19c63f286358486 0x43433889d908f1) (w 0xf1c0a084c7020a 0x14bc5e48bbb0786 0x1ffc56184fc8283 0x25bc3c6840d098f)) (q (w 0x20344a58237048a 0x31946178133083a 0xab40a081151792 0x1d4053836d0552) (w 0x18d440644fd8912 0x13f4082810d18ce 0x14bc5e48141022a 0xdb424482a9055a))) (q (q (w 0x4020a0c075014e 0x1ee427380d3007e 0xb541be88f717d6 0x4c03b8a5b11fa) (w 0x4cc0118aed0256 0x6943e289e30d56 0x13d427487cd0ea2 0x34e041856e807f)) (q (w 0x1dd4626803f091d 0x2eec1e183c70c72 0x2414360807911ae 0xa943cb403f91f2) (w 0x40629984f50812 0x23dc49c84c70f19 0xcc411b80d311fa 0xb9c3ba8555127a)))) (q (q (q (w 0x235c35584790c8e 0xfc08a890500f2 0x1224154852f0282 0xfe03a80a706da) (w 0x34e4a8884d129d 0x5060538b57007d 0x108a06cc2fb01b1 0x2e92154c4ab041a)) (q (w 0xfc44a78b41044e 0x137c1f582a9127e 0x51c09f845d08b2 0x2dec1a58be503f6) (w 0x201403b89590796 0x4a41d48a31024a 0x13a43e289e30d56 0x243c18484f5022a))) (q (q (w 0x2a6a154c07911c2 0xab65798891146e 0x256417dc37f07a5 0x243c1d4847905ca) (w 0xcec154807911c2 0xfc05380750282 0xaa602382708283 0x2db4098864b046a)) (q (w 0x2fbc23c83070aaa 0x1f2c1bf83cf047a 0x1b0452b88db01c6 0x14bc2b585670ac6) (w 0x3f44678c6310fa 0xc241a0886918be 0xb9417d436d8b12 0x21a41d4847910fa)))))) (q (q (q (q (q (w 0x1d41b681150682 0xbee2c48141007e 0xdb637a884d12dd 0xbee01f833b05f5) (w 0x244c1bec3070ee1 0x25440f43c38f5a 0x16ec23c4095824a 0x158c5aa8095133a)) (q (w 0xadc4448a290ace 0xad439383cb04da 0x3f404acc6b0266 0xfc053807901d2) (w 0xf5a136c2fb0282 0x11e21e3c3a905ca 0x207c5aa899d0c9e 0x28a408485670ac6))) (q (q (w 0x1c9c1e582b71112 0x4cc6358095056a 0x23b40ff83ca812b 0x124c23142b591b2) (w 0x1b0435581ff121a 0x262231c145028e 0x1b34019864b0c9a 0x118c21285d7044e)) (q (w 0x14bc4f184df07d6 0x4fc27488cf0f8a 0x13d408a8145103e 0xce36081fd03fe) (w 0x2e544368a5b05a9 0x1b04355808318ca 0x175c2978bbc8133 0x19a45aa446389ba)))) (q (q (q (w 0x249c2f3853d0a82 0x2c6c3b8832b0d3a 0x1394203840d1226 0x122623187b71326) (w 0x11e41408099121a 0x246c35586c10066 0x1e415a84f503fe 0x2e7c26585988067)) (q (w 0x1b3204cc5111766 0x175c0ee8b3b09da 0x246c360809908c6 0x1f1429789e313e6) (w 0x1aac27a84e9119e 0x122204cc079056a 0x246c4fb86c1084a 0x45423c8281078e))) (q (q (w 0xad401986ab0132 0x1e427a809502ee 0xc24053807504da 0xce17d8141007e) (w 0x183432e82e70cfd 0x2661d5894a812b 0xce01f833b0065 0x301c01fc39f0519)) (q (w 0x50617780a787a6 0x260c136c92506f6 0x112a15ac07911de 0x99e1e8826704d2) (w 0x247401982b51739 0xad448342698066 0x2fca15ac033123a 0x9ec22486410c8a))))) (q (q (q (q (w 0x253404186250d0e 0xbbc20384a9096a 0x264c3ef84e50afa 0x14dc56787b713c6) (w 0x7d40fd889f10ba 0x24744c184f50366 0xfd217dc07911de 0x96c4c143c787f2)) (q (w 0x1d415a895b05f6 0xad61348033123a 0x23bc5078b031305 0x1f2a17dc91d00f2) (w 0xbea231ca0f0e9e 0x247413482b503fe 0x2a3c44f42698066 0x21fa15ac0e901e6))) (q (q (w 0x9a401982fb868e 0x123e17f87708913 0x9a403a81bd0881 0x2bac54a80e90266) (w 0xcc244807911de 0x264c193894c8883 0x16c44ad87eb18ca 0x168c22084d70a6e)) (q (w 0x2a54107848f12e2 0x24c575831b12ce 0x3a44c1889905fe 0x1224099807509ea) (w 0x110603c803311de 0x1034203886d1299 0x123c4c9897109ca 0x13744ad81150f6e)))) (q (q (q (w 0x1d427a81bd119e 0x23bc244813304d2 0x124e019844100f2 0x23bc255caeb1529) (w 0x1e2c4c144c780f2 0x101c43644cb8a6e 0x253427a84e789ca 0x132c4ad807911de)) (q (w 0x124c01980750912 0x278c2da84de89db 0x13d44a684ed0f8a 0x256c220807911de) (w 0xcc24484930996 0x1ac45868a908927 0xfac53b8821044a 0x103427289d11326))) (q (q (w 0x123c4b88493084a 0x1d427a8441098e 0x9a403c803311de 0x2c8417440758912) (w 0x23d2220c0a10c3e 0x122630987710d3a 0xcc13480751869 0x21a44cf887c8067)) (q (w 0x46c243845480eb 0x3d42c1854d177e 0x3d61ef8551026a 0x15445dd80e900ea) (w 0x264c55988290fc6 0xcc37c86b11042 0x2ea4269413589ea 0x2a6431983f91546))))))) (q (q (q (q (q (q (w 0x246a134c4f51742 0x46413481e783ce 0x922134c11500ea 0x249404d85a3041e) (w 0x217c43a88731762 0x2e843ab848f10fa 0x134c07689648927 0x124c08c8a2f09ea)) (q (w 0x2e8417f87570a02 0x263c5dd81150066 0x20844d189931046 0x1eb2076c4f50d62) (w 0x2b34083844b00e6 0x21a448d888908be 0x20844c9807901da 0x3b61f584f50d62))) (q (q (w 0x41c45687f70f51 0x223c4a58119159a 0x9a4076886f121a 0xf7c35785770a36) (w 0x264c5598043080e 0x11b42a88bbb1042 0x14dc298852f09be 0x208c4f1813509ba)) (q (w 0x13d401986f90d62 0x124c43440ed9792 0x3b439083f30a1a 0x263c2a88bbb022a) (w 0x20844c98ab307be 0x14c429784df08da 0x278c09a84dd0a6e 0xcc37c86b11046)))) (q (q (q (w 0x23da076cbc909ea 0xe9c0f185d904ce 0x45c1c088a5054a 0x219c48288870232) (w 0x146c5e480ed11e2 0x2eec08a86af0aee 0x2acc20383df0aa2 0x137c1f588211326)) (q (w 0x4d426e85370a62 0x1be4358882313c6 0x23d2076c4f50066 0x140a09ac7db0c26) (w 0x5a46024267848a 0x9a610e869682d3 0x25a0c6c1690319 0x6241e8848305da))) (q (q (w 0x25e0b483a1031a 0x25c4578571171d 0x1e4c44e40978a92 0xc7c10e8223012e) (w 0x1e4a04bcba117b6 0x25c079887d15ba 0x1a6c53c409781d2 0x3cc22d88890632)) (q (w 0x25c48788691236 0x2ea44d6409781d2 0x1fd409682a082d3 0x88c3c988bb05fe) (w 0x62618f8a09043a 0x16740968a7d0541 0x2e0c45d823d05fe 0x5a40c4c18906f6))))) (q (q (q (q (w 0x8f4146416980f2 0x6361d085d906ba 0xbbc31284450cb5 0x164c2c88465115a) (w 0x22c44598a2f05b6 0x123c064818d115e 0x1d5c10780db01ba 0xbfc5d8892509f2)) (q (w 0x26b41bd862909ea 0x25c0b4c16904ba 0xcc2af86af0dae 0x1eb20c6cbc901da) (w 0xcac09782ed825a 0x2dbc521823d076e 0x16c58444459516 0x46c14287130f9a))) (q (q (w 0x293c1fb83f908aa 0x36c24789130b46 0x24441078111019e 0x13d43ab8aef15fe) (w 0xbfc019855b0aae 0x2ba08dc90910d2 0xcac06d811105be 0xa16521823d076e)) (q (w 0x7940f7884b0236 0x157c45384450366 0x90c57e411b8066 0x36c06e81ac83df) (w 0x87458e81ef0f5a 0x117e17f8aef15fe 0x46c22f83870509 0x243c48d88a7088a)))) (q (q (q (w 0x1b5c3578097031a 0x157c2a480ed1792 0x1c0450740978066 0x2414452811b83e2) (w 0x2f2404b88f911e2 0x25e019855f01da 0x19440c6cba91139 0x1d448b80f31742)) (q (w 0x7c65e480ed01d2 0x7c45e480ed02d1 0xdec5da8a2e82d3 0x8f412287ec850b) (w 0x196c549847d0907 0x6cc09e447d85de 0x1bd423e825d00b2 0x137c1f58285162a))) (q (q (w 0x1f14297873f13c6 0x4642748b7f0f9a 0x1b5c27a8075122e 0x14bc31d8b268927) (w 0x21d451786cf0b46 0x36c439848f0192 0x249427c8757041e 0x21f41bd8c731762)) (q (w 0x287c23e44c790e2 0x164032894b0c4a 0x6cc100813d10b6 0x8064ac82ef04ba) (w 0x1b141468435180d 0x8041bd8925145e 0x2dfc3e6852f0e7e 0x124c263811909d2)))))) (q (q (q (q (q (w 0xcc36b84f502d2 0x25c0f880ed1792 0x7c61e3887282d3 0x80607480f303cd) (w 0x1b443d680db0191 0xbb21e3c2ff15fe 0x8f416f832b015e 0x2c740f783c71486)) (q (w 0x13d45bf852f16ee 0xd7414642ed888a 0x1eb411e80dd08fb 0x2c7406481ef0656) (w 0xbfc5778aff043a 0x2c7452c4493888a 0x132e1c284c79486 0xbb617681150926))) (q (q (w 0x4f411e82df0b0d 0x6d452186250927 0x24c0f38b6f0bae 0x2bec13c41e79236) (w 0x1b1412180730c4a 0x1d5c36883c70bae 0x16413843c796ee 0x6d411e82df027a)) (q (w 0xf1c22d8a43062a 0x14bc39f89e303ce 0x13a45bf87cd0f8a 0x246c17688a70232) (w 0x13d40b488690402 0x24120b4c0971792 0x6d6478808918e6 0x196c54984830515)))) (q (q (q (w 0x1941f588f70c4a 0xbbc09e84df00b2 0x1f343e2873f13c6 0x46c452811909d2) (w 0x31cc42488870392 0x219c0da890514a2 0x25c0b488f911e2 0x1b5c27a86af01da)) (q (w 0x105204bcbc90066 0x622076c91f0e26 0x15442af89c700f2 0x304415041698066) (w 0x271c0b48105021a 0x154403c80971792 0x54a0b4c0330abe 0x14820c4c06f024e))) (q (q (w 0x3bc07641b58246 0x111445340ed81f6 0x72648d80330abe 0x1eb422f85611461) (w 0x2c320f3c105021a 0x8061f58ad5044a 0x722145c6c50519 0x229c0f5891b03ce)) (q (w 0x25c5e48169121e 0xcc2af85510a92 0xf6417283a082d3 0x10d4034415d82ba) (w 0x1a60ae837f06de 0x297447888a5120a 0x15442af816911f2 0x5a604b8bc90066))))) (q (q (q (q (w 0x1be404f85370319 0x6360ff891703ea 0x24bc44782431525 0x280442080110fc6) (w 0x27c35885371052 0x7d40fd84f50df2 0xfe1d2803e8393 0x25640f3c9251462)) (q (w 0x4340a581c9100a 0xcc0ff818d020a 0x9740b480971792 0x1be429b809e831b) (w 0xe445f5890c8393 0x207c52c891118ca 0x802150caeb0126 0x243a100c3eb1746))) (q (q (w 0x2cdc27242a18542 0x244c107840d0b46 0x24c247831b1222 0x454632890d05fe) (w 0x7ac45382010542 0x116c52181c9121e 0x6cc01984f516de 0x103424789128543)) (q (w 0x2744203886d121a 0x22240e4890f0402 0xa84074810b027e 0x25c5e480331236) (w 0x13ea150c18d02d2 0xb96099890f0392 0x10342d1863b0b9d 0x16413789130cfe)))) (q (q (q (w 0xcac0a9848f0596 0x8f418d881f1222 0x2bec17f8aeb0126 0x2dbc1b98a430402) (w 0x13d4546890d1236 0x5a40c682e50542 0xa860198bc9012e 0x9e457d86731839)) (q (w 0x129c3068a551486 0x24342068913048e 0x8044e8840710da 0x4343d6891b00de) (w 0xb9415080e9020a 0x25c5e48033031a 0x724443418d82d2 0x7264788a5d03ea))) (q (q (w 0x9c413c86190469 0x23c412d89048403 0x25c0b4818d0392 0x1d9a04bc0331792) (w 0x4bc402416987e6 0x12b4263818d825a 0x256417f8a8b16de 0xfa409a87a88393)) (q (w 0x91e1c38bb6826b 0x7bc52c812d0fd1 0x2dbc2568a43163a 0xa8617f887d1516) (w 0xb964b78a8f1129 0x2a3c44942ed891e 0xa8443043a192ca 0x25c20ac347078f))))))))) (q (q (q (q (q (q (q (q (w 0x1116019855f1792 0x21cc43a88bf0fe1 0x21cc11282b288b7 0x21bc22a83f70567) (w 0xfac00e81690e26 0xcc41b8826888bf 0x9d2134c749163a 0x2bfc1b98a43047a)) (q (w 0x33c0888223004a 0x9643782ff0e26 0x184c06d88450221 0x1152241c489048a) (w 0x1d5a012c3dd004a 0x21cc06d84d38996 0x13b600983f90222 0x94241841310e9))) (q (q (w 0x101c2ad855710de 0x21d442688728907 0x120c3ec83f109f7 0x264c27a84eb080e) (w 0x120e2af886109da 0x138c3b884d308b5 0x21f417f8483022a 0x157c532807910c2)) (q (w 0x156c2ab87290eba 0x5dc1a383dd0066 0x11b42a88821009a 0xf742ad855714c6) (w 0x208c4f180e909be 0x13d401986fb0d62 0x11165e48097088a 0x120e1668a8d1281)))) (q (q (q (w 0x1e52269c1b50f51 0x54c27ecb2f0252 0x20a456d843100b2 0x2f0a290c4f50d62) (w 0x11ac2908b01188e 0x1b5c03c83c5009a 0x148609980230066 0x103c27580390859)) (q (w 0x20a456d88211326 0x29641db88b28a9b 0x104c09a8125091e 0x22b201ac035080e) (w 0x29641db88af18ca 0x290c01a84eb022a 0x65401aca8b16de 0x135c290891f0a9a))) (q (q (w 0x1ac441089930dae 0x154427a80970df6 0xcc2ad85570abe 0x111409980231792) (w 0xfc458a83a0826b 0x4d426c83eb1792 0x1bec358882313c6 0x155627a8033012e)) (q (w 0x13f46238c4b1535 0x1abc1e28555032a 0x154404b86fb0dae 0x111409980330abe) (w 0x1d2451244fd9792 0xb3437a88b103d6 0x13ac08a85558126 0x264c21283f1054a))))) (q (q (q (q (w 0x157c2a885491042 0x4cc0118bc90aae 0x278c09a84d9088a 0x25c37d86b11046) (w 0x13f407784f50066 0xb340f588b08ac3 0x1c4c22a83f70906 0x8c27a8093006a)) (q (w 0x3bc2b081950266 0x4d426c801d09fa 0x264c41189e30dae 0x25c37d86b11042) (w 0x155c2af855109ea 0x111409980330ab6 0x4a445840359792 0xfc421280930aaa))) (q (q (w 0x120e58e81d4826b 0x3194092812b1155 0x8f424188af115a 0x2a2c5b784ad1486) (w 0x4d40ca84fd85fe 0x278c36b803509be 0x25c37d86b11046 0x157c2a8854909ea)) (q (w 0x2f2422281330066 0x4d65218756806b 0x90c138829f1639 0x8943ab806f1462) (w 0x2c720cac9650f5e 0x290c5188aef043a 0x43408287a70aab 0x4140868195026a)))) (q (q (q (w 0x4d41db8a58826b 0xafc13841358252 0x28c412181959486 0x22ac112875700de) (w 0x41409a88bb1162 0x137c1f88135821a 0x1ac441189e301d2 0x158e27a85618df6)) (q (w 0x159e4ac81eb0131 0x20142b8c0830b19 0xedc2aa45878f52 0x4a42b385871462) (w 0x22bc5d188ac8aab 0xfac2b185558aaa 0x3a4082810d09be 0x1ac441189e3006a))) (q (q (w 0x154427a80970df6 0x11145e480330abe 0x2504632894e806b 0x223c50a8258888b) (w 0xae432c4259878a 0x1dcc22889230dca 0x1ccc39b84d90a42 0x1d0c09083f301f6)) (q (w 0x268c5e4882313c6 0x1394206804307be 0x264c3908bbb01a2 0x13d437d86b11042) (w 0x25c01a81330066 0x1d3407c89608573 0x1af40b480ed09b2 0x278c15c8b39072e)))))) (q (q (q (q (q (w 0x20a456d89a31046 0x344272804307be 0x20844c987211776 0xcc27a86fb0d62) (w 0x3e604b80350266 0x12d459c8a190b15 0x5400d87a10242 0x135c39b81590366)) (q (w 0x282c28b8a9b0e9a 0x3e42bb8a6b037a 0x208c4c786af01a2 0x45441487e31346) (w 0x2eec272804307be 0x10945e48133006a 0x1ac441089930e42 0xcc27a80970df6))) (q (q (w 0x1dc04987a6802b 0x3e60f581530312 0x33c07c80931161 0x3e609981150e86) (w 0xe5c08e810112c1 0xf7c16680f90573 0x2c44e940f98086 0xfc421380f90aee)) (q (w 0x298c26f846d07e6 0x208c4f186af002a 0x139441487e31346 0x13d435888211326) (w 0x1bec01a8bbb022a 0x565e48033012e 0xae427a85610065 0x139402183df1346)))) (q (q (q (w 0x11b45dd88211326 0x1ac441189e309be 0x1bec0748a6309ea 0xba409a40b18066) (w 0x137c1f884270162 0x208c4f1801501d2 0xd427288290fc6 0x1bec35888211326)) (q (w 0x2f2427a8033012e 0xf141238b00802b 0x1d0c00e80fb04b2 0x45441189e300f2) (w 0x264c272804307be 0x4cc27a86b11042 0xcc37d8bbb01a2 0x3e604984448163))) (q (q (w 0x1154389801d0c45 0x1b9c24880f90512 0x2ce41cb86890d7a 0x208c4c789e30162) (w 0xf7c08a8bc91346 0x20844c984e50086 0x34400a84f50d62 0x25c37d80351776)) (q (w 0x2a641d040b18066 0x2e409ac3c906be 0x12dc34481a30b62 0x1ecc59c839702ca) (w 0x282c38c81210e8a 0x274c17084870e62 0x1d3426b81b30036 0x6f429a85311536))))) (q (q (q (q (w 0x344058857714d6 0x20ac3a886dd0d5e 0x20a43f18823131e 0xf7c08a89a3178a) (w 0x20844c984e50086 0xd45dd84f50d62 0x4cc01980970df6 0x22ea058c0151792)) (q (w 0x1b920dec4fd0ace 0x6f41cb811d0e26 0x268c37d80f907f2 0x139402183df022a) (w 0x3e6236899309ea 0x28e41f782950791 0x6f62d186e70cae 0xe5436f823b05b1))) (q (q (w 0x35c2d1868f037a 0x11b44c781210142 0xfbc09a40a18a62 0xe5c37381bd0cae) (w 0x1cc43ad876f0142 0x6cc4e982e1090e 0x15dc53585311536 0x298c26f846d01f2)) (q (w 0x1b7403c86af0162 0x208c4c789e31056 0x2f1441487e314ca 0x10c1ef81151346) (w 0x1ac4410899309ca 0x1bec01a8bbb09ea 0x2f240998033012e 0x31344a040b1802a)))) (q (q (q (w 0x2f5207cc5110132 0x24fc4a788050c3e 0x3e607c815a826b 0x3e40fe886d10a1) (w 0xb5c09a858b080e 0x28e41b383c9059e 0x6e4389876f07f2 0x1b9c4b086e50922)) (q (w 0xe5c08e86bb0d7a 0x20ac36e85551672 0xf7c08a89a3178a 0x20844c984e50086) (w 0x1bec5dd84f50d62 0x11b41f5852f0066 0x1404164892681f3 0x20c17f8a31147a))) (q (q (w 0x29ac447889d0022 0x298c26f852f01f2 0x3a40858105021a 0x208c4f180150162) (w 0x2f2441487e31346 0x13942038bbb022a 0x1ac44108993006a 0x13d401980970df6)) (q (w 0x2c62478874802b 0x2eec08a840d068e 0x1ac4410899309ca 0x2f2401984f50df6) (w 0x3e600a8097006a 0x278c26f80e90829 0x1bec27a86b11046 0x278c2d18288826b))))))) (q (q (q (q (q (q (w 0x21cc4b0823b931e 0xd1c1cb817d10ea 0x1d44049848f026a 0x4544d18bc91056) (w 0x264c272804307be 0x3a426c80151042 0x208c4f184df01a2 0x1bec5dd84f50d62)) (q (w 0x4d604b80350066 0x3d442f8a8f10f9 0x137c074813514d6 0x20a43f1882313c6) (w 0x264c01a84e51776 0x25c37d86b11042 0x3d600a84f50066 0x10442d1820b01d5))) (q (q (w 0x278c04982ed0742 0x3cc41089931046 0x3a402181151592 0x1af4208845e81d7) (w 0xd1c59c887d0162 0x1bec35888211346 0x4d61ef84f50066 0x4d400e84d701d5)) (q (w 0x264c27281150086 0x1ac44108bbb01a2 0xbf401984f50df6 0x2f145e480d1003a) (w 0x139402183df1346 0x13d435888211326 0xcc04b86fb1776 0x7601a80f5002a)))) (q (q (q (w 0x25c00a84151791 0x13b41c3875681d7 0xfe443e886110e6 0xd1c3a14135868e) (w 0x13d4272804307be 0x3aa0bec8211326 0x5f400a8bc9026a 0x1bec35880351776)) (q (w 0x3d4019809709ea 0xfe4626887281d7 0x21f435d86e50e26 0x3ac1a38b39072e) (w 0x139402183df1346 0x13d435888211326 0x14bc01a80151776 0x1bec00e8a6308da))) (q (q (w 0x3ae07a8033012e 0x1a3c53c86bd0049 0xacc17f85010b46 0x2c443783c70822) (w 0x47406b887110fa 0x208c0758001022e 0x10c08a8bc91346 0x1ac4410899309ca)) (q (w 0xfac00a8bbb09ea 0x298c236803501f2 0xcc04b86fb003a 0x14043c1400181ea) (w 0x2eec08a89a305fe 0x13d437d86b11042 0x745318001068e 0x25c37d8035002a))))) (q (q (q (q (w 0x4a40c540018066 0x14742cc401591ae 0x3b444381e5002a 0x23cc35784250a9a) (w 0x156c2ab854900f2 0x157c452855111f2 0x14bc26f80e90002 0x1ac441189e309b2)) (q (w 0x13d401980970df6 0x7943f088f8802b 0x5447b8c450112 0x137c26c80e90a5e) (w 0x1ac441189e30d5e 0x235c27a80970df6 0x154447c854900f2 0x4019855f114a))) (q (q (w 0x269c2d080cc802b 0x1dc427588fd172e 0x33c1838169054a 0x54c5368077101e) (w 0x2084532899301d2 0x13d404b86fb0d62 0xfac2ad855711e6 0xeac47b83f115d2)) (q (w 0x4a42a888f903d6 0x235c019855f114a 0x7600a800100f2 0x9621784a90b35) (w 0x1dc40780cf054a 0x23cc0a98a6d00b2 0x23e40f583ab11ee 0xe401240358252)))) (q (q (q (w 0x23cc4148adb02d2 0x264c275800111f2 0x25c37d86b11042 0x2c3201cc4f50066) (w 0xe4067880f005a 0x5dc01a8b95073a 0x298c2978905009a 0x23dc57483ed003a)) (q (w 0x2b6c09481eb0756 0x25c37d86b11052 0x1e446b88f309ea 0x23e42ad85570a92) (w 0xcc2af88a50aa2 0x298400a83eb0002 0x275a00ac001012e 0xcac2d883910d12))) (q (q (w 0x1d3412288fb0036 0x10940808939073a 0x235c47989a3131e 0x139402181150002) (w 0x34426c88211326 0x1ac441189e309be 0x1bec00a8bbb09ea 0x1e40998033012e)) (q (w 0xa6c1af800a803b 0x28e405c88fb051e 0x1b9c0d181bd0c7a 0x5940908849072e) (w 0x7cc00d8019100e 0x1d3439487450e6e 0x14c450589d3110e 0x6cc2018a6b0a6a)))))) (q (q (q (q (q (w 0x31940a988fd11f2 0x7447b80830912 0x20ac3a886dd0266 0x23cc41487e3131e) (w 0x268c5e2807911ae 0x13940218407022a 0x34407488211326 0x13642978bbb09be)) (q (w 0x1bec358882313c6 0x5448284f50066 0x45308001012e 0xe74574400b812e) (w 0x319404f88f88033 0x1e446b80e909ae 0x28200dcbbb022a 0x1c4c08e862503b6))) (q (q (w 0x20ac36e882307f2 0x10c5e288290fc6 0x1cdc3af80830266 0x109443688f91416) (w 0x104453289a307d6 0x454203848911fa 0x6c53188f31776 0x20844c984e50032)) (q (w 0x1e446b84f50d62 0x1bec00080150016 0x23ea00ec033012e 0x21b447c801d0882) (w 0x23f4208801b14c6 0x1f8c09980830912 0x10c20381151052 0x6421283eb1776)))) (q (q (q (w 0x1ac4410899309ca 0x13d401980970df6 0x2c000807911ae 0x25c0008a61002a) (w 0x83c30682768003 0x91442688b11782 0x1640a981291166 0x13ac3ec8431080e)) (q (w 0x1e0423883c508d6 0x2b6c26f80e901fa 0x15344f1898f1326 0x1ac441188211052) (w 0x157c2a8800109ea 0x2e09980330aae 0x229c00ac9c704b5 0xda418940199176))) (q (q (w 0x293c2d9868d16ea 0x1ef45d587c10e36 0x17344b2401b89be 0x244c08d896e803b) (w 0x1a6c493897c806b 0x9143b885d903aa 0x1bec0f58749006a 0x544ac40398252)) (q (w 0x1042384015921e 0x299412984df0baa 0x10ac3cf879d13c6 0xe42cd840d0952) (w 0x1b6c00c801503d6 0x13d4099800b0df6 0x157c2a885490002 0x1662005c52f0066))))) (q (q (q (q (w 0x22461381a703ca 0x1ac441189e309be 0x1524000830909ea 0x14bc019855f0aa2) (w 0x10621286af0a3a 0xd044348add0f1d 0x435780410df6 0xcc2af85510a92)) (q (w 0x23d2005c00b0a5e 0x1063b8869d0c1a 0x25e203840d006a 0x2c744be860d1509) (w 0x4a412281d50bb2 0xa3430c8a848143 0x7542ec83b112fa 0x2d0c2ea801d046e))) (q (q (w 0x10ac25480a1006a 0x4a40f58749012e 0x15442a48019002a 0x21f2050c6db0abe) (w 0x21c443080b18236 0x154418480a11736 0x1edc53283410abe 0x419d87bd0f46)) (q (w 0x13644f188230d62 0x2e01984f50016 0x4a40a9807709a5 0x29b45468c4b115a) (w 0x28607480fd078a 0x7ac05cc11b13ed 0xcec00c81290ace 0x2c2af85510002)))) (q (q (q (w 0xf140a9400b8066 0x52066c0e901fa 0x400580d78676 0x2e019855f0aa2) (w 0x21a2075cb4b13ed 0x2184076c87d0236 0xcec0588b9a81eb 0x2c5ab834110c2)) (q (w 0x157c2a880010612 0x12fc2cd400b8066 0x1e4005806c8163 0x3e619d80008017) (w 0x54c5ca8b1d0159 0x12fc267842f00b2 0x1d24321859b0952 0x25c00e81eb0252))) (q (q (w 0xd2056c12903d6 0x45e203840d109a 0x4d656a811b0de9 0x7541d886430519) (w 0x1b6c01c85d5046e 0x2b6c53288290d62 0x4a43a480ad0f3a 0xe608b854903d6)) (q (w 0x1340bb80f9026a 0x418484f507e2 0x11b429783eb0aa2 0xf74019855b0aae) (w 0x7ac09483ab0016 0x159c07c80b8815b 0x15440f58129015a 0x3e400c40ad8066)))))))) (q (q (q (w 0x2b4019855f0aa2 0x2e60f5859a815b 0x190c0b38b1d0359 0x2e42a186f50f5e) (w 0x29b409483ab07d6 0x98c24140b983d6 0x22744498643161a 0x2e603b83eb0172)) (q (w 0xa9402c842f0952 0x3c407e80cd15b6 0x1ac4531882901d2 0x4a41ee800109ea) (w 0x2ae44be416587e2 0x2e42c781910072 0x3a407e80cd02ae 0x418484f50d5e))) (q (q (w 0x1bec09a813307d6 0x15242a8855f02ca 0xfc40198557015a 0x2c0f581290756) (w 0x8dc2ea80348073 0x190c58e84830b4a 0x13743db8a650252 0x1b6c09a80970072)) (w 0x152427a81650df6 0xeac1f5855f0aa2 0x2c05681eb0252 0x1ac0330aae)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527567872052),(1,631395666097268699075319676992),(4,119860593524869),(5,544993836008202308),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,1008890435613491230),(12,711652860207038494),(13,1159776239355428460266139698830715596898017300),(14,125355063803968),(15,4685909879624235917343),(16,130868728892618215167950853),(17,548888),(18,54502911919054246681115650594567667720),(19,1044931881915957381),(20,1148557009711014095),(25,69277353590888),(26,4563960632615350882282948268908617),(30,9076870068535265902742),(31,12953575596),(32,127006881947798),(34,1843241),(38,262472305979671133941301526556),(39,6235720159176139391109),(42,135253286338695),(43,188022797180950),(49,8120721461),(52,76472859994746112152166553),(54,1376296),(56,1842008535035191302),(58,684628511516164120),(60,8121024553),(61,571989053166296435671879008280),(63,1139532208941039644),(67,1148553159809417388),(68,98966516727829),(70,31435318265738591692029960),(72,1062977070912282788),(73,125906229469332),(74,1148547662855119017),(75,68008313068974613929189440),(76,76170628431751115529437256),(77,626468994619173845951755559062),(78,1026924081684324520),(79,418469979413970268087508516956),(80,37389040621127469642835800603742158869),(82,140200686010518),(83,106115489988780),(84,1013431975439237273),(86,557124100439548522178368233565),(87,792726454291046533),(88,1013431976714690720),(89,1139547607808778304),(90,614090199132145361420754821240),(94,17614299422823098871850617961630105604),(95,9298172444022790103112),(96,130857387729065),(98,136901949825159),(99,227055459966998),(100,1139548705978130582),(101,1121524411595014184),(102,46246947236024008235532309),(105,8265033150663676952672),(107,8264830462291763175454),(108,130868175467782954218061843),(113,77078245241767558181560472),(117,418472096177996866735332458560),(118,8301796028927699320856),(122,8301796025073502765080),(124,66527567872065),(128,56494644254892364997884182707214368774),(137,9335178528760983527605),(139,69219304968966442649706560),(141,1139534413736255647),(156,9335097462319832539309),(160,106115489956009),(164,6973648475517619568776),(167,16712122597),(168,1878056576125435977),(170,68009493705636830541693076),(174,7121289982101303845017),(176,614083549154545128489636921413),(180,262470492037462823644113813510),(183,972885831676248197),(184,792726452276879397),(185,1843368),(186,71637415128356456089854150),(188,12953297049),(191,9372053980518049562772),(192,58034675030094392188248128),(196,6235720160275651002503),(198,1008893737839919200),(202,626455393059973521956687609992),(205,140204713033900),(206,1148557009979408575),(212,9408965512754550874334),(213,557139212270719285252192338054),(216,139648580722783),(218,549711874266461908909560070291),(219,3166850113202627131669033295454382120826470417),(225,7221112276277194897570290918531170),(228,8264956589473837252704),(231,1860043276859023382),(238,17114325164),(243,9334921795542260588679),(247,104464947339399),(248,310362776113974062851188946068940955729926),(256,54408155911284314405404804),(259,1607840598483206217),(260,9408979023550479843517),(262,140204712976574),(264,139101979844796),(266,13134550210374361489413),(269,684616416888258584),(276,4722938493354809491476),(279,887308094182588581),(281,6973648475517619445893),(284,127006345175190),(285,15385052988466640126029),(288,1108012515215138985),(292,13135149190774271000612),(299,140199880548505),(301,16980123808),(302,12953493664),(303,9335047906772287815708),(307,127006345150633),(308,36889951271453810598159312783106351254),(309,1148557006959190185),(310,139101174407337),(314,7416428880081804624008),(319,1769972931565568044),(321,2941269),(322,1139531664957284500),(325,139105066664108),(326,12483674284),(328,3800484193328966434857),(329,33249297426095926753697845),(331,4722803382067185057812),(336,6678482550441259466776),(338,32039854962522750940889106),(340,6494015113553259978887),(342,5030592237180120600538059987746844),(344,614083547715527965501539106936),(346,9372085499664435191829),(347,9335047902374241239068),(353,1107991623152033961),(354,7969754636151019479173),(360,14905446628855839596585),(361,1108013067185963183),(362,9408965512754080833670),(364,13208364209916567396390),(365,31435871794171488485277716),(369,12953534641),(370,1035927430030475292),(378,2821381865111109449723478826477169143526391872),(380,1139541563179376841),(381,1143997876692525121),(403,1540287703718494281),(405,12752044182),(409,135252682383510),(418,11275280449),(421,77078356160942575187378334),(422,47525620721578901624694724067850338318),(425,140200686035094),(427,135255970693295),(437,1031430430090764457),(438,9298059841938081497157),(440,103915996954781),(446,127004935635091),(449,631407455448569946712972984348),(453,864795044384989340),(457,4259616578594857141790073091914923799635935276),(464,1026920230775717916),(465,140200686117036),(469,8301940149613870915734),(471,75564874335441879278198931),(474,77078245219249011094184093),(481,58034675016612734458183744),(482,725163659088871452),(483,6678482546592699367448),(485,140204712665248),(493,1031427681311695017),(496,224307217989731),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(506,262470492037476332790507159556),(509,1013431422796677148),(512,112163609419908),(514,125358017388676),(517,9335174025162966974664),(524,262471398731795987425350795270),(526,9297825615170408710168),(527,113263121064070),(528,126457260597382),(529,126457663250566),(538,106115355779241),(539,8560140525649903517832),(545,16711753881),(550,9335115477817450897565),(554,15053020595190753755202),(555,99135754568064471581401156),(557,487333203225147730779325709499572366278679),(560,120406322233476),(561,1139516819939524758),(562,125359158239381),(567,484579372508127609298420768501293839138852),(568,1955489992997716795398),(569,1139538264443191472),(572,140199276650646),(574,75564874335436931207626906),(575,140204712763580),(576,9335097462319765594288),(577,94569141362841),(578,140204712632501),(580,1040442028130115734),(581,4706086065340196616688798272528408),(583,127005741097110),(585,5679649146097436139124084848115732),(586,76472712479359561232523328),(592,16711999717),(595,127005338443912),(597,9371761233896007721086),(598,99517749108884),(599,9335115473968086614172),(600,15790989457674050715710),(605,102767107283347884472991774),(608,1035947774888738918),(611,76471531775131259407425686),(613,9334903781143751155862),(618,1139548706582134934),(621,487343506729484181095382454189089465335849),(624,463926291855605782),(627,103371459517200407838048344),(636,9334921795541388165266),(637,7305671845095737688088),(639,31435871794173687508795433),(640,115461676840445294014357598),(641,127006345150630),(642,1121531562783670424),(643,17114800359),(644,38690312137560402881421341),(645,130305551278212),(646,56826646987983072107273790602774519812),(649,140204444491929),(658,9408699764637844086932),(659,15237560095721850101786),(662,9408839375675462156318),(677,14610298741271156064322),(679,1148522370128224406),(691,76168562351375015293485128),(694,9408979019704001241245),(695,9335043403727584436360),(696,8301940149613803806870),(697,6678405983748827086872),(700,38689205319405180285083677),(704,103366241132713),(706,1148517422124417159),(714,1148553160883183793),(722,127006345101462),(724,15436906723),(730,1013420428419604549),(731,1860043277731438630),(737,66796988920401885345120297),(741,71939646596761015184359593),(742,1139536060788539456),(745,188022796787734),(747,102767107283366575902031892),(749,1148557009710751925),(754,628948499593495932835484934239),(793,1026926830060470372),(795,801732003204415590),(799,200118431744044),(801,125907236135081),(804,8781695134059420057773),(813,1071980419862626473),(822,1144045712428351662),(832,140199880654998),(839,229256362475570),(843,135802303979684),(847,140204712902849),(850,140203236540585),(863,1134991228871524484),(876,2039977),(878,3547457),(882,67798375982450341819159346552366448702),(884,945896811412457682159788343342),(885,567512383363743768),(889,115458540767839879129153630),(891,1148557008100040852),(896,9334921799940307157151),(897,6494042136800291520647),(898,138551418675230),(899,1769950938648330244),(900,9335178524913900683425),(901,1787965337157812228),(902,17114833089),(903,1823994134176776196),(905,1842008532686258180),(906,1139536613766406320),(907,194069977038868),(909,3547445),(910,187473041489942),(912,1540300899669893193),(913,1139532763663155307),(914,30226798274494133749325845),(917,711654512695975969),(918,3186967),(919,9076834016645147377832),(922,139104060145843),(926,106115557081245),(927,3547417),(928,3186971),(929,19948382936384840604368900),(931,76170886686170346486382724),(932,999895335282401430),(933,3547421),(936,3547423),(938,3350817),(939,125906699329705),(944,8302034728504513470614),(948,1783483730447679532),(950,114912388505734),(952,127005539770518),(955,58337607587426972902539412),(957,16711950489),(962,113263121064073),(963,1013420428419653785),(966,1612345298226061350),(968,247610980104290664207699984388),(969,1139516820744831124),(972,756685010740740136),(973,252563344724350999821138575364),(977,3481929),(978,9150431836805820104824),(979,1026900988382969956),(980,900800198816596040),(981,864795044452089920),(982,864771401797632064),(983,138548264091780),(984,9076834016644946051240),(989,1071984270167023791),(991,196269000294468),(993,140203236270257),(995,136351522684969),(997,139101174472878),(999,1143994578694602878),(1000,136349642825769),(1004,1540287703315718166),(1005,1035908187637710950),(1008,9150598492536651907224),(1009,3514721),(1014,1144045712428294318),(1015,136901949825174),(1017,99517748903973),(1018,1107991623152009366),(1019,106114214781063),(1021,1040442026653720711),(1022,3481959),(1026,1008886589873487968),(1029,113263121064087),(1031,810728206269186100),(1035,572010483688054813),(1036,562167573797939605874769175981462533611526),(1037,4686017983608820858902),(1038,188025011970118),(1039,864775251229179968),(1042,16712122569),(1043,1121500772766572697),(1046,107598382910851808959569961),(1047,1026930674324283433),(1048,139104060145757),(1049,3137877),(1050,1117012568181407864),(1054,1148555359906750654),(1058,8560104494653659848837),(1059,2040009),(1062,127008962560169),(1063,15385071003414905503780),(1067,9076843046387410583687),(1073,27716837426),(1077,13208413752811003355174),(1078,1013420430365892761),(1084,106114684551327),(1089,1139538264174731440),(1093,71335183677961894102401192),(1094,108312164229252),(1105,1062977070509400240),(1108,129757942775889),(1109,711649014467035166),(1115,1062977069368598727),(1120,9408969986663605567636),(1121,140204712902837),(1122,1116976830361927800),(1124,1148555360443547820),(1125,140202632167596),(1126,38386973837475527985987606),(1127,544987238132531220),(1128,70126110225834137407889544),(1129,1035953266741813289),(1130,74960817064825511073480744),(1133,981897982155882520),(1134,1044962122311188646),(1146,1044962122311188649),(1152,1130533264413204676),(1157,626466878999079603339101806748),(1168,623996135822102931948101140628),(1170,1139516820744937641),(1171,1139548159443722414),(1172,17114800360),(1173,106389936675054052161626144),(1174,140199679328406),(1176,8302007721203017785480),(1178,139100369068205),(1194,14093889002891697938463),(1205,12953551008),(1210,106115489857695),(1212,139103321989273),(1214,1135012667871715449),(1218,1540287703919870025),(1219,1540287703919820879),(1220,54407307126829604659429416),(1221,846776247090651269),(1222,1071967223843987592),(1223,3416421),(1224,8302007725051375820960),(1225,3383639),(1226,2810185),(1227,1071984270166614182),(1228,17614339972782491530958064045432913926),(1229,103668635803040358059900936),(1232,572010485164589076),(1233,3383679),(1234,1062970470419120180),(1235,130304208306228),(1236,1531279404549349396),(1237,37272551673409786611934120211424960327099275796503),(1240,13208364209916567396422),(1241,977365239832772680),(1242,977347096280104984),(1243,140204712886460),(1244,1148557009240957109),(1245,4722803376017522294813),(1246,1148557009912316094),(1247,3468402265406323589140),(1248,9150310206077084893214),(1249,1121526064084385918),(1250,32644834507279763644121108),(1252,1148557007965921461),(1253,38690312137562603112677408),(1254,38690312137562053356797984),(1255,188572150300692),(1256,544987236656513044),(1258,9150598458997050638366),(1261,2941271),(1262,1139540463332106397),(1264,140199679221910),(1265,3416405),(1266,2892117),(1267,995384038536683655),(1269,38689205319407381657468960),(1271,2793757),(1272,27807802878564067291856908),(1274,103064505213886385210654752),(1275,475420058105111980443754364992),(1277,140204713017532),(1278,1008890439305035872),(1279,8412724170455587283040),(1280,869283249036443676),(1281,1148557006153883817),(1282,3800484191129942917140),(1283,9261116804849248575636),(1284,135802303979668),(1285,15053020599040051101762),(1286,8006697660043565269044),(1287,106115489931424),(1289,1013430875927609497),(1291,106114684543133),(1293,139103590645948),(1294,8523301094991663906948),(1296,139100905914525),(1297,2040024),(1298,139100369043604),(1299,106115624304809),(1300,140204712902876),(1301,1148547662922252463),(1302,9408979015856314253487),(1303,1139548159443738805),(1304,104464947290247),(1305,106114684551325),(1306,995347200601145364),(1308,314470321470415540720478142508),(1309,105015844151461),(1311,1139548159443640477),(1312,107598235332395619655786537),(1313,139100905971886),(1314,1116972980930379896),(1315,139102986543292),(1317,2793781),(1318,2924885),(1319,31435797993684394429415444),(1320,139103321989265),(1322,1071984270166769830),(1323,1148557006153785504),(1324,104465350074518),(1325,140203236073608),(1327,725165861937872960),(1328,810731503931105332),(1329,576527279736979476),(1330,3383655),(1331,1139536614907093149),(1332,9335079428127093751968),(1333,1585336894332870685),(1334,761196308224704647),(1335,1139541563179573424),(1337,1819512527466643500),(1338,17114800344),(1339,1144039663100477509),(1340,1139548159779184797),(1341,70125667436395982534803588),(1342,815249400431542405),(1343,1044930232648499336),(1344,8560158544446727987336),(1345,106115624149152),(1346,1139538263033618601),(1347,1013431976714305681),(1348,981897982156251301),(1349,99517144924293),(1350,8301940149613870915732),(1351,139100368904340),(1353,905329639316308104),(1354,1143998428126150782),(1355,1139516820409262233),(1356,1031427680908943508),(1357,74961665718648338935627924),(1358,1139540462862344349),(1359,3449175),(1360,1148557009711120606),(1362,106115489857681),(1363,1139548157161939118),(1364,1148557008502694056),(1365,881489781753121847771413585988),(1366,188024609292310),(1367,8412616116501197168692),(1368,12148048020),(1369,1540300898059354182),(1372,12953321629),(1373,1035937876733272169),(1374,1139516819939500185),(1375,1044962118485704840),(1376,1040433780048076967),(1377,3514711),(1378,103366241001619),(1379,139100368904339),(1380,1106912743459423043588),(1382,139100368904325),(1383,1531277205525930013),(1384,107598124629397786098835497),(1385,1032544755960121347877407989797),(1386,1026930679088717888),(1387,1031423832416788613),(1388,140204578291884),(1389,3514697),(1390,869283245211238424),(1391,1531279404817907785),(1392,98966515687445),(1394,1135006622168555654),(1395,9408979012005607579801),(1396,1026930678283411508),(1397,99517144965253),(1398,810732055700734004),(1399,12617949348),(1400,9076816013242425368754),(1401,869283249036984348),(1402,981897982156111924),(1403,14610298737421724516418),(1404,140204712902815),(1405,12483698857),(1407,103366241173637),(1409,1139516821281775776),(1410,9335097462319832473764),(1413,106390195037559124553629725),(1414,1139536612960837796),(1415,896286151345405972),(1416,864774699459452952),(1420,7084364959959796064320),(1421,1040437078246555688),(1422,12819202207),(1423,1062975421308764229),(1425,7674606730971398152334),(1426,1139548160517480621),(1428,8560104494653659881605),(1429,13208364209916567371849),(1430,188029844250712),(1432,76169411045732989051043988),(1433,7121258459653295210629),(1434,98966247776308),(1436,14093889002893577035807),(1437,1148557009710989502),(1438,9335079442970970595496),(1439,103366240837765),(1440,1148557008569901229),(1441,13208364209916567396425),(1442,7748766872050519959116362566647870),(1444,9371972933313453039716),(1447,139105000005820),(1448,9335174023512826806453),(1449,38689205319407381657157652),(1450,981897982156210240),(1451,1008889887535661109),(1452,12617949317),(1453,812120101089506725772176728081),(1455,140200686010534),(1456,1040457421158686884),(1457,1026940575633997924),(1458,1148557008368713906),(1459,2040039),(1460,1144019871287582878),(1461,138550545940601),(1462,86871620378757),(1463,12617949332),(1465,1040435979675148435),(1467,139102986346669),(1470,1144050652847792159),(1471,423388948413464596),(1472,1139542110049312935),(1473,106115557138606),(1474,138550545940501),(1476,103669226351078687398985736),(1477,1044928033289609351),(1478,136905708282009),(1480,9371702663459204046949),(1481,864774699459543093),(1482,98966516703367),(1484,2040040),(1485,864790094703173696),(1487,9335065929974206242976),(1488,106115557138460),(1489,1013420430231675033),(1491,881489779466072385641662685252),(1492,139101174407316),(1493,3481957),(1494,972865490711134341),(1495,98966248038465),(1496,139101174407332),(1499,12544925484194460270660),(1501,576527279736995862),(1504,13134550210374026240036),(1507,38689205319407381657157654),(1509,1148524020469432480),(1510,68917073752776661793972374),(1511,139101174407328),(1513,124807187701924),(1514,1044931881915850887),(1515,628942455813101224312129699972),(1516,9224480046622554079378),(1517,869283245211238428),(1519,139104999932013),(1520,869298644079419559),(1521,1148524020469407904),(1522,58337312349436052207304725),(1523,9335165015761937146024),(1524,1031423832416747653),(1525,250092300385911634847986851862),(1526,136905708331209),(1527,140204712542383),(1528,135252078354582),(1530,1148512474322165913),(1531,140202632011929),(1532,574465840824801729019882274969),(1533,1135012667871666273),(1534,1603340298196131908),(1536,140204712624301),(1537,140204712566957),(1539,106115489988783),(1540,106115489988767),(1541,9408978993857222664256),(1542,16712122473),(1543,9335169515514481582200),(1544,1139516820744904864),(1545,8560081976655523029127),(1546,9335183041156771053688),(1547,106115489988671),(1548,1117012568382709880),(1549,76473708657583836319948920),(1551,139101174309024),(1552,1026924081281597608),(1553,1139534413736255641),(1556,77077212115997095665803412),(1557,13134568226422474448932),(1558,1013398437381013534),(1559,140204712566932),(1561,905316444975276168),(1563,9298172431928766177352),(1564,1107989973884592297),(1566,122608969900183),(1567,14631461015),(1568,139103590383803),(1571,139100368904345),(1572,8302007724501753921695),(1574,139105000005852),(1575,1062973220607885481),(1576,1878054376833458205),(1578,7969898762884168753285),(1579,1148515772856975495),(1580,3579091737045083799572),(1581,5571353611107091849236),(1582,129757943029936),(1584,1062977069301235887),(1586,8301940149613401129108),(1588,1148539962044973096),(1589,1013398437112578076),(1590,8449500604049652498496),(1591,1031423831812808851),(1593,1139534413736255645),(1594,8560302678878136598664),(1598,140204712960220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe607e825f0141 0xe453186fb01d5 0x4a41d580350ace 0x15442a4800103d6) (w 0xd605680330abe 0x4ac45582271619 0x1640124039824a 0x33456d82a507f6)) (q (w 0x298c41480f101fa 0xf7400084f50d62 0x28637d8018804b 0x12ec45680390049) (w 0x3f41e289e3151a 0x1ac4531882301d2 0x2b401a88bb0142 0x15442a4800109ea))) (q (q (w 0xfac01985570abe 0x35c000400b8016 0x2c01985510abe 0x961a080008017) (w 0x21c201ac0ed10e1 0x154407c802501ea 0x2e00580330abe 0x1b2012c46d0099)) (q (w 0x39a005c0790016 0x1ea4447810302d6 0xab414686950756 0x2bcc5188a59065e) (w 0x244c639896e8073 0x2432056c245112a 0xc14056840d0072 0x29643b4828f051a)))) (q (q (q (w 0x15dc1c8839b0656 0x2644bc890c8073 0x1b9423584310173 0x54c02c80770072) (w 0x1c4c4aa833b18d6 0x10c6328ac90e16 0x3a407880fd01fe 0x268c56d84df09ca)) (q (w 0x20a408a89e31326 0x1ac45dd88231042 0x401984f50d5e 0xe609980230016) (w 0x25c066cb8909c9 0x24341c0897481af 0x16406b8099111e 0x31ac546812902a6))) (q (q (w 0x2224226891281af 0xe4454186fb12fa 0x18ec31f827d0dd2 0x1af434783e10b66) (w 0x1c40268809102a 0x14bc2078409081a 0xc2c18880fd0066 0x20ec3e2898f0002)) (q (w 0x39e27a84e91586 0x148c05d80b7033d 0x1f5c38f853b00d6 0x3c401180710e0e) (w 0xd32035c0ff01fa 0x1f5c3a0875503be 0x77a05bc53b0fa6 0x12e40cf87b50eaa))))) (q (q (q (q (w 0xdc05b84530a46 0x10b4215806b00ba 0x1bec011807901ce 0x407e80f10066) (w 0x1f243d187cd0ea2 0x25ba02ec4f509d2 0x1a3c42686bb189a 0x1c9400e8407081a)) (q (w 0x1742358bc10856 0xcc37d80230a5e 0x263c000830b0622 0x13a43e487a30f8a) (w 0x252a02ec4f50016 0x174447890d18e6 0x31ac5468133022a 0x407e80d70032))) (q (q (w 0x1bec27a800b01d2 0x1762bb80330072 0x118c035cab91139 0x33205dc3c3016f) (w 0x2ec05c80cd881a 0x1740a9805900ee 0x3f46358a6d151a 0x2c00084f501d2)) (q (w 0x17601980390df6 0x3243568241124d 0x1b5c4be891316d2 0xcac05b80b98df6) (w 0x2de37d8c6b015a 0x1bec05c8a310785 0x2ee020896e8173 0x2ec06bc1ff08c5)))) (q (q (q (w 0x2bdc38580130172 0x47405b85390a66 0x25c204840d0032 0x15dc09980230a5e) (w 0x10c08a84070df6 0x26423189f68033 0x21b448640998aee 0x2e604c81ff016f)) (q (w 0x2ab400cc1150032 0x27443db84071326 0xe437d805d09be 0xe6005803309ea) (w 0x176448833b14bd 0x2a6c3a187131356 0x3c407e80ff0086 0x1f8c26f84e501d2))) (q (q (w 0x4544f189931346 0x2eec41188211052 0xcc27a86af0d62 0x4cc011800b0002) (w 0x286c5a440e78072 0x8f410787cb0036 0x20c3128a9304f6 0x25442068411127e)) (q (w 0x264c55681150082 0x14e429987b7080e 0x2f9457984df13a2 0x243c4ac825b05de) (w 0xe407386fb0df2 0xc2401986d709ea 0x8c297800b0002 0x31cc58840398266)))))) (q (q (q (q (q (w 0x137c07b808910fa 0x13d4358882313c6 0x39e01c80010612 0x22443e8c7310d1) (w 0x6a075c30901ee 0x1c2c24588730432 0x14cc4378af70c4a 0x47420684110a72)) (q (w 0xbbc430887510be 0x21a4076804118e6 0xd0408a804310fa 0xf7c2038993155a) (w 0x3ac26f89d10f6e 0xcc27a80e70df6 0x39e01c800b0002 0x10c3a187131355))) (q (q (w 0x139407b80f101fe 0x264c4d187e309be 0x208c410882913c6 0x1be435880631776) (w 0x2c000803309ea 0x18c0738b5680c7 0x1bca01cc0010072 0xf7405e80ad0d7a)) (q (w 0x45c45340638aee 0x47406b84250bae 0x10341b680630202 0x13d421283f307e2) (w 0x101c08a84d707ba 0x101c19d80b90086 0x278c4c989a309ca 0x2eec4118821022a)))) (q (q (q (w 0x401984f50d62 0x244a056c0390016 0x1734426889518e6 0x4a404b40bd98d6) (w 0x2f408080d90142 0xfc4207840d06da 0x15dc26b83dd084a 0x1aa04bc4070df6)) (q (w 0x25e461b406b84b6 0x1f144f18097016e 0x1bec27a84e90f9a 0x1bec2038019080e) (w 0x186432089008033 0x25f42eb8097989a 0xe7c1c740a18df6 0x2c0c177864307ae))) (q (q (w 0x74507806b02ee 0x10941f880a103fe 0x2432050c6fb07d6 0x307c05f40bd9746) (w 0x278c05080bd03fe 0x1bec00c84e50f8a 0xc2401984f5015a 0xfac297800b0002)) (q (w 0x175a00cc03909ae 0x47456e40a198da 0x14cc08084630a1a 0x10341b680a100c6) (w 0x10941f983f10e42 0x15dc23684d707ba 0x13940218407022a 0xb0417c406389ea))))) (q (q (q (q (w 0xbd45aa8a211106 0x229c3f085650ad2 0x243408c8c2d0c4a 0x2b648d88691112) (w 0x227408c8c2d1571 0x46442f40bf90fa 0x2fc12d8c7317b6 0x2b62bb86af015a)) (q (w 0x2b205fcb930001 0x7c2056cbbb0a5e 0x21d408e86410822 0x10431288611146) (w 0x21f4437803505de 0x101c08a857707ba 0x2e4c1a080e78086 0x2b429984f509ca))) (q (q (w 0x264c4d180f900c6 0x2eec411882113c6 0x401984f50d62 0x6401c846d0016) (w 0x21f4639885e80c7 0x21f404b8872815b 0x41f8834101db 0x21d207ac3eb0a5e)) (q (w 0x40611b824510d6 0x45e013823504e5 0x16ac54286530202 0xbbc31284c90cb6) (w 0x21bc43480ed0ffa 0x13a41a087c910fa 0x122209ac30909ea 0x116c0138157943a)))) (q (q (q (w 0x1d743e487fd0202 0x39c387865309ca 0xfe432d811d023e 0x189443085330b56) (w 0xd405680ed05de 0xf7403c84f510de 0x2fc08a857708da 0x429783eb026a)) (q (w 0xcc03186fb01ea 0xd0400580390032 0x21343ed40198002 0x2eb40ad806f0f4e) (w 0x4cc3a18a01019e 0x14dc152811d022a 0x3e405080d30a62 0xfcc1f8840d0a2e))) (q (q (w 0x135c1ee86af084a 0x208c4f180190072 0x264c2728043080e 0x2eec27a86b11042) (w 0x1044a140358016 0x2860fa825a80c7 0x244c4b780ad912a 0x223a031c0630912)) (q (w 0x2fe486894b157a 0x2e2c5ea83b11475 0x118445380cf9462 0x2d540848103038a) (w 0x12f42618a9b1096 0x160c22481b3099a 0x243c44481810c4a 0x39e041840707d6))))))) (q (q (q (q (q (q (w 0xb444e81030f5d 0x160c0d98a9b04b6 0x9ec5ea84490952 0x13404182ef0c4a) (w 0x2564579825a809b 0x2fc073804d0a62 0x13d435780630822 0x101c23683dd07d6)) (q (w 0x286c0098234809b 0x19b43e58713131a 0x104425e823d08aa 0x9ec4a8844904f2) (w 0xbbc02086250106 0x54487893f023a 0x134567853312b2 0x14bc18486d709ea))) (q (q (w 0x45423683dd07d6 0xd419d8043080e 0x278c4c987e309ca 0x2eec41188211052) (w 0x401984f50d62 0x4e00c80390016 0x1b541cf82a70519 0x9ec11e87cb07a6)) (q (w 0x24fc04186251526 0xbbc04b8b4907e2 0x1bec37c8959121e 0x14bc01986d70026) (w 0x4e00c803907d6 0x34c298850d09f5 0x13943908407081a 0x1be4438401589ea)))) (q (q (q (w 0x13635880358682 0xf741f983f10029 0x1f2c513401588da 0x46445783a714b2) (w 0x4544388959121e 0xbbc50b88ac80c7 0x21bc447890d0232 0x6cc254858281a7)) (q (w 0x189412d864102ea 0xd0443e885f153a 0x14dc0698b930a5e 0x2ab4272840700c6) (w 0x20a43f180150676 0xcc02688211326 0x64357851b09ea 0x400580390026))) (q (q (w 0xcc00c8013006a 0x10448940138002 0x6605d80d7002b 0xcec00c840d0171) (w 0x2ab42728115080e 0x427a87b71326 0x65c29340198016 0x20640b486e50d16)) (q (w 0x3c426c83ed0e42 0x139402180711346 0xd627a84dd1326 0x223c0fb833b0131) (w 0x13940218471006a 0x208408a899318ca 0x2c01986b11776 0x3f407483410046))))) (q (q (q (q (w 0x4c27a801909ba 0xadc04b40398002 0xfc400e806b12fa 0x1bec6358a8d017e) (w 0xfac07480fd0072 0x15dc00c84d909ba 0x13d400080130066 0x3f402e8a9a8033)) (q (w 0x298c04f811501d2 0x7600086af1776 0x2a144c684bd0cd9 0x1f2c1e9839f051a) (w 0x20c3128279047a 0x1044a8840d127e 0x4544c984e5080e 0x2f9426e88cf0f6e))) (q (q (w 0x243c4ac82ef04b6 0x6400e86fb0df2 0xc2401986d709ea 0x66009800b0002) (w 0x12da00ec33b01d5 0x15ec0e2848708d2 0xd400e88710afe 0x10c03884710f6a)) (q (w 0x264c3f184d909ca 0x208c410882913c6 0xcc3588bbb14c6 0x4c1a080230016) (w 0x7600c84f50002 0x18ec08085a30385 0x122c451865310e6 0x103443786250cb6)))) (q (q (q (w 0x1394203804110ea 0x4544c98a651756 0x137446787b70f7a 0x2e6c43882ef01d6) (w 0x6400e86fb0df2 0xd0400583090066 0x627a80010026 0x1b2005c1f702a9)) (q (w 0x99a000c0790002 0x2cac37189690722 0x1ac44108a651346 0x4e317862d0c62) (w 0x1bec48a826d12ed 0x13d417f80130033 0x7603c800111ce 0x25dc08d83471229))) (q (q (w 0x254c45a878710ee 0x268c37085510abe 0x18c427a86b11042 0x251403c88e70c5a) (w 0x6400088ff003a 0x447f807911ce 0x9142e889688033 0x76317862d046e)) (q (w 0x21344af83f10b59 0x18b43158b2b12d2 0x1e400088e70c5e 0x152439189768067) (w 0xd600088ff0032 0x454532801d0661 0x13d43588bbb1042 0xe603c800111ce)))))) (q (q (q (q (q (w 0x774026cc0312ed 0x17617f86ab065a 0x2ab408a804d0d01 0x17400e87ff1586) (w 0x23fc03c88e7006a 0x66000801912f6 0x2a344bd80131289 0x254c03f81f71452)) (q (w 0x30a445a4035912e 0x225c01a85e50aa6 0x3a407b80fd10ee 0x1e447389770d5e) (w 0x18bc318868f05ee 0x13d400c86b11046 0x18da01ac5490002 0x4c5958033165a))) (q (q (w 0xbdc4c9898f0c5a 0x18c4411868f003a 0x1ac44108a650c5e 0x403c88e709ea) (w 0x1aac1dd832c8027 0x15442a9897b116a 0x1361a088768067 0xfac01989531746)) (q (w 0x299400e803509be 0x1a3c17b807911ce 0x278c410862f0c62 0x13d400c86b11046) (w 0x4e0008013128a 0x1b8401c86ab12f5 0x20844d1862d0026 0x1ac4411868f05ee)))) (q (q (q (w 0x4317863109ea 0x762a18a288027 0x283c51982dd0e79 0x6201ac1f50067) (w 0x46c4bb40398676 0x15442af8953116a 0x25ec34f897680bb 0x152401c891500ba)) (q (w 0x176000807911ce 0x254c12d81ff0099 0x1baa026c6f912ee 0xe448a804d0682) (w 0x18e00080190026 0x1b0452b820901c5 0xea4031800312ee 0x2454026897b0d56))) (q (q (w 0x1e4473805d0072 0x600080190026 0x30e2001c2ff1241 0xc642568371163a) (w 0x2912009c2ff0d4e 0xcca00cc12f025a 0xc7c10e8a09163a 0x4c00c874906e2)) (q (w 0x276c3c640399516 0x143c35b404d8fb2 0x3cc43d405d8c4e 0x1b6448140639136) (w 0x40f2803900d7 0x229454788ba8073 0xe40e488f880f3 0x1d84521403980f2))))) (q (q (q (q (w 0xc644bf80630032 0x4203cc2ff01d2 0x1fbc150812d01e6 0x88c0f78079104e) (w 0xbfc256831b163a 0x1dec044401181d2 0x3cc1e340799206 0x4445c88810ef6)) (q (w 0x22ba008c0e900f2 0xe400888f90392 0x3a400085510abe 0xdc45b740118a92) (w 0x1aac292832d047a 0x260a01cc2ff1302 0xbfc54784ad1196 0x1b042a1819c80ff))) (q (q (w 0x240c4838905137a 0x256a03fc00100fe 0xcb41dc80998362 0x4c18c8371047a) (w 0x4e17f80390d4e 0x241204fc3eb0891 0x154c45283bb137a 0x4c481890711f2)) (q (w 0x4e2a4800100fe 0xcb4138829f03b9 0x29f4462407f8d56 0x1bdc4bf40b985fe) (w 0x2ee07480011302 0x24a435080e50f9d 0x91413283550b52 0xc1c687ef018a)))) (q (q (q (w 0xc6435380931662 0x2ac411182ff095a 0x1bdc15a887e8007 0x3a405d80030ef6) (w 0x154c45c4003877e 0x26044ab806304ae 0x227c079887e8177 0x34e074817f152a)) (q (w 0x2ac425682231196 0xbfc00180bb0d4e 0x15241df80e90002 0x1e600080788007) (w 0x1e447c85530a59 0x4c00189070112 0xe07485490022 0x3a4008ca8f12fd))) (q (q (w 0x2bac46240138002 0x14045ef897e80f3 0x263c41d85910b5a 0x1f14561815302b2) (w 0xfc406684e500b2 0xbfc6328949081a 0x1e4247896d0b46 0x226049800112c6)) (q (w 0x2b2438983970dc9 0x27ac021823b1346 0x14dc5e387df0fba 0x2a6c4ab81b314d6) (w 0x1e4247896d0112 0x18c07980fb01de 0x24cc4b180131136 0x3a404980030002)))))))) (q (q (q (q (q (q (q (w 0x224407988708007 0x1ac36c80028027 0xee44c140038002 0xc641b8823d065a) (w 0x454780390d4e 0x2314340408985fe 0x2a2c4c080630177 0x35e07482ff095a)) (q (w 0x16a435080e507cd 0x314196824501cf 0x34c460868103ba 0x1a9c55884ad0446) (w 0xbfc049808901ae 0x2261df80e90002 0x224069c00100d5 0x2f843d640038006))) (q (q (w 0x4bc58e812d065a 0x3cc430408985fe 0x2ea44bf40d79102 0x3b6074891901d7) (w 0xc6454783791235 0x2ea43d740f585fe 0x3e640f812b024a 0xbfc25687f502fd)) (q (w 0x2ac411180f88203 0x3cc5d0888881f3 0x3d408080f900ea 0xbfc07686a70632) (w 0x2e6203ac6d701d2 0x1d403540ed8c4e 0x231411e8b3280eb 0x2464031835316be)))) (q (q (q (w 0xbfc07489810072 0xde41c1891c8203 0x207c434412d82ee 0x2474444868101e6) (w 0x5561618b82826b 0x12b4111812d026a 0x4043538ab10632 0x1d403580e905fe)) (q (w 0x42001c0010006 0x9a40f740118002 0x157c45c81e50032 0x1ae12182ff0a92) (w 0x1b9c24b85230049 0x20ec0d281a109be 0xe5c0df875113c6 0x22e43e687c51586))) (q (q (w 0x45400c8b7f0ba6 0xdc42c040259266 0x25fa03ac3b7163a 0x94198869114f2) (w 0x417f857700d6 0x582012c24302ee 0x12a409e84df0852 0x1f14466873f13c6)) (q (w 0x11c02985d30f9a 0x1ae0ec8551022a 0x258c107898f1855 0x1d5c577863b0f8a) (w 0x4641c3809b0ba6 0x22e45b4897f0a5e 0xcac4b680750452 0x15440ec806b091e))))) (q (q (q (q (w 0x90c01289570a36 0x41c087887b148a 0xefc00180110216 0xb6a008c6d70002) (w 0xbfc63289490fe6 0x123c4b6809312c6 0x1c5a012c00100f2 0x131a035ca6b0a6e)) (q (w 0x644bf8319095a 0x11ba080ca8b05fe 0x255437384970d12 0x20ec1e481a51672) (w 0xabc36e8751131e 0x1f14561835f041e 0xc6c52185330f9a 0x25fc5bf85d30632))) (q (q (w 0x22e42af83970232 0x9443d81cb0202 0x24cc17f809312c6 0x444d806b12ae) (w 0x8740a48696804b 0x4b618a81948203 0xb6c52785b51291 0x2bbc4b1820f0b46)) (q (w 0x90c4bf812d0eae 0x29144b6806f1462 0x1e40868105091e 0x4d6000806b12ae) (w 0x14e41fb808f13e1 0x8f457d80ae8293 0x6457f8a4306e6 0x2be000897f05fe)))) (q (q (q (w 0x2c7426a8a5908f9 0x2bbc088821d01ba 0xbfc05784cb15fe 0x444d897f026a) (w 0x125c01b83f4815f 0x137c373801702be 0x20ec09e81a1034a 0x2b0c39f875113c6)) (q (w 0x14e429987cd0f8a 0xe5c08c8b7f0ba6 0x72c05788b90abe 0x226c012813510f6) (w 0x449980030022 0xdc410e83168023 0x90c19683b903ba 0xe4083810f148a))) (q (q (w 0x444c086ab05fe 0x403c40178002 0xde2568478804b 0x2912012c2ff004a) (w 0x43408288c518ae 0xbfc00080250073 0x1bdc2958c3e804b 0xbfc2d4897f0d42)) (q (w 0x1e600080930d56 0xee4057ca4312fd 0xbfc03c82450a06 0x2dbc17f80370002) (w 0x2ba01bc3bf1182 0x8f457f80798002 0x4445b683bb065a 0x2be35582ff01b6)))))) (q (q (q (q (q (w 0x2fc410e8079062d 0x9401b80af08f2 0x444c086ab002e 0x4c2008c2ff0002) (w 0xcb403a82bf0552 0x1a9c17f8371047a 0xa2a00bc107062a 0xf9c19686a1047a)) (q (w 0x4bc58e83e90f5e 0x4636c8010804b 0xcb4350823d15b1 0x2c743e783e907ce) (w 0x3b44a64037825e 0x18445cc407585b6 0x7744b3807512e2 0xdc09880c500eb))) (q (q (w 0x2bbc3ab820f043a 0x41c35382ff002e 0x281c0734037821e 0x1ad203cc23d048a) (w 0x8cc58e40af8286 0x1d419640e7864a 0x83c17f84ad0126 0x1a9c03c86a71562)) (q (w 0x88c17f83190126 0xb6c4a640759562 0x9e4308862712e2 0xd3c0ee8a3b12ce) (w 0x1d40628243008e 0x2ac418c84ad041e 0x44203ac2ff0126 0x1e606d80050256)))) (q (q (q (w 0x4d618c8a431661 0x137c1f88a931291 0x157c2e987c513c6 0x90c0238b5f1302) (w 0x22e40758107148a 0x454462801910f6 0x1d5c4b1898b05fe 0x1dda0afc00106f2)) (q (w 0x87401f416185fe 0xcc4195869702cb 0x5840838a450486 0x24641bc898b02be) (w 0x175a0afc2ff0002 0x174c3e289e301da 0x1eb409788a70abe 0x4c2076c11510d2))) (q (q (w 0x3b401f80c5004a 0xdc10e86a705fe 0x42c00b8aef0eae 0x1eb200bc10f020e) (w 0xdc41218aef02ca 0x5c3f78bf10662 0x1a9c07a8107021e 0x4417f800302be)) (q (w 0x43427c897e802f 0x3ac06d8079148a 0x2962012c0011232 0xde1bb8b83007e) (w 0x90c1ae80dd1489 0x1a4452c832b051a 0x2bbc10e87f5007e 0x3ac012803715fe))))) (q (q (q (q (w 0x9617f80011232 0x243c4f1805d0bad 0x2dfc2e985370f8a 0x22443488a70abe) (w 0xc64256822301f2 0xbfc0498ab100ea 0xde44481150d4e 0x39c196823d0f55)) (q (w 0x1e4098811116b2 0xbfc01b8b1901b6 0x30e201bc0250d4e 0xc642568b83007e) (w 0x55202ec6a705fe 0x2bc088407585fe 0x17406d807516b2 0xde01286a7006e))) (q (q (w 0x16a40708af10519 0x2bbc3ab87ad043a 0x123c09a87ab16b2 0xcc41218bf10fde) (w 0x17617f80250d4e 0x17403a85810fe9 0x5c01286a7006e 0x34c00182ff0022)) (q (w 0x463c282788007 0x13543ab87091799 0x28c41218b69025a 0xeac6328105148a) (w 0x1b5c4bf8aeb118a 0xefc00087870106 0x9605c8c64802f 0x9401bc2ff0071)))) (q (q (q (w 0x5e00080171302 0x7fc0ad8c551189 0x252404180171232 0x5e000887b12ae) (w 0x189c49f877b10dd 0x13bc00b86a70d6e 0x5e27b84f309e2 0x13cc00b89891669)) (q (w 0x944000800309e2 0x235406d832a8007 0x21141398277057e 0x89404982510c3e) (w 0x25243ab8a43047a 0x2c1200bc97f12c6 0x20461940258442 0x48c0938a448073))) (q (q (w 0x20633085e080bb 0xed2044c0590859 0x9ea057c28d15b2 0x2f1a062c62505be) (w 0x9e2073c553038e 0x172075c2df047e 0x21ec4da81eb18aa 0x306a076c9490aee)) (q (w 0x291a07ac6c30ad2 0x159405588351486 0x2a1c2678b230ad2 0x252407685708157) (w 0x3e62b4883481db 0xe1c53c80f50fc1 0x13207ac1e512fe 0x129c4b684e102e2))))))) (q (q (q (q (q (q (w 0x1db4342404d85be 0x13844b686610b96 0x41418d820f04de 0x1dc0378a450606) (w 0x290c1b982df009a 0x15a405841079292 0x1b0c32288350163 0x2ddc08386d10daa)) (q (w 0x2912087c1eb1426 0x41408683150e06 0x5b40d5412382a6 0x20d41378882824f) (w 0xc0c08281270636 0x48c03b806f148a 0x25fc0f58a4305be 0x1b0c32288348247))) (q (q (w 0x2c409186d10daa 0xc5a091c1eb12fe 0x2954083830104c2 0x197c54285cb0d0a) (w 0x1f64203896d0c1a 0x2b7c3db899309d6 0x15a425f80a91292 0x43c29e8541106a)) (q (w 0x4cc07640a983d6 0x25fc055812281db 0x199c34140ab83d6 0x48e52186cb05be) (w 0x226a093c06f1489 0x4be2978537147e 0x189432d8b8104f1 0x290c08382df0106)))) (q (q (q (w 0x54c03b8a44820f 0x18642df41318312 0x193414641358c82 0x57e582828c82ab) (w 0x30420b0c47b0801 0x11642ba416583fe 0x13242cb8405093a 0x10120b3cba310da)) (q (w 0x59e5d181670a82 0x290c1ed8bd302bd 0x57e13b827b057a 0x5ae11280830c3e) (w 0x5b603b806f0f5d 0x5c62e0850b0b7d 0x5f65d38a4d176d 0x2b7a0c0c7bf0b61))) (q (q (w 0x62629b8a6b13ca 0x142a0afc22502bd 0x62e2e085bf005e 0x646253843d0481) (w 0xc7c180821d0519 0x65e1b881958632 0x196a0cecaab09b1 0x2bec14688350cce)) (q (w 0x1b5436286c30c8a 0x18942648a850da2 0x3d62a180f48343 0x2b0c3fe883b1689) (w 0x156c32a84e50f92 0xdc61741a38822 0x10640b489c4806f 0x2e8c08e811f1292))))) (q (q (q (q (w 0x258c20285a3020e 0x1b34626863b0c8a 0x2ddc45c84d50da2 0xdc4c081a30156) (w 0x2314299848f12da 0x25fc6238aeb1136 0x602055c0010a5e 0x258c10785a307e2)) (q (w 0x5a617f80930636 0x157c4b183f1137d 0x120c09688b90eae 0x90c03783310202) (w 0x3a40828a451462 0x25b417f840d02d2 0x457588c5091e 0x26d42d581668203))) (q (q (w 0x40400b894901da 0x25fc57580371302 0x443d89570156 0x41451240ab8046) (w 0x2bac4628a4514b2 0x2ac1c88a3112fe 0x2ae00086d910f6 0x132019c1f90065)) (q (w 0x25241468115008e 0x68436284d512c6 0xe1c53c8a67148a 0x4065bb8acd158e) (w 0x4f44b681cf0e71 0x9c413980590c1a 0x16843568080825b 0xb6c527826f12da)))) (q (q (q (w 0x8944b183f1009a 0x2bec11e812d041e 0x13600083731486 0x1b4408880db09a9) (w 0x20617f8b6f15fe 0x45408c84cb1171 0x136000804d025b 0x4f42d1884f0e75)) (q (w 0x83c02c863b12da 0x9cc13c88a30cc2 0x5c4a486250cb6 0x2bec11e812d009a) (w 0x72c04083731486 0x2ddc080889b00c6 0x5e000897f0266 0xdec4928c730101))) (q (q (w 0x13400b8918809b 0x5e000897f0266 0x1b3c5d585a30491 0x123c26a87bd12da) (w 0x87408880db09ba 0x2bbc57f8963041e 0x18c17f875716de 0x20625f8122809b)) (q (w 0x14f42a08835009a 0x25fc00b852f0a86 0x1b64099800112ae 0x5ac0b340178156) (w 0x3b44bf8aeb006e 0x288c43d89571292 0x5c27784f709e6 0x41452240178002)))))) (q (q (q (q (q (w 0x1bf448c8ba903ce 0x25fc57580371302 0x774057834a806f 0x4bc368804d0a52) (w 0x1b0424288c31806 0x1bf44c086ab17de 0xdc17f84f10aee 0x50201bc00112fe)) (q (w 0x9b448c404d924a 0x1b64000897f006e 0x264200bc003002e 0x2e8c43681ff0992) (w 0x43c29780a8806f 0x2edc1c281068153 0x157c27487c513c6 0xfa2054c0a91172))) (q (q (w 0x57c09a807700de 0x2ae1128c6f0c32 0x25fc1c385430341 0x169c303818a815f) (w 0x4064a4840d12da 0x62a083c3f1176d 0x1864087ca9917a6 0x25240838963044a)) (q (w 0x189c28c412386f6 0x5e00b80d2825f 0x34e29e854115e9 0x13843e289e315a5) (w 0x168c1f884f30fb2 0x137c18685b08283 0x57e4f1898f0d1e 0xc1c5ea80271489)))) (q (q (q (w 0x4a4241877105ce 0x2bec0084169848a 0x1041828997093e 0x25fa008c2450ee2) (w 0x3a44e241818002 0x113c24c84228347 0x6d409841a78896 0x89c1ff85c48263)) (q (w 0x2afc0d341ab8c3e 0x2314095822707fe 0x226a0d6c0830c3e 0x2e07480fd0016) (w 0x8dc122878d12d9 0x6f602a83e4836b 0x23420e1c0fd00d5 0x265427441c9961e))) (q (q (w 0x1c2c505854b08ae 0x14d407880ff00e2 0xfc44e7898480e3 0x7560f0804e839f) (w 0x29120edc22704e1 0x15ac5fb41df860e 0x21b44c88ba283cb 0x12d44fa41e78992)) (q (w 0x7ec44d8859159e 0xda0f8c1b303ea 0x252443d8957136a 0x7e60f48878806f) (w 0x82e092812b0f51 0x1aca119c3b31475 0x1b640c0423f8c3a 0x7d439e8be28303))))) (q (q (q (q (w 0xeb416e83d68487 0xfd2121c1f50486 0x1dc2123c4130822 0x25b20efc04f03be) (w 0x314444d424982d2 0x17402b82c50f8a 0x33c5224057822a 0x78454d804f0206)) (q (w 0xaec1c9405d8252 0x20ec0d286e7091a 0x11ac3e68ac30ea2 0x154446680e709d2) (w 0x33e1cb81c7139a 0x29145188bd71715 0x17454d804f0206 0x136460c809e84a7))) (q (q (w 0x9204fc52f0a7e 0x26e369809b0d32 0x1f64203884d12d9 0x4a445c425789d6) (w 0x25b44c081df0abe 0xc442708a2914da 0x7dc2a180e90a92 0x4c212cc0fd1136)) (q (w 0x26042af88b90252 0x7dc2a185491452 0x166412c89b48263 0x3f444d854303ee) (w 0x152443d8181002e 0x260212cc00112ae 0x23142af807714b6 0x18340b480111172)))) (q (q (q (w 0x1edc4c987d912da 0x5a64a483f109be 0x26041948325010d 0x2a14018855f04ee) (w 0x13245d188c51172 0x20c3128bcd0f0e 0x21e2a485ab02d2 0x5a6527868d0625)) (q (w 0x255c43d80870301 0x226a043c2590002 0x4c607480fd0262 0x255c43d8181002e) (w 0x150441a42598002 0x2df445c425f8a7a 0x24640ff806914ae 0x4098406990f6))) (q (q (w 0x137c525816884c3 0x1c4c1fc821904cb 0x157408f811d08aa 0x22e41b281490ab2) (w 0x7f40f5889b10b2 0x449981b303ee 0x3241a786ce823f 0x9dc1738afb0cf2)) (q (w 0xd940b4820f04e2 0x1642cd85431136 0x10ac216832b0952 0x1c6c53287a3036a) (w 0x137c3e087b70f7a 0x15241d5894907e2 0x1a413084e3022a 0x526000887b12ae))))))))) (q (q (q (q (q (q (q (q (w 0x1664624853d1069 0x6d64a489b5173e 0x21c130811f0291 0x60400b895700d2) (w 0x2602034c00110f6 0x604043c55115f2 0x42a485531172 0x25b2034c069023f)) (q (w 0x52602c81df019a 0x16cc4b6863b0899 0x3f444d831109c2 0x13a43e2898f0002) (w 0x19cc52a421987e2 0x11344628c3d004e 0x25220efc1df0c1a 0x150c0748a8d0432))) (q (q (w 0x3f444d81f70302 0x21ec0008957002e 0x252210cc00100d2 0x137c1f583f11746) (w 0x427487c513c6 0x21ec03489570432 0x26d45cf42198002 0x137a130c9571292)) (q (w 0x2afa133c3f10e3a 0x2af444d42698c26 0x29b40a4815284db 0x7dc07480690293) (w 0x25241f880fd1136 0x255c10c81150016 0x9be000801710f6 0x101c206804112d9)))) (q (q (q (w 0x137c3db899309ca 0x264c273404187e2 0x9f62da84df0f6e 0x45402082899292) (w 0x159441a428b8002 0xa2c43d428f9892 0x864000895700d2 0xa441a421984de)) (q (w 0x33a137c53d0a82 0x22e4067c01f06c6 0x24cc54d81290517 0x400b86fd0aee) (w 0x24cc0f0828a852b 0x26040e1889b0dfa 0x94e31282528517 0x42415888c50a2e))) (q (q (w 0x226c14582950206 0xc2400089810386 0xefc2bb85ab002e 0x194c12389b08213) (w 0x15bc52d819b12da 0x147c1a542959266 0x27c2b7829503ba 0x1f244f187fd0476)) (q (w 0x1aac0c084e90f8a 0x3f444d80ff01e2 0x296c4b68625002e 0x296c16a809f8002) (w 0xac403b851701e3 0x29b40928129118a 0x60436085771536 0x226c07481090d56))))) (q (q (q (q (w 0x3fe000801701fa 0x1c4218803b0855 0xee1f88adf096a 0x1e8c01d80f11291) (w 0x13a43e287c913c6 0x60436085771266 0x21640f081090d56 0x5c07e889b03e6)) (q (w 0x4ac07f81450002 0x27c21c8a8480e3 0x20c0ac81810c4a 0x278c3d1803b1292) (w 0x24cc27487c50f92 0x7cc42c80e90aee 0x3f444d80ff03c2 0x4240388479002e))) (q (q (w 0x15b4224403b8002 0x296c2b782d50336 0x1aac360812b0c4a 0x1dc52d40718106) (w 0x15bc23c409f918a 0x25241f5808300e2 0x14bc4f1826709be 0x42748b7f0f8a)) (q (w 0x1c601d81810212 0x1c4078cc591135 0x9b201dc0010076 0x13a43e289e3159e) (w 0x60400b803b1232 0x864034800110f6 0x22e4187801e8077 0x26040e1889b03c2)))) (q (q (q (w 0x15dc038c0e91536 0x3fe0008017022a 0xefc2d5830904a5 0x2914037815b0a2e) (w 0x226c0278a9b0206 0x400b89810386 0xa041de404f8aee 0x1a6c36280c9065e)) (q (w 0x2d4c29786d10d22 0x78445c801f06be 0x226c07f804f0366 0x5c4c081c30dfa) (w 0xefc08a80010302 0x11e41c48c00809f 0x60400b80fd1136 0x1be02781150002))) (q (q (w 0x8dc26e828305b1 0x263413c852f0ca6 0x252404186250ade 0xb9c04a896d039e) (w 0x60400084790c8e 0x13e037804f022a 0x91432982d912d9 0x2a4c3128685046e)) (q (w 0x15f404184a905de 0x7c453287df1292 0x2b3c29b87b713c6 0xd4231889b0366) (w 0x1c040ae406f8002 0x1bc48c40ff83d2 0x86401d8115009e 0x21ec0c0801700d2)))))) (q (q (q (q (q (w 0x1fc4fd403b8002 0x77419083250c9a 0x157c4c086ab1676 0x231445c8077044e) (w 0x13e4b185490252 0x1a61f5852f012d 0x1f144f184df09ba 0x2524000825700df)) (q (w 0x91a03fc0010756 0x614275808b011e 0x1d2c06c899312da 0x20d43e087b70cd2) (w 0x14bc29e854109ba 0x2a8459d8281124e 0x260436086ab08f2 0x22e41b2855f0ab2))) (q (q (w 0x7f40f5889b10b2 0x5c03f81b303ee 0xec4b1887b1266 0x13c2a481810002) (w 0x60401d887b04b2 0x3052027c00112ae 0x166c0588c4d098a 0x6ba03fc00112c6)) (q (w 0x2a1433e8b1d094a 0x20d430c8641097e 0x1fc29e85410163 0x258c4c0855f1172) (w 0x137203fc0010a92 0x664297818313de 0x22e449383650372 0x79459d82811136)))) (q (q (q (w 0x1b043558479003a 0x275200ec1150a92 0x744c0807f0abe 0x7608a80010262) (w 0x255c43d81eb0369 0x5c00e804e80ff 0x255c0c0803b10f6 0x1a6409a401d8002)) (q (w 0x226c2a1804f989a 0x426000895701fa 0x4245bf852f009d 0x443d88c5044e) (w 0x4c61f580968213 0x1a65bf806909bd 0x150c0fb81310291 0x3f4005889b1292))) (q (q (w 0x278c034800101d2 0x255c08484e90f8a 0x322005c00110f6 0x1904366804f0442) (w 0x1394206894880d3 0x197c4c9886d12da 0x137433e87b7093e 0x226c41a80fd097e)) (q (w 0x14bc2a1853d0a82 0x430c864100d2 0x255c43d800b022a 0x984147400b8002) (w 0x7ac4a489b500fe 0x2a03fc95710f6 0xec4b18017003a 0x2462005c0010302))))) (q (q (q (q (w 0x6044ab800b1846 0x47c005c00110f6 0x42630c805c803b 0x8a4038c11500e1) (w 0xd7c50d852f178e 0x42445c81c7003e 0x1b5c0e186fd1136 0xec4b18181002e)) (q (w 0x21ec00e800b0aee 0x1a7409a41098002 0x4a45fa89e10442 0xb0403b81da823f) (w 0x11e40cd823d118a 0xd2a098c3891442 0x1b44326853f03ba 0x1aac360813113f6))) (q (q (w 0x45423c4131823e 0x18642548a8509d2 0x278c4c987df0afa 0x226c56785370f6e) (w 0x47c45c81c70262 0x60400b81091302 0x401d896310f6 0x7600e800b0aee)) (q (w 0xdd45108afb18c1 0x310457d8c5c8213 0x42630c86410212 0x12a430c82ef08e5) (w 0x278c2a987df0afa 0x7a456785371172 0xd460f889b0366 0x2c00e8919023f)))) (q (q (q (w 0x5c43d803b12c6 0x2a22005c0010302 0x25c36184bf098a 0x76626804f1216) (w 0x2a01dc549010d 0x2602043c0170672 0x4c62a4855f0d3e 0x18ec36a83cf189d)) (q (w 0x85c189868d0b5e 0xe641cd817b14e6 0x115405181a5033e 0x194389870f1292) (w 0x263c09e805b00be 0x1cfc3a8871b01b2 0x14e429987cd0f8a 0x3dc4998b7f0ba6))) (q (q (w 0x2164639889b002e 0x46460f81b314a2 0x46c45c81310016 0x40c080871232) (w 0x252403982708147 0xc1c1498a45046a 0x8f45f7896d16da 0xf3c329866b0a9e)) (q (w 0x38c377837f0f96 0x260436083a90d56 0x5c18485ab0146 0x307c08d800b0266) (w 0x60400080871232 0x17c032879080e7 0x278c09e84df00b6 0x1f343e2873f01b2))))))) (q (q (q (q (q (q (w 0x3dc5bf85d30a72 0x5c039805b8232 0x31cc44d800b1266 0x307c0d98a5110b2) (w 0x246408d88b90262 0x28d40008181010e 0x46c45c81190262 0x5c00580f70302)) (q (w 0x255c00080871232 0xec45c405f8002 0x1984211403b8aa6 0x19043e581750cce) (w 0x189434383d30d0a 0x12a425a894905de 0x14dc4f187df0afa 0x78c42c889b159e))) (q (q (w 0x6cc3fb83a703da 0x29a032c03b183e 0x38a039c2ef0c8e 0x1b52051cc1f0d82) (w 0x2dfc053c52f00e6 0x3c401d838101b3 0xec03288b90232 0x4cc2bb851b01ee)) (q (w 0x21c48c805f00cb 0x60400b80010016 0x17e3bd89508017 0x672071c9b51445) (w 0x1f1435d89e3131e 0x168c1f887d90282 0x57c35d819c81e3 0x2a8208dc9e3131e)))) (q (q (q (w 0x13945a185490ca6 0xfc408d87c50ff2 0x4f620686a30b46 0x4543cf808902a5) (w 0x168c1f880f10236 0xfc408d4089881a 0x151424a40f18b46 0x1a1416587ca8237)) (q (w 0x6cc25483d907ae 0x288a0a0cb530af6 0x4cc2bb8b99025e 0x52631d882c825f) (w 0x14620a9c0450a31 0x1acc35a85770c42 0xb6a0adc6a702b3 0x114438415d8426))) (q (q (w 0x2b20adc86502b6 0x3f4056cb990c12 0x250a0afc6d902b6 0x1a9c35a85150c12) (w 0x12d45ad41759732 0x58c396812082f7 0x18fc293880301aa 0x5dc25784670036)) (q (w 0xd7c36a852f015a 0x5a431d82990d12 0x8c109882d15a2 0x1edc3e0871b0aee) (w 0xfc426f87bd1756 0x13a422b840f0196 0x1ef44c987a31566 0x2e641f884df0f6e))))) (q (q (q (q (w 0x257200dc1750aa2 0x6c056c6090c2a 0x182402f401b9732 0x56c5cc815f0036) (w 0x284447401b8db2 0x17e35386b50a2a 0x17c4c280f10f89 0x7d42e640cb81fa)) (q (w 0x1a9c35986151126 0x56c2a880cb01ab 0x32e07e801b0db2 0x157c4ee8b1f0199) (w 0x28ec457864d00ce 0xe7c1d3803f10a6 0x2a5c4a783d5154a 0x238444880890702))) (q (q (w 0x1a9c35a8b8d1366 0x3a407e80cb17ca 0x1b640ad83090d5e 0x58c29340678036) (w 0x32e08e82470d7a 0x96c1fb81e9115a 0x145446f8a41042a 0x1ef45d586a70d6a)) (q (w 0x2b3c40b8b7f0f6e 0x1b642d1805f0a6e 0x18544a0405f8aa2 0x17c35386b50a2a) (w 0x205c06a405f9732 0x154402f840d039e 0x6c36c815b0046 0x1abc071405f80ce)))) (q (q (q (w 0x57430a894e819b 0x1dec35388e10d66 0x6c033805f019a 0x244200dc6d902b6) (w 0x26143e280f10c2a 0x1824489405f8aa2 0x1ad428a890d00be 0x1dec353890f0d66)) (q (w 0x24a200dc01b10d2 0xe8a02fc86f0c42 0x54c53a40679682 0x219443f805f084a) (w 0x165202fc01b0db2 0x25344478a970cea 0x33635a86b30a2a 0x1ae206ac1f51795))) (q (q (w 0xe0454b89c30cf2 0x1a8c4a6889f0a2a 0x53c4b340cd819a 0x18244b8808901e3) (w 0x334074889f03ea 0x20b2044c6b301fa 0x18ec2978121840e 0x54e1f889fb136e)) (q (w 0x1f2c1d1866b0ddd 0x1b041bf8381112a 0x57e28388e482b7 0x56c0af81530159) (w 0x19e454b415b8d66 0x2cea0b1c89302bf 0x3542a383a30a52 0x11fc4db81631682)))))) (q (q (q (q (q (w 0x3565c686b313f6 0x3541c0814f1125 0x334044815b027a 0x22635386d901fa) (w 0x26dc2a385290351 0x35636089fb08fe 0xb041eb81470655 0x1f2c1d186ef058e)) (q (w 0x1b0406a837f027b 0x1acc5c68515129a 0x1a9c06681770d6a 0x25c40ae80f0819b) (w 0x1acc06688ef0c12 0xfc41098264819b 0x27ec0af80d481e3 0x4f206acb8d0d66))) (q (q (w 0x35435a837f0d82 0x1b6404480cd01ab 0x17e00d805f0d4e 0x482044c51514e9) (w 0x336486891115aa 0x1b0437784a31675 0x46c066864d03ba 0x27ec368863b0a5e)) (q (w 0x222404486a30d82 0x33636c88d901fa 0x77436086650ddd 0x334090c3891442) (w 0x33635180fd1112 0xd7c5d5814913f5 0x2b542eb80f10f7a 0x24a2078c90d1222)))) (q (q (q (w 0x1524464413d8c06 0x13743db899309ca 0x27ec368864d0a5e 0x302c27241478d82) (w 0x222456787b71326 0x51c289890f0242 0x3c409e8913081a 0x1a8c0668089121a)) (q (w 0x17c43488d9123a 0x283200dc6d90036 0x17e35786b51752 0x226353882510dd) (w 0x17c506814d179d 0x22435386af0d6a 0x164428c405f8036 0x1e4c1428a090d6a))) (q (q (w 0x5f2066c86706f6 0x2b447e80f187e2 0x1ff426d40ad8c12 0x1f143e4898f0f46) (w 0x23ec5748ab30b46 0x103421288d711f2 0x48407886328243 0x2b65c686b3015a)) (q (w 0xc7c18c85b90e69 0x2b60a780ac827b 0x241c078813d12cd 0x23f2056c6b3015a) (w 0x53c0a3c1210c12 0x2e34056837b120e 0x2ba427f40ad8d66 0x2b20a4c42511f6))))) (q (q (q (q (w 0x2b621280cd0d4e 0xdec53485911679 0x109435a8519029e 0x241a066c8670d4e) (w 0x1acc0a78a69028e 0x1a9c35a8b8d029a 0x1b6402f80ad019a 0x35410d405f8036)) (q (w 0x6c02f86d70d46 0x2b605988f080bf 0x1b200dc01b00be 0x6c36c805f867a) (w 0x33628286b28167 0x93c06ac0db0661 0x61c4f382810222 0x29a46108b59167a))) (q (q (w 0x51e1bd82ff1752 0x56600d813302b1 0x14645f6861b028d 0x5cc35986b511f2) (w 0x4cc36c815900be 0x146200dc6a70036 0x5663598b510c36 0x6e00d80b30159)) (q (w 0x68a056c3f11389 0x53c4af80f107e2 0x17a059c62f0c56 0x218c3f5405f825e) (w 0xfc40568bfd0616 0x14544a2814f12be 0x18bc315805f10ee 0x251202fc01b0d6a)))) (q (q (q (w 0xdec35a85150166 0x6c48a805f11fe 0x189c30781468167 0xdec059851902b2) (w 0x1ad42bb805f11fe 0x17e00d89150d66 0x225c4af80f30159 0x31cc11f8877128a)) (q (w 0x254c0b98b8d0a1e 0x18bc31586b500be 0x6e353801b122a 0xe8a02fc65f14a9) (w 0x303400d40ad8c8e 0x2d5436186d08037 0x20cc37340b38236 0x6e353801a81e3))) (q (q (w 0xb8c097c65f0d09 0x1b0c36288351832 0x16fc1fe822f164a 0x18142d386410b7a) (w 0x5662948834828f 0x8bc200837f0421 0x18042de85bf0062 0x25d20adc5a70c82)) (q (w 0x184010415d83d2 0x21643cd83f90116 0x96c2be81fb090e 0x2dfc02187df023a) (w 0x14dc40b87c113c6 0x226c0dd80fd159e 0x84c0ae80a11172 0x3f462d40218076)))))))) (q (q (q (q (w 0xe0401f889b0b4a 0xec4b6802106fe 0x26041d4820c8043 0x25b443d80230042) (w 0x6c000800b11d6 0xcc41268a4480c3 0xbfc0868105027e 0xdec5348be71752)) (q (w 0x21ec00580611206 0x16ac00d800112da 0x22e29b889a80c3 0x96c082c1f103ea) (w 0x5ea01dc0010076 0x7ec3de88590f46 0x240c1bd8a69020e 0x21ec03083f10076))) (q (q (w 0x6c000800b11d6 0x1144ab403b8b56 0x2c475803b00c3 0x51a01dc01b0002) (w 0x258c4a4800b0612 0x6c000896d0076 0x7d40858792820f 0x16f41fe84ae821b)) (q (w 0x57e46287f4827f 0x193417f86ad15ae 0x240c1bd810d027e 0x21ec4a48605020e) (w 0x25b401d89630b4e 0x41e2bb80010036 0x58e212830902b5 0x1ab456b822b02bd)))) (q (q (w 0x58c48182ff1762 0x258c43d800b020e 0x6c000896d0076 0x400588eb00c2) (w 0xaf452a403b8036 0x20c122827880c3 0x8c01088eb05de 0x25b443d803b0bd2)) (q (w 0x51a010c01b1292 0x21ec0108963023e 0x6c4a4830912da 0x255c01b81728043) (w 0x20f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,761178712884183092),(4,119860593524869),(5,1116985623434821720),(6,119860593524871),(7,119860593524883),(8,1044962120566120598),(9,1008892088639291413),(10,7305775437236237287488),(11,92915846938676),(12,1116980128896811128),(13,139104931741760),(14,626466879183601087271725768860),(15,4685909879624235917343),(16,2821306986705315376610159285451263783815520280),(17,548888),(18,9335097462319832473769),(19,1044931881915957381),(20,1148557009711014095),(25,123708011520157),(26,106114214764697),(27,74960522020493774885027864),(28,110512261349521),(29,626455994460376999025307025432),(30,9076870068535265902742),(31,12953575596),(32,5030456050778038632713363883892756),(34,1843241),(38,1139516821214765225),(39,1139536614571450532),(42,135253286338695),(43,22655684089167904363208482657389413295311049793589),(45,16617256711711587814067013104418627601),(46,614088385447988805622715064440),(47,1044962121036120230),(48,8781695141206178537647),(49,1116978479696379925),(50,5132063706320264502263063553417241),(51,1148557008569901247),(52,1139536614571450518),(53,4685909892268954984468),(54,1376296),(55,12655605971175900643348),(56,2832532237543186697977376836824664797561937941),(57,1139541010806177961),(58,1107991623890280617),(60,85772041625735),(61,571989053166296435671879008280),(63,76473708391824173130383384),(64,76472860120867794385805481),(67,9150346227178059530305),(68,136899398795288),(69,1116978477548707933),(70,31435318265738591692029960),(72,1062977070912282788),(73,125906229469332),(74,1148547662855119017),(75,1139536614571671721),(76,1144037461258649695),(77,5132034007548562454077941526798486),(78,1026924081684324520),(79,77078171625917602749145208),(80,139101174210713),(81,9408978994413085991064),(82,140200686010518),(83,1139516821214666845),(84,2821381865110318314419023283939172758030155798),(85,1139536611954204825),(86,1148557009106772159),(87,74961702756263220376477816),(88,2821381865775824869575333943728073003993579640),(89,76472159068023553353031744),(90,614090199132145361420754821240),(91,68009383128760127515590720),(92,74960079298654151489257592),(93,77078171400739270647906424),(94,68009309341783832677384256),(95,7379458821938318147612),(96,130857387729065),(98,905319743711641736),(99,227055459966998),(100,1139548705978130582),(101,37726427255220877562400048245629676095459138134020),(102,136905708273816),(103,21270224061050925755155257587472261142),(105,9335065932723052249140),(106,1107983376009306259),(107,711654513232298005),(108,626455997485935756691405717524),(113,1121462284355960856),(115,38689205310397981835649046),(117,1044931332159897735),(118,614086268241384489682369183816),(120,12581255988848588734526),(122,626472621581068598231352672376),(124,74961702855362755492569208),(127,1139516819939516569),(128,614087477868180381861017485383),(130,41209982773048835322558027308739403829),(131,9150454321265160814616),(132,1139536613699035293),(134,1139516820744806553),(135,70126147047257542822797476),(137,9335178528760983527605),(139,70126110063690805182537894),(141,9335047910077265846336),(144,37887541585330514065035604505527918644),(145,6896645737862226729591902273732696),(147,74959636504734939191738488),(150,626472620252903030419339026455),(151,1044962121103302832),(152,9335169500115546923039),(154,1139536614974103716),(156,9335097462319832539309),(158,9335101965916909772948),(159,5132034007548562481119332648059036),(160,479159614166044980620722591731484776398868),(164,564555063413402752342502572073),(167,16712122597),(168,1878056576125435977),(169,5172640903414405260092496608141353),(170,1139541013222080686),(171,1040442026183803012),(172,9150589484786702188664),(173,76473081517821627897118888),(174,106115489849497),(176,121509458256004),(177,76473081517817777927823413),(178,9335065917328211648665),(179,42208120880369470798698617350518939780),(181,9335083936124767641753),(182,1135000025098764425),(183,972885831676248197),(184,8560320698774136848516),(185,1843368),(188,12953297049),(191,9372053980518049562772),(196,38387121451964912892387357),(197,8560320698774136848533),(198,1008893737839919200),(200,9076838535089523908777),(202,846776247426293908),(203,815247201408360596),(205,140204713033900),(208,626472621581244261708644819064),(211,70126184012810432111771782),(213,1062975419631083653),(214,614087478458620310156846751864),(216,139648580722783),(219,3166850113202627131669033295454382120826470417),(222,1107994921686679684),(225,4685909892268955181085),(228,38552236802003043886529271934141300756),(234,6235715655576512020613),(238,17114325164),(239,23112760247157483919320301518829928325066762797176),(243,8302007721201071554713),(247,104464947339399),(252,106114684543129),(256,54408155911284314405404804),(260,9408979023550479843517),(261,900804048248143944),(262,140204712976574),(264,139101979844796),(269,684616416888258584),(279,887308094182588581),(281,140200551784613),(284,127006345175190),(288,1108012515215138985),(289,1148524019194241177),(291,262474421489111940856354586628),(292,74961960866552968532394086),(301,16980123808),(302,12953493664),(303,9335169517714511872120),(308,1040442026183917704),(309,1148557006959190185),(311,77078356169961869540040824),(314,7416428880081804624008),(318,68009493705632978291064852),(319,1769972931565568044),(322,1139531664957284500),(324,5030594705806053809150898916098068),(325,345768094125389603382474618869220177780758),(326,12483674284),(328,3800484193328966434857),(331,4722803382067185057812),(360,14905446628855839596585),(361,1108013067185963183),(369,12953534641),(370,1035927430030475292),(381,1143997876692525121),(403,1540287703718494281),(405,12752044182),(418,11275280449),(425,140200686035094),(427,135255970693295),(437,1031430430090764457),(446,127004935635091),(453,864795044384989340),(464,1026920230775717916),(465,140200686117036),(469,8301940149613870915734),(471,75564874335441879278198931),(485,140204712665248),(497,108311694327940),(498,109411205955716),(500,124804368744580),(512,112163609419908),(517,9335174025162966974664),(526,9297825615170408710168),(527,113263121064070),(528,126457260597382),(529,126457663250566),(538,106115355779241),(539,8560140525649903517832),(545,16711753881),(550,9335115477817450897565),(560,120406322233476),(562,125359158239381),(572,140199276650646),(576,9335097462319765594288),(577,94569141362841),(578,140204712632501),(580,1040442028130115734),(581,4706086065340196616688798272528408),(583,127005741097110),(585,5679649146097436139124084848115732),(592,16711999717),(595,127005338443912),(597,9371761233896007721086),(598,99517749108884),(599,9335115473968086614172),(600,15790989457674050715710),(608,1035947774888738918),(613,9334903781143751155862),(618,1139548706582134934),(624,463926291855605782),(641,127006345150630),(644,38690312137560402881421341),(696,8301940149613803806870),(697,6678405983748827086872),(700,38689205319405180285083677),(706,1148517422124417159),(724,15436906723),(731,1860043277731438630),(737,66796988920401885345120297),(741,71939646596761015184359593),(749,1148557009710751925),(793,1026926830060470372),(801,125907236135081),(804,8781695134059420057773),(813,1071980419862626473),(843,135802303979684),(847,140204712902849),(850,140203236540585),(863,1134991228871524484),(876,2039977),(878,3547457),(898,138551418675230),(902,17114833089),(903,1823994134176776196),(906,1139536613766406320),(909,3547445),(917,711654512695975969),(919,9076834016645147377832),(926,106115557081245),(927,3547417),(929,19948382936384840604368900),(931,76170886686170346486382724),(933,3547421),(939,125906699329705),(952,127005539770518),(962,113263121064073),(963,1013420428419653785),(972,756685010740740136),(978,9150431836805820104824),(979,1026900988382969956),(980,900800198816596040),(983,138548264091780),(984,9076834016644946051240),(989,1071984270167023791),(993,140203236270257),(995,136351522684969),(997,139101174472878),(1000,136349642825769),(1005,1035908187637710950),(1014,1144045712428294318),(1018,1107991623152009366),(1021,1040442026653720711),(1026,1008886589873487968),(1029,113263121064087),(1031,810728206269186100),(1035,572010483688054813),(1037,4686017983608820858902),(1038,188025011970118),(1039,864775251229179968),(1042,16712122569),(1047,1026930674324283433),(1048,139104060145757),(1054,1148555359906750654),(1059,2040009),(1062,127008962560169),(1067,9076843046387410583687),(1078,1013420430365892761),(1089,1139538264174731440),(1093,71335183677961894102401192),(1094,108312164229252),(1105,1062977070509400240),(1108,129757942775889),(1115,1062977069368598727),(1121,140204712902837),(1122,1116976830361927800),(1127,544987238132531220),(1129,1035953266741813289),(1130,74960817064825511073480744),(1133,981897982155882520),(1134,1044962122311188646),(1146,1044962122311188649),(1157,626466878999079603339101806748),(1170,1139516820744937641),(1171,1139548159443722414),(1173,106389936675054052161626144),(1174,140199679328406),(1176,8302007721203017785480),(1178,139100369068205),(1194,14093889002891697938463),(1205,12953551008),(1212,139103321989273),(1219,1540287703919820879),(1221,846776247090651269),(1225,3383639),(1228,17614339972782491530958064045432913926),(1229,103668635803040358059900936),(1232,572010485164589076),(1233,3383679),(1234,1062970470419120180),(1235,130304208306228),(1236,1531279404549349396),(1244,1148557009240957109),(1245,4722803376017522294813),(1248,9150310206077084893214),(1252,1148557007965921461),(1253,38690312137562603112677408),(1254,38690312137562053356797984),(1264,140199679221910),(1265,3416405),(1266,2892117),(1267,995384038536683655),(1269,38689205319407381657468960),(1277,140204713017532),(1278,1008890439305035872),(1279,8412724170455587283040),(1281,1148557006153883817),(1282,3800484191129942917140),(1287,106115489931424),(1289,1013430875927609497),(1293,139103590645948),(1294,8523301094991663906948),(1296,139100905914525),(1297,2040024),(1299,106115624304809),(1301,1148547662922252463),(1302,9408979015856314253487),(1303,1139548159443738805),(1304,104464947290247),(1308,314470321470415540720478142508),(1309,105015844151461),(1313,139100905971886),(1314,1116972980930379896),(1319,31435797993684394429415444),(1320,139103321989265),(1322,1071984270166769830),(1323,1148557006153785504),(1324,104465350074518),(1325,140203236073608),(1328,810731503931105332),(1332,9335079428127093751968),(1333,1585336894332870685),(1334,761196308224704647),(1335,1139541563179573424),(1339,1144039663100477509),(1340,1139548159779184797),(1341,70125667436395982534803588),(1343,1044930232648499336),(1344,8560158544446727987336),(1346,1139538263033618601),(1348,981897982156251301),(1349,99517144924293),(1350,8301940149613870915732),(1351,139100368904340),(1355,1139516820409262233),(1357,74961665718648338935627924),(1359,3449175),(1363,1139548157161939118),(1364,1148557008502694056),(1366,188024609292310),(1367,8412616116501197168692),(1368,12148048020),(1369,1540300898059354182),(1373,1035937876733272169),(1375,1044962118485704840),(1376,1040433780048076967),(1377,3514711),(1378,103366241001619),(1379,139100368904339),(1383,1531277205525930013),(1387,1031423832416788613),(1392,98966515687445),(1394,1135006622168555654),(1395,9408979012005607579801),(1397,99517144965253),(1398,810732055700734004),(1405,12483698857),(1407,103366241173637),(1413,106390195037559124553629725),(1414,1139536612960837796),(1421,1040437078246555688),(1422,12819202207),(1428,8560104494653659881605),(1438,9335079442970970595496),(1439,103366240837765),(1444,9371972933313453039716),(1447,139105000005820),(1449,38689205319407381657157652),(1450,981897982156210240),(1456,1040457421158686884),(1457,1026940575633997924),(1458,1148557008368713906),(1459,2040039),(1461,138550545940601),(1463,12617949332),(1465,1040435979675148435),(1471,423388948413464596),(1472,1139542110049312935),(1474,138550545940501),(1477,1044928033289609351),(1480,9371702663459204046949),(1482,98966516703367),(1484,2040040),(1489,1013420430231675033),(1492,139101174407316),(1495,98966248038465),(1496,139101174407332),(1499,12544925484194460270660),(1507,38689205319407381657157654),(1514,1044931881915850887),(1516,9224480046622554079378),(1520,869298644079419559),(1523,9335165015761937146024),(1524,1031423832416747653),(1525,250092300385911634847986851862),(1527,140204712542383),(1528,135252078354582),(1530,1148512474322165913),(1532,574465840824801729019882274969),(1533,1135012667871666273),(1537,140204712566957),(1539,106115489988783),(1540,106115489988767),(1543,9335169515514481582200),(1545,8560081976655523029127),(1547,106115489988671),(1548,1117012568382709880),(1551,139101174309024),(1553,1139534413736255641),(1561,905316444975276168),(1568,139103590383803),(1571,139100368904345),(1572,8302007724501753921695),(1574,139105000005852),(1581,5571353611107091849236),(1586,8301940149613401129108),(1588,1148539962044973096),(1591,1031423831812808851),(1594,8560302678878136598664),(1598,140204712960220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x307c08fc17312ad 0x21ec010895703fe 0x2b433f40218036 0x2b63e1865d041a) (w 0x17a401081479302 0x8600d896d0076 0x23ac0b185fb12c5 0x57e2a88105183e)) (q (w 0x255c00d897910f5 0x51c00d887b02be 0x25b401d85e90042 0x52c0e440218036) (w 0x51e5d480e9029a 0x57e086889b0a6e 0x4fe2d38641027d 0x15dc09f815f04b9))) (q (q (w 0x21ec083837b021a 0x454247415f9292 0x57e2f4815e82c7 0x57c4c086a90bb5) (w 0xffc11685c082bf 0x25b40af803a82d3 0x57e00d80211206 0x8b40bac2110801)) (q (w 0x19042df85bd02ef 0x17a42fd89630b4e 0x12d42be417b884a 0x278c0fd87df10b2) (w 0x14dc0dd8123141e 0x3fc4ab88b90362 0x226c0bd88eb02ca 0x2b4212837b021a)))) (q (q (q (w 0x25b4010890302be 0xec2f4801b10f6 0x1b0c32f8a888043 0xdfc1758b4f0cfe) (w 0x16fc2de83fd045e 0x17e443985a70c82 0x2a12091c5e910ca 0xfc40d815f8952)) (q (w 0xc1c3b8832d022a 0x6cc356824500f6 0x1ca03dc2ef04b6 0x228c32d86610f96) (w 0x1ee177807b10e2 0x5ee01f83070a05 0x21bc09185e900f5 0xec010830910ea))) (q (q (w 0x1ec056887e80f7 0x1ee01d85e910ea 0xff454484bd0d0d 0x16fc2de86c305c6) (w 0x237c0ad882e8247 0x23842fc894e82fb 0x60e19f806c8303 0x2a5c0ff813f0301)) (q (w 0x8209fc5e907b2 0x51400841818306 0x61e12282790106 0x676177819987b2) (w 0x9c33f86410469 0x1f2c560866104e6 0xbbc0ce837f06de 0xc14281419f8612))))) (q (q (q (q (w 0x91413c8435079a 0x9e20d1c5e9141e 0x67c0c041a5886a 0x60603d803b0bd2) (w 0x2d3c62086990245 0x1be42bc41238c82 0xd40ff889512a2 0x3fc459855f183e)) (q (w 0x1ec01081810306 0x2b45c889668303 0x5f62f4817d0246 0x17e433f864112cd) (w 0x2b43e588ef0cc2 0x5f41b785e905c6 0x67e2a9857882fb 0x17820cec5e90339))) (q (q (w 0x253435481a98cd6 0x9e411a80830b4e 0x10d4560802704e6 0x6741bf836f0f96) (w 0x6be18485e902fa 0xdbc3e582e31455 0x17a44698641169e 0x57c23c41b58d82)) (q (w 0x57e3ef81150afa 0x2b3c2a989e3119e 0x22cc07e89510a6e 0x3fc44a81b303fe) (w 0x6d4472824314ae 0x1ec0c081af12e2 0x1ee010803b0bd2 0x219409185f910e5)))) (q (q (q (w 0x235a0c0c5e910de 0x26620d7c8fb0bf2 0x1b9c4e68bb70922 0x10c06889e31346) (w 0x272c5a987df0fba 0x154437c8bc70afe 0x7fc09f893e81a3 0x14bc1e9839101a2)) (q (w 0x27459e81b305c6 0x23da09fc1af14d2 0x48c2df85bd02ee 0x60409f85a70c82) (w 0x8401d85e90046 0x3a45d4413f80f6 0xb8c330867e8303 0x6bc3e581c98c82))) (q (q (w 0x17a409f836f06f6 0x4fe03d80210076 0x6be177819910cd 0x14bc29b85730509) (w 0x28ba0e7c02301a2 0xa3446d86c50a7a 0x196c542865f0cc2 0x73c43884c91106)) (q (w 0x283c0d9886f0ff6 0x61c17783d30722 0xec2f481af141e 0x4fc177807b0042) (w 0x6be0748632830f 0x219c47b80830349 0xdfc1b7837b1582 0xec2f4813f030e)))))) (q (q (q (q (q (w 0x48c469413f80f6 0x305c06841878bd2 0x22cc29b81bb05de 0x23940b280ff12a2) (w 0x4341bd8895030e 0x4fc43a894311fa 0x1ec010803b0046 0x48c2fc896681a3)) (q (w 0x17a4056894d11de 0x25c40da88e4821b 0x5f41bd810c827f 0x280c47e4165827e) (w 0x20c13c417d92e2 0xdec21a8ac111ee 0x5f40ce837f06de 0x1ec068821b02ca))) (q (q (w 0x1ee010803b0bd2 0x16fc2de837b02ed 0x238c2d3864102b6 0x16f2068c5e91576) (w 0x4d4320822702ea 0x664439415b8b4e 0x5962f482ef02b6 0x7ec23b849b09a1)) (q (w 0xf64343867f03fe 0x257417786411436 0x3442f4816510ea 0x59621285fd0bee) (w 0x12644398c13083d 0x1a1433f85cb0c82 0x2b0417787cb0cc2 0xcaa0bac36f06fe)))) (q (q (q (w 0xb2c0d283d7028a 0x1f2c320867f058e 0x5d443a895d05de 0x17dc068816506de) (w 0x17a403d84250bfa 0x2d82010c0210076 0x69201dc3ff044e 0x48c4af407b9582)) (q (w 0x68a0a2c5e90bf2 0x21dc0a288e70106 0x6c4b9800112d2 0x1ea0a2c021128a) (w 0x7244af407b8106 0x1f2c03d88e70bf2 0x25140a2837f06de 0x42f4896910ee))) (q (q (w 0x1ee00d802112e6 0x239c4af817502b5 0x1ec21285fd0bee 0x25cc4b480010bd2) (w 0x22e2010c01b0042 0xfe41fb815d0196 0x14dc52787b716fe 0x226c07e8acf102e)) (q (w 0x84c08385510142 0x2c475887b0046 0x255a03dc5a312e6 0x2cf40ff852f028e) (w 0x21ec03d890314d2 0x48c4b189730016 0x1c344c040a19292 0x32a050c0a10197))))) (q (q (q (q (w 0x28430b896300f6 0x3064223407b9292 0x2a9c4d086c3080e 0x3a40a6814b08ca) (w 0x255c4c08ba9180e 0xb8c0ff85db0a5e 0x2745348be7167a 0x28430b807b1206)) (q (w 0x25cc005894910f6 0x17bc091896280f7 0x1cc454409d8bd2 0x2b3c4f187df0afa) (w 0x6cc07f88b90aa6 0x2a5c44d853707b2 0x2a0401f40a185de 0xbbc1e980a11206))) (q (q (w 0x21ec4a48083006e 0x1ec2f4809d11d6 0xde00d89490042 0x1ee437812310e5) (w 0x27646f812311c5 0x28645681231161 0x286c25784770d0d 0x6bc47d40cb8c82)) (q (w 0x2d2429b857916a6 0x157c0658893129e 0xf640d981ff0142 0x42f482ef152e) (w 0x259a050c6d701fe 0xf4c0ff80cb0752 0x2841778a9707b2 0x42f4807b013a)))) (q (q (q (w 0xdc00085f30bd6 0x12cc0db40378042 0x7a42be88591172 0x1f7c12d81b303f6) (w 0x1f044f184110e96 0x154429b8acf102e 0x3f443d8023020e 0xcaa03dc2af12e6)) (q (w 0x7fc163895718b6 0x1a7c1e5819b0a92 0x8403d89810746 0x1f2c43d837f06be) (w 0x240c1c0889b01fa 0x1ee00d803706f6 0x26ea050c23d0349 0x1a1c0d988710952))) (q (q (w 0x1904245825b1146 0x2194439885f086a 0x41e00085e910de 0x5160d282c70cfd) (w 0x10d404187cb0c82 0xdbc44280bf1126 0x27940a040bf8702 0x1be42a88537159e)) (q (w 0x50607e80010bd2 0x237c471848111c1 0x19fc320894e828f 0x20c0d282c70cb6) (w 0x52c611893e8297 0x17a41718141028e 0x2fc1b787cb0002 0xdc1c0836f020e))))))) (q (q (q (q (q (q (w 0x42f585f30bd2 0x28b2083c02100f6 0x21fc43987cb086a 0x23ba0a0c36f10ca) (w 0x6da0a3c8e3145a 0x25144568185011e 0x1f4041872b10a2 0x1d2c4c989870142)) (q (w 0x14dc56787c10f6e 0xabc07e80010bd2 0x24fc573894c811f 0x51c07f808f0296) (w 0x17ac2f985e905c6 0xdbc1af87cb0002 0x41c0a080bf0702 0x17cc2f480370046))) (q (q (w 0x8403d80010bd6 0x1f2c21a8144811f 0x219c46b89a70106 0xdec1b7808f11ee) (w 0x17ac2f985e9006e 0xde010807b0002 0x7fc4ab85510209 0x17d40a9407b92d6)) (q (w 0x22e42a98104811f 0x2860ff81e912ae 0x23c1ea806712c5 0x19e050807b1302) (w 0x2840338a0f11d5 0x6c43d80370042 0xfc42e18b3c80cf 0x1ee2fa82510b56)))) (q (q (q (w 0xf4c18b822b007d 0x31045a782e30d36 0x258a03dc07b12c6 0x23ac00b85ed0156) (w 0x84033890300f6 0x6c43d8973006e 0x103440b811e802f 0xf2c4c0406784a2)) (q (w 0x19e48180a100ce 0xf5c4b182cb14dd 0x2c21a85e90bda 0x240c050806711d6) (w 0xe041bd87cb1136 0xdc010801706de 0x5e00d887b12e6 0xdc00b85f10001))) (q (q (w 0x4cc3e840178042 0xde30580ac8043 0x8600d8021002d 0x270408c855f01b1) (w 0x3dc00d8065183e 0x28c4c04067802e 0x84475806700f7 0x8600d80170266)) (q (w 0x23e2a8855f1381 0x2dfc60481191171 0x2cf4118852f126a 0x1443d240a19762) (w 0x8ac01f87f50a06 0x1ab42a88aff0142 0x5cc4ab82ff1762 0x240c4b680170302))))) (q (q (q (q (w 0x146128801b0042 0x252402880371301 0x140a01bc01b12da 0xbfc1228925007e) (w 0x240c01b88eb00a3 0x8600d896d0042 0x6c010837b0f8d 0x235201bc0170266)) (q (w 0x10d40d2802702f6 0xdc47586131582 0x2524010837f06de 0x1f1a010c01b12da) (w 0x2fe00b80378266 0x185c09140d98036 0x154457f80a101ff 0x5cc0c0895705fe))) (q (q (w 0x36400d8251002e 0xea45f7872e820b 0x4144c082ff0d56 0x171c00d825101b2) (w 0xf4c492803e820b 0x19c0268902820f 0x1ec00d810511d6 0x5c099810511d6)) (q (w 0x8400d89490036 0x19e26487148043 0x6c010837b017d 0x1644cd84e880f7) (w 0x270413c81150262 0xfc11e8a590366 0x10d42f48065183e 0x25cc03d88eb0016)))) (q (q (q (w 0x2b843e5836f06fe 0xdec48180170702 0x2f1a010c01b0042 0x235c09b813b014e) (w 0x2d4a03dc6f901ee 0xf640d980731062 0x1ec1a088d705de 0x11c042407b8df2)) (q (w 0x29440088279004e 0xbbc03988a2814f 0xd0446b88f711f2 0xd2400085e900f6) (w 0x1ec026806c80f7 0x1444ae404d8692 0x4342f5813e80f7 0x241a04ec5e9013a))) (q (q (w 0x17ac1a088fd015a 0x2532056c0010bd2 0x2b4051896701fe 0x27417781070266) (w 0x1361a4804d0002 0x1a1c1d38593115d 0x1cc4b583d30daa 0x42f4806d05de)) (q (w 0x1342a8855f0692 0xd2463488ee813b 0x8404e804d0a92 0x228c04c40ad802e) (w 0x28c03983a7129a 0x17a409982ef144e 0x8404e804d0002 0x45a026c0ad002e)))))) (q (q (q (q (q (w 0x266c5564073847a 0x9e40d9811500b2 0xb2c163825b14b2 0x17a403986410cfe) (w 0x22ba02ccae10002 0x30c0428067031a 0x296413c8027008e 0x1a1c01f823d04b6)) (q (w 0x157c2a880730c82 0x42f4813300b2 0xdfc3e5806d086a 0xd241bd838106de) (w 0x1ce332819a80b3 0xc1c5f7408591de 0x11c1a0880f120e 0x8f413c8a59004e))) (q (q (w 0x1f2c0428435007e 0xdfc1a480010bd2 0x13402c837b06de 0x255a010c0170042) (w 0xbbc0328245014e 0x109409985ed12da 0x11e4b9800b0bd2 0x226c42c813100b5)) (q (w 0xcc52881b31382 0x11c0328957183e 0x24cc48180d911d6 0xce01080170036) (w 0x56c33f86610f95 0x2abc47e89a705de 0x17c406883410bd2 0xcc00085fd0bee)))) (q (q (q (w 0xce0108425002e 0xfc1e98c4105c5 0x11e5d8837b0456 0x11c534808f0141) (w 0x94417f818115fe 0x6c019837b002e 0x136112810e808f 0x258c2f6805112d9)) (q (w 0x23ac00585e9009a 0xdec0108425008e 0x11e00d89730066 0x1094068804d00f5) (w 0x17a42fb85fd06f6 0xcc02380010be2 0x1aac10440478042 0xdc47580a30752))) (q (q (w 0x279c3d240378266 0xdec5d483530796 0x6c4c080371392 0x5e02380170266) (w 0xdec0268a0312cd 0x17dc2f480d10066 0x11c00b80010bfa 0x2d5200bc021084a)) (q (w 0x2d3c33f86c30cbe 0x16f4151829d0422 0x19042d385bf1116 0x17e42f989111226) (w 0x63a010c5e904a2 0x7144448bc70a5e 0xd6448786f90af2 0x140c05e855f022a))))) (q (q (q (q (w 0xb401888a70ee2 0x8d424183050056 0x30cc1738afb1096 0x244c1228abf04f2) (w 0x42f485ab0bd6 0xce486808311e2 0x1a1c06584bd0235 0x190450d8afb00ce)) (q (w 0x17a401989111882 0x84434890d11b2 0x5c00d89190002 0xde20b805e8067) (w 0x246447883410065 0x244a019c0170036 0x17dc2f8891102b6 0x23642f48033084a))) (q (q (w 0x6c48c80010042 0xd3c2814033802e 0x2c6c13c8afb06a2 0x23642f488690106) (w 0x244c48680330042 0x6c48c80010bd6 0x24644788341002e 0x52023c0170036)) (q (w 0x80200ac913143a 0x28841c482df047a 0x13243f6867c809b 0x1a1a028c90d016e) (w 0x15ec42584a905e2 0x278c5a987df03a2 0x154437c8acf0a6e 0xe2c07e8051121e)))) (q (q (q (w 0x542e3804d1112 0x17a432081ab103e 0x244401986d711e2 0x23644348083008e) (w 0x6c48c80010042 0x23c41a08017121a 0x5600b801b1232 0x11d423d844d1215)) (q (w 0x4d42de82270802 0x244448986410b4e 0x17a421285f70be2 0x2472019c02111b2) (w 0x21a4041801514b6 0xcc486802111b2 0x5c00d89190002 0x11e41518436808f))) (q (q (w 0x19045a781ab103e 0x11c48985eb1222 0x23642f488690106 0x2474360890d0042) (w 0x24640008033002a 0x25200ac0170036 0xd0400a40218c8e 0x5c00d891911e2)) (q (w 0xa3456081a8802b 0x12f409740338d52 0x130c3228686808f 0x1b1457d804716aa) (w 0x1e423040478d86 0x2bfc5aa80b301b6 0x2dbc35680370662 0x11c0898b1b05fe)))))))) (q (q (q (q (q (q (q (w 0x17e446c85eb1226 0x17dc48680150bd2 0x5c00d89190002 0x1a1421d84a6808f) (w 0xe1433082df0b96 0x17a40238a4306e6 0x24342fc88d9002a 0x42f589130bee)) (q (w 0x11e00b801b1232 0x2d5433084bd0cf9 0x2d3c62086c3051a 0x10cc03040518c82) (w 0x290c330867d0cfe 0x4e42de83fd00a2 0x17cc48689130b4e 0x14632085e90bfa))) (q (q (w 0x1a1c5c0843f04e9 0x17c416f890d0cfe 0x2d3c4898a4306e6 0x2c342df86990b4e) (w 0x190402888d9044a 0x42f480471222 0x5400d80171232 0x1a6401280c8802b)) (q (w 0x6e1108a7e802f 0xa32012c3371205 0x1ab401e40478c8e 0x14619b8014807b) (w 0x166028884711ed 0x16e510838900e5 0x7ac5098c4901a5 0x198c0ac86f080bf)))) (q (q (q (w 0x191c322819b03ba 0x1aac36089fb0da2 0x196337819a80c3 0x9600a80590049) (w 0x2d3c44582a30b7d 0x185432086910d26 0x31f4355826e80b3 0x96012806c80e7)) (q (w 0x14bc4d2864700c9 0x23f40908149120e 0x2e642f4860900a2 0xa32012c577004a) (w 0x19634c86c505a6 0x94028817311f1 0x185402c86b2804b 0x23aa012c06d004a))) (q (q (w 0x96012890300a2 0x552028c6010121 0x288436886d50d8a 0xbfc56b40598a86) (w 0xde305803680f3 0x1d0a03dc6ad05a5 0x14440f340238046 0x1ae278806a810b)) (q (w 0x102a047c3df048d 0x183400840918c2a 0x17e288805e8023 0xa4204ac51102cd) (w 0x13c414b409987e2 0x2861a18014813b 0x27ea051c8471299 0x2aa424281dd0c9a))))) (q (q (q (q (w 0xbfc3538bef0f62 0x1edc12a85b6814f 0x2364d48a05011a 0x1034212896714ee) (w 0x23bc051814f0bea 0x9435380a712e2 0x1a4c04840a396ce 0x1ac4474091829e)) (q (w 0x1a9c0448c47104a 0x38a044c0a1002a 0x28c01280890142 0x254403588948113) (w 0x226044806c8143 0x253c44986fd0a11 0x2b41f8808c815b 0x17a462380a1081a))) (q (q (w 0x545118b990a32 0x5cc5b384250122 0x94051808900da 0x1b1402340898db2) (w 0x11e51086d10daa 0x3c2046c3390029 0x1bf45a984dd0782 0x13cc221893e8123)) (q (w 0x13cc07140a389e2 0x22604484f709e2 0x9fc56183950961 0x194c2a886fd103a) (w 0x17844c084071002 0x91435288f50bfe 0x17a412889730b8e 0x2ce2b280f8815b)))) (q (q (q (w 0x240c43d84f70119 0x1dc53f408d8112 0xc1c1898a45041e 0x278438d8a3105ee) (w 0x26043e083bb17ea 0x226c0e18acf06ca 0x17a4481895700ba 0x2244b98015010e)) (q (w 0x2de0468129004a 0x2f62f485ed0491 0x14f42a080b30161 0x2f44b18017189a) (w 0x2dc0f587871292 0x21c2f4808d0252 0x2244b98015004a 0x31f40848c0e8163))) (q (q (w 0x2b42ee803c8167 0x17a435682450912 0xfe4047403d9292 0x278c54f84df1566) (w 0x28e437388371072 0x474020803d12da 0x21c49980cf022a 0xd8c04e839712e6)) (q (w 0x2d4c29a801f06c2 0x260437e855f038e 0x22e400a890312ae 0xf601280890162) (w 0x1043db8115018d 0xf414480419352 0x26042af8025011a 0xf604480b11172)))))) (q (q (q (q (q (w 0x2d4c1af852f1435 0x255c0e386fd003e 0x260401e89630abe 0x240c00a80b11172) (w 0x127c405401f8112 0x23e060884d0022 0x23c4b6806f064d 0x2342af827d1292)) (q (w 0x260401e8963004a 0x7c04480b11172 0xf602d8060803f 0x2b3c5bf89e302bd) (w 0x240c01e889b0a6e 0x154c4b980870bd2 0x22e400a8957038e 0x7c01280890162))) (q (q (w 0x108c029847880b7 0x13244368a5b150a 0xa635580290106 0x231401382330169) (w 0x44122865d041a 0xa44a485ed12da 0x1be2f4807312c6 0x234043801f00b6)) (q (w 0x540448973004a 0x16e1a1887a803f 0x226a039c0150112 0x260400f8c4700d6) (w 0x11a046c0150112 0x2b1446a8a4501d6 0x226c29783871316 0x1bf42a8806b16a6)))) (q (q (q (w 0x23ac04385e9003e 0x11e0448973002a 0x4041c3808b1395 0x258c11280930eae) (w 0x1bf42a889490082 0x23443d81d91302 0x11c00f80150112 0x21ec03981d911d6)) (q (w 0x260400a8957011a 0x1ce0b980478112 0x2bfc55383af0221 0x4b426a8a5916de) (w 0x22e43d82ff022a 0x68439f84931485 0x2dfc274852f0f9a 0x236312801f0112))) (q (q (w 0x4640458b1d1171 0x18940578a85011a 0x11c264801f00e6 0x226a045c08910f6) (w 0x6fc0e588b901ea 0x9c00c408d90f6 0x290c265823d05be 0x3741ae8aa6813b)) (q (w 0x1e9408884d514b2 0x7bc04e8b6f15fe 0x1cc3128a85163a 0x22c2af88b901ea) (w 0xbfc4c08015011a 0x11c264801f0112 0x157c13e81728117 0x22c099807f1172))))) (q (q (q (q (w 0x10942bb80891302 0x27457f408b808e 0x157c24788b90032 0x17a42f6804112da) (w 0x260400a8973010e 0x5cc00f82ff0112 0x2240458949008e 0x13c040825e8033)) (q (w 0x258c03982250eae 0x11c044801f0032 0x6540758a448033 0x1061c3898b158a) (w 0x300c03089b90335 0x6400f8089008f 0x64278811e8033 0x1b145ec401f8112))) (q (q (w 0xc8c194828d08ba 0x9dc06285a90846 0x1c002816f04d2 0x2e8c04a8a850062) (w 0x20c31289310992 0x255c277807f00c3 0x13cc4a4801f09e2 0x22400c84f710f6)) (q (w 0x6b41d540738b56 0x7c278895709de 0x13dc43d84f31292 0x22403989630032) (w 0xee01d815680ff 0x132432088b70845 0x2e5401d861f1262 0x1fc0fb81ad18ca)))) (q (q (q (w 0x255c277807312c6 0x252400f808309e2 0x6427b887b09e6 0x2bac04a403b8112) (w 0x21ec01d816b01da 0x2524278895709ee 0x7c044801909e6 0x7c31280288077)) (q (w 0x21ec279803b1292 0x64278895709ee 0x13c443840198112 0x1464511401f89ee) (w 0xee2218029908e 0x25344b884e112cd 0xb94270889280e7 0x264c3ee8a6b111e))) (q (q (w 0x2d9c0a7807309d2 0x5fc08a8ab1041e 0x6c43538015077e 0xefc0bf8129188e) (w 0x1ce07486a7002a 0x157c1cb8beb129d 0x201445781b900f2 0x1cc49f895b1122)) (q (w 0x454092812b0252 0x941df8c4702fe 0xec00c80e9002a 0x24fa014c0290d4e) (w 0xec01484f109e6 0x5402d88ea8053 0x13c4012403b89e2 0x255416883c880b7))))))) (q (q (q (q (q (q (w 0x10c011870f072e 0x272c5e386dd1346 0x14dc1af87e70fba 0x3ec0778a6b03a6) (w 0x311c17f889b0632 0x24cc4b9801901d2 0x13c400a86fd0aa2 0x260401d805b0266)) (q (w 0xa601488eb12ae 0x10343ef815112b9 0x10e27889eb0afe 0x1acc55484850279) (w 0x13c4012801901d2 0xec02dc0290d46 0x1ce55480248077 0x2ea03fc02909e2))) (q (q (w 0x1fc17f8079095a 0x13c4012805b0076 0xee014801901d2 0x29a02dc0730051) (w 0x255c012805b0942 0x7a012c0290076 0xec4ab80250146 0x104c011401f82e6)) (q (w 0x8e2a88ab309d2 0x1b9a012c6d9003d 0x1f744e589a30b92 0x74c29b80428053) (w 0x224c2f680028077 0x154401d8897112a 0x3cc44a40038dfa 0xf444d403b90ea)))) (q (q (q (w 0xf6012801901fa 0x255c07b807110f5 0x33c02e88b88087 0xf44c086fd0086) (w 0x2c2f480151266 0x226c4ab8973003e 0x240c07b887b01fa 0x18a01ec0250032)) (q (w 0x9400c80e9151e 0x2bec11e827880b7 0x1765b783731486 0x3a402d80718106) (w 0x7c00585e90032 0xf4012894912e6 0x1ce5218194807b 0xa2c45c80571535))) (q (q (w 0x10c37e8551019e 0x24cc4b980e91302 0x21ec212851712ae 0x27c008404381ee) (w 0x25b407b887b084a 0x10c05989630bda 0x6407e889b002a 0xf44b9801f0016)) (q (w 0x262c0934043804a 0x1061c38041158e 0x258c02081891135 0x64074805b0156) (w 0x7c00585e9002a 0x240c01e895712e6 0x260201ec0250086 0x10c481803d008e))))) (q (q (q (q (w 0x19ec2cd403d804a 0x91446281df004e 0x150c0fb844d0022 0x13c01888c48023) (w 0x17b44b18069012e 0x17a4536801112da 0x7dc54689490a86 0x3f444d89730016)) (q (w 0x21ec074801f007a 0x240c012801901ee 0x3a45474011804a 0x2522013c0110032) (w 0x58c054404180e2 0x17b44b683f11302 0x3a42f4803d0082 0x2ac4b189730016))) (q (q (w 0x640138063003e 0x2c03780250022 0x18c01e8973003e 0x2e00c8025004e) (w 0x226c07e80b91205 0x25245468c6503ee 0x13c4279887b12ae 0x7c012800b09ee)) (q (w 0x52005c01901d2 0x4600584f5068a 0x66106802103b9 0x18200fc33b120e) (w 0x7c00a40218a22 0x7e008800b09ea 0x964b385eb12e1 0xcec47d85eb11f9)))) (q (q (q (w 0x54000801f004f 0x254200fc00b09ea 0xcec00a403d93fe 0x1b9a020c00b09ea) (w 0x1a7432983350722 0x101c08a85e314aa 0x264c4d18ab309d2 0x55a021c5510d5a)) (q (w 0xd1c433812903aa 0x10c3ee8a6b110e 0x17a427a8aaf11f2 0xcec12286fb0002) (w 0xc141ac8502808f 0xac5108afb031e 0x9e414e8235005a 0x221c2978abf094e))) (q (q (w 0x219c585892b0106 0x10c1a381c70fba 0x2abc47c88a50aa2 0x91437d80010bd2) (w 0x54008801f008e 0x5419d800b09ea 0x2982015c00b09ea 0x40208aaf00be)) (q (w 0xac00584f5002a 0x2abc0108a60808f 0x13d400a80010082 0x7c36b80110016) (w 0x401380470056 0x7e00584f5002a 0x219c4468157011d 0x13d400a833b068e)))))) (q (q (q (q (q (w 0x16f40088051044e 0x17a400f86410b4e 0x29fa010c00b0002 0x6c23c40278106) (w 0x6ac530808315da 0x23f448385f111ee 0x17a427a80150082 0x7c320800b0002)) (q (w 0x268200dc0210022 0x26c29780910b92 0x17a40358887009a 0x20c57688f90aa2) (w 0x19040d5834710ce 0x13d400a801f0036 0x8447e85f111ee 0x44020800b0002))) (q (q (w 0x1f744c980228057 0x221c53580fb01de 0x8e433819303c2 0xa62a880290afd) (w 0x14dc369804d110d 0x22941cb80290a5e 0x3a454d81b30046 0x2bb404180170056)) (q (w 0x17a4357834710ce 0x13d400a801b0df6 0x17c447b81ab11f2 0x2c000802111fa) (w 0x4400f86410082 0x127c4368a60802f 0xb7c02c801d01a6 0x23dc26480670cfa)))) (q (q (q (w 0x5c02088fd0be2 0x17a400f86410042 0x13d400a83bf0002 0xbea00bc0110016) (w 0x6624780190956 0x66c251852b0981 0x6e60188c304d6 0x66c251852b16c5)) (q (w 0x6c2f588c304d6 0x16a40128b651806 0x21d200cc2ff0032 0x200dc8730bd6) (w 0x2c27a80150032 0x2a3a00cc0170022 0xf9200ec85f0ae6 0x15400e8aeb024a))) (q (q (w 0xd1c373865314aa 0x1ac2748ac31076 0x1bec00085e90aa2 0x45400584f5002a) (w 0x9141968391091e 0x7e00882ff0d5a 0xd1c4388aeb13f9 0x13d400a8019003e)) (q (w 0x5c008848f0016 0x39c29b801c803f 0x49400980d7068e 0x1ec120804b07d2) (w 0x12b4039805d163a 0x7c0748a8b151e 0x1ab41228115065a 0x42f482ff091e))))) (q (q (q (q (w 0x6437d80170022 0x4e00584f5002a 0x311c05085eb1125 0x5403583470036) (w 0x2c000803d09ea 0x3cc2f583a0803b 0x7e074801b0076 0x1f410582051535)) (q (w 0x98c00f84830106 0x12b418d805d0006 0x740748a8b151e 0xefc2f486af05fe) (w 0xc2400884f5002a 0x4c01e8019002e 0x2fc2001c00b0002 0x290c017811101b6))) (q (q (w 0x1a4c3ab8093070e 0x2ac1128135161a 0xe00b80110006 0x14f449381910b3d) (w 0x29e4089820311b6 0xe45428065163a 0x17dc43784c9006e 0x140c35685e910e6)) (q (w 0x41a3824505fe 0x4400b8003077e 0x4e00584f5002a 0x400983470035) (w 0x4e00584f5002a 0x1e9c04a85f70415 0x56092812b0252 0x6e2fb85eb1285)))) (q (q (q (w 0x6c4a085f112b9 0x6c2b880948037 0x4c5758015091e 0x2c00080190dae) (w 0x2e00180170022 0x198425387850b95 0x241f44013850e 0x2d3c040800d001e)) (q (w 0x4d429e85410d32 0xc0058225009e 0xca001c011002e 0x774281869d060a) (w 0xafc1464009848a 0xfa41f288f48017 0x3e1228042801b 0x212008c12506f9))) (q (q (w 0x934281401583fe 0x177c324828c802f 0x1a6436386c900f6 0xea432e87c3107a) (w 0x914594820a8033 0x2e2c3d4401d891e 0x6c637822500f2 0x3200ec5e9003a)) (q (w 0x91413b8b8b00ee 0x17a4000400d8022 0x8603a8756803f 0xd241a08799101e) (w 0x9600187ae8047 0x9ca014c12b0b09 0xc482402b85de 0xaac165828c8067))))))))) (q (q (q (q (q (q (w 0xde1a786870d0a 0x2e1a7829f0015 0xe6356841b10ad 0x8ac2df82ab062d) (w 0x5c430282ff0b4e 0xcd201dc5a70456 0x1ab412587bb0596 0x1061a78b6e807b)) (q (w 0x38402080e50471 0xd6c5b98b6e8083 0x1ab402086a106aa 0xa32020c2ff0b4e) (w 0x104003824b0076 0x1c17f80d4800f 0xaac18e40438d5a 0xa32023c22b0b7e))) (q (q (w 0x1784021804706ae 0x169c3568041000e 0x62c5f4400785fe 0x16f2020c22d02d2) (w 0x190403286d102c2 0x2374029803d1486 0xbfc3568039049a 0x16f201cc5a70272)) (q (w 0x10401c864107c6 0xe600382ff0b4e 0xec3d7803f002d 0x169c17f8041000e) (w 0x93402a88dc802f 0x1ebc17f85a70d5a 0x169c0208039000e 0x5fa003c01f05fe)))) (q (q (q (w 0x7e17f84ad125a 0xcac13c83051475 0x184c00680830ee2 0x1aac00c4039848a) (w 0x2e00580368033 0x23da009c2810025 0x17c44b7401d803a 0x4ac24740379296)) (q (w 0x445578b290f4e 0x17dc2f4884d048a 0x2e2c3ed403b803a 0x6c6378079044a) (w 0x742f8803b11fa 0xc43e403b8bd2 0x21d40038872807b 0x2ebc43785f10bee))) (q (q (w 0x1543d34007868e 0x3435680110446 0x17a4557801b05fe 0x2e2a020c01d0bee) (w 0x23c21088fd044a 0x17a400e85f10082 0x1e19d80070076 0x3453d803118e9)) (q (w 0x144404185e90072 0x25bc2f58964803b 0x5cc003801d0063 0x92003c0010006) (w 0x1e463782251716 0xcec2f480070066 0xd1c43e800102e6 0x37c01140078006))))) (q (q (q (q (w 0xc7c18b8697167e 0x9cc13d804917c2 0x8942f4836b086a 0xc48d401d82e6) (w 0x1c000801d0047 0xc43568074803b 0xaa012c0030002 0x289c122803f043a)) (q (w 0x9601285e90062 0x7400081730006 0x1c001891b007a 0x740018b6a803b) (w 0x1e0038022803b 0x32011c01502e5 0x12fc009828d0546 0xf5c1ec800b069e))) (q (q (w 0x7fc011801b05de 0x190a009c1730bd2 0x131401f822117f2 0xbbc1eb83d90016) (w 0x4c0b985e903fe 0x5cc00e8007002a 0x24c5c240078002 0x17e4476400b81d2)) (q (w 0x9040cb401392ca 0x1b6447640158d5a 0x1c141e8401b808a 0xf5a00ec1b30382) (w 0x8e1d282ef0366 0x1e00d800712fd 0x1b448d800b0049 0x45c28349068e)))) (q (q (q (w 0x92005c97f0266 0x227448283790eae 0x14dc1a4834100da 0x2c1a38b531236) (w 0x256427885510df2 0x2e4bf8001000e 0x241435580210049 0xd1c1a0806d1236)) (q (w 0x400589830692 0x8c39e400b92fe 0xbcc1a4806d003a 0x76448d81d710b6) (w 0x25fc00581cd113a 0x52005c00712b2 0x2ca408582ff037a 0x29ac19d889d120a))) (q (q (w 0x3c12280110fba 0x21f400085e909e2 0x25644bf86f90016 0x260c1a286ad000e) (w 0x8943a3400f92fe 0xcec482807918de 0x25bc01885f311da 0x21f400085e9001e)) (q (w 0x24a007c97f0016 0x24145a9802501d2 0x5629b85790376 0x227400a81f91175) (w 0x241200ac2ef006a 0x17cc4b780170306 0x246c00a88ed0026 0x42f484f1001e)))))) (q (q (q (q (w 0x1be42a8800b10fa 0x1c4ac897f1306 0x4e0148ae4801f 0x2e2c5ea829d08f1) (w 0x11e200ac7af0d7e 0xdc0d382e70286 0xb4017800d04f6 0x17a40b68015000a)) (q (w 0x22ec5fd819e800b 0x40c4f080a5113a 0x24140028125060e 0x1c4ac84f10026) (w 0x2c43e897f0002 0x9c01b4005801e 0xc2006c5e9001a 0x87c11080150022))) (q (q (w 0x1072006c5e9001a 0x244b785eb0676 0x42f4891b001a 0x1b5c005887d12fe) (w 0x9ea002c005001e 0x5b400a82ef044e 0x11e400481250062 0x400285e9001a)) (q (w 0x3c005887d12fe 0x641a2891a800b 0x1447685f312de 0x25fc00085e9001e) (w 0x2645b3896e8003 0x5e44a5889d0a6e 0x23b400389590886 0x4353814f12ca)))) (q (q (w 0x1a9c00380cd1236 0x83c27040058002 0x42c00f8ab1022a 0x146404c8537113a) (w 0x2594310896f1296 0x53c5cc8a2316ce 0x1a9c476800712b2 0x40198005077e)) (w 0x1b644768005066e 0x30002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h58 h59 h62 h81 h91 h120 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,Z823,(R Z1760 u106 106),(R u120 Z2674 120)⟩,⟨⟨Z186,Z3940,Z186,Z186⟩,(R u85 Z1060 85),(R u101 Z1939 101),(R u120 Z2908 120)⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,(R u121 Z1268 121),(R u42 Z2234 42),(R (R Z3288 u56 56) u62 62)⟩,⟨⟨Z693,Z4166,Z693,Z693⟩,Z1542,Z2459,Z3611⟩⟩,⟨⟨⟨Z61,Z3858,Z61,Z61⟩,Z922,(R Z1815 u107 107),(R u120 Z2690 120)⟩,⟨⟨Z308,Z3961,Z308,Z308⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z533 u27 27),Z4080,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u91 Z1379 91),(R u37 Z2278 37),Z3385⟩,⟨Z747,Z1582,Z2488,Z3654⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3896,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,Z1859,(R u120 Z2790 120)⟩,⟨⟨Z379,Z3983,Z379,Z379⟩,(R u85 Z1159 85),Z2048,(R u121 Z3132 121)⟩,⟨⟨Z593,Z4106,Z593,Z593⟩,(R u28 Z1410 28),Z2369,Z3441⟩,⟨Z784,(R u28 Z1612 28),(R Z2591 u122 122),Z3715⟩⟩,⟨⟨⟨Z153,Z3919,Z153,Z153⟩,Z1016,(R u101 Z1898 101),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z441 65),Z4025,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R Z3232 u59 59)⟩,⟨⟨Z621,Z4143,Z621,Z621⟩,Z1501,Z2406,Z3508⟩,⟨Z804,(R u37 (R u1 Z1678 1) 37),Z2642,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z842 1) 21),(R u43 Z1770 43),(R u120 Z2678 120)⟩,⟨⟨Z247,Z3946,Z247,Z247⟩,(R u85 Z1068 85),(R u37 Z1960 37),(R u57 Z2923 57)⟩,⟨⟨Z496,Z4065,Z496,Z496⟩,Z1288,(R u42 Z2239 42),Z3321⟩,⟨Z718,Z1546,Z2465,Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,Z1831,Z2697⟩,⟨⟨Z332,Z3967,Z332,Z332⟩,(R u85 Z1110 85),Z2011,(R u121 Z3036 121)⟩,⟨⟨(R u91 Z544 91),Z4088,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1387 91),(R u101 Z2304 101),Z3410⟩,⟨Z771,(R u91 Z1586 91),(R Z2537 u81 81),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z979 91),Z1867,(R u120 Z2795 120)⟩,⟨⟨Z402,Z3999,Z402,Z402⟩,(R u85 Z1169 85),(R u120 Z2054 120),(R u121 Z3144 121)⟩,⟨⟨Z600,Z4111,Z600,Z600⟩,(R u28 Z1414 28),Z2382,Z3454⟩,⟨Z788,Z1630,Z2600,Z3721⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,Z1022,(R u37 Z1906 37),Z2849⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,Z1222,(R (R u43 (R Z2193 u41 41) 43) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,Z1517,Z2417,Z3521⟩,⟨Z809,(R u101 (R u65 Z1704 65) 101),Z2647,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3823,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z896,(R u43 Z1782 43),Z2682⟩,⟨⟨Z284,Z3952,Z284,Z284⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨(R Z507 u106 106),Z4071,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u28 Z1302 28),Z2267,Z3326⟩,⟨Z723,Z1553,Z2474,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z932 u81 81),Z1844,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3973,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1130 21),Z2024,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R Z560 u107 107),Z4094,(R Z560 u107 107),(R Z560 u107 107)⟩,(R (R u91 Z1391 91) u92 92),(R u42 Z2330 42),Z3425⟩,⟨Z776,(R u91 Z1591 91),(R Z2565 u58 58),Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,(R u37 Z1875 37),Z2804⟩,⟨⟨(R u1 Z408 1),Z4011,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,Z2059,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z609,Z4134,Z609,Z609⟩,(R u85 Z1478 85),(R u43 Z2388 43),Z3467⟩,⟨Z792,(R Z1653 u92 92),(R Z2616 u59 59),Z3737⟩⟩,⟨⟨⟨Z176,Z3931,Z176,Z176⟩,(R Z1036 u92 92),(R u37 Z1913 37),(R u120 Z2888 120)⟩,⟨⟨(R u42 Z469 42),Z4035,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u120 Z1227 120),(R u43 (R u42 Z2224 42) 43),(R Z3260 u128 128)⟩,⟨⟨(R Z668 u69 69),Z4153,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1532,(R Z2429 u107 107),Z3546⟩,⟨Z813,(R u42 Z1726 42),Z2655,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,Z903,Z1798,(R u120 Z2686 120)⟩,⟨⟨(R Z297 u69 69),Z3956,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨⟨(R u43 Z519 43),Z4076,(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2271 u106 106) u107 107),Z3338⟩,⟨Z737,Z1569,(R Z2484 u128 128),Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,Z946,Z1849,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z363,Z3978,Z363,Z363⟩,(R u21 Z1144 21),(R Z2035 u56 56),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u28 Z573 28),(R Z4100 u62 62),(R u28 Z573 28),(R u28 Z573 28)⟩,(R u28 Z1406 28),(R u42 Z2347 42),Z3432⟩,⟨Z780,(R u91 Z1597 91),Z2580,Z3708⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,(R u28 Z997 28),(R u101 Z1891 101),(R Z2829 u56 56)⟩,⟨⟨(R Z429 u41 41),Z4019,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1199,(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3213⟩,⟨⟨(R Z615 u92 92),(R Z4139 u62 62),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1487 85),(R u43 Z2395 43),Z3500⟩,⟨Z796,(R (R Z1658 u92 92) u128 128),Z2627,Z3752⟩⟩,⟨⟨⟨Z182,Z3935,Z182,Z182⟩,(R Z1040 u92 92),(R u101 Z1934 101),(R u120 Z2898 120)⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,(R u57 Z1242 57),(R u43 Z2228 43),Z3270⟩,⟨⟨Z678,(R Z4159 u62 62),Z678,Z678⟩,Z1538,Z2437,Z3569⟩,⟨Z819,(R u42 Z1732 42),Z2662,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z824,(R Z1762 u106 106),Z2675⟩,⟨⟨Z187,Z3941,Z187,Z187⟩,(R u85 Z1062 85),(R u101 Z1940 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z486,Z4047,Z486,Z486⟩,(R u121 Z1271 121),(R u42 Z2235 42),Z3317⟩,⟨⟨Z694,(R Z4167 u62 62),Z694,Z694⟩,Z1543,Z2460,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,Z923,(R Z1817 u107 107),(R u120 Z2691 120)⟩,⟨⟨Z309,Z3963,Z309,Z309⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u121 Z3026 121)⟩,⟨⟨Z539,Z4085,Z539,Z539⟩,(R u91 Z1381 91),(R u37 Z2285 37),Z3390⟩,⟨Z748,Z1583,(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3897,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z970 91),Z1864,(R u120 Z2792 120)⟩,⟨⟨Z397,Z3987,Z397,Z397⟩,(R u85 Z1166 85),(R u120 Z2049 120),(R u121 Z3137 121)⟩,⟨⟨Z595,Z4107,Z595,Z595⟩,(R u28 Z1411 28),Z2371,Z3445⟩,⟨Z785,(R u28 Z1613 28),(R Z2592 u122 122),Z3716⟩⟩,⟨⟨⟨Z158,Z3920,Z158,Z158⟩,Z1018,(R u101 Z1901 101),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z443 65),Z4026,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1217 120),(R u43 Z2188 43),(R Z3233 u59 59)⟩,⟨⟨Z622,Z4145,Z622,Z622⟩,Z1511,Z2411,Z3512⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),Z2644,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z847 1) 21),Z1771,(R u120 Z2679 120)⟩,⟨⟨Z258,Z3947,Z258,Z258⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨Z497,Z4066,Z497,Z497⟩,(R u28 Z1291 28),Z2240,Z3322⟩,⟨Z719,Z1547,Z2468,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,Z927,Z1839,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,(R u85 Z1111 85),Z2016,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z546 91),Z4089,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R u91 Z1388 91) u92 92),(R u101 Z2313 101),Z3412⟩,⟨Z772,Z1587,Z2541,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z980 91),Z1868,Z2796⟩,⟨⟨Z404,Z4001,Z404,Z404⟩,(R u85 Z1170 85),Z2055,Z3204⟩,⟨⟨Z602,(R Z4112 u62 62),Z602,Z602⟩,(R u28 (R Z1415 u27 27) 28),(R u43 Z2383 43),Z3458⟩,⟨Z789,Z1634,Z2601,Z3722⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,Z1027,(R u37 Z1907 37),Z2850⟩,⟨⟨(R u42 Z463 42),Z4031,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u120 Z1223 120),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3257⟩,⟨⟨Z650,Z4149,Z650,Z650⟩,Z1527,Z2418,Z3524⟩,⟨Z810,Z1712,Z2649,Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z898,(R u43 Z1785 43),Z2683⟩,⟨⟨Z287,Z3953,Z287,Z287⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨⟨(R Z510 u106 106),Z4072,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1313 u58 58),Z2268,Z3327⟩,⟨Z724,Z1557,Z2476,Z3635⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,(R Z933 u81 81),Z1845,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1131 21),Z2026,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z565,Z4097,Z565,Z565⟩,(R (R u91 Z1392 91) u92 92),(R u42 Z2336 42),Z3427⟩,⟨Z777,(R u91 Z1592 91),(R Z2567 u58 58),Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3909,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 Z991 28),(R u37 Z1879 37),Z2806⟩,⟨⟨(R u1 Z411 1),(R Z4013 u62 62),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1193,(R (R Z2112 u106 106) u107 107),(R Z3209 u122 122)⟩,⟨⟨(R Z612 u92 92),Z4135,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1481 85),(R u43 Z2389 43),Z3471⟩,⟨Z793,(R (R Z1654 u92 92) u128 128),(R Z2618 u59 59),Z3742⟩⟩,⟨⟨⟨Z177,Z3932,Z177,Z177⟩,(R Z1037 u92 92),(R u37 Z1914 37),(R u120 Z2889 120)⟩,⟨⟨(R u42 Z472 42),Z4036,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u120 Z1228 120),(R u43 (R u42 Z2225 42) 43),(R Z3261 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4156,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1533,(R Z2430 u107 107),Z3560⟩,⟨Z814,(R u42 Z1727 42),Z2656,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,Z1801,Z2687⟩,⟨⟨(R Z298 u69 69),Z3958,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1102,(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨(R u43 Z521 43),(R Z4077 u62 62),(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2272 u106 106) u107 107),Z3339⟩,⟨Z741,Z1573,(R Z2485 u128 128),Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z957 u27 27),Z1851,Z2753⟩,⟨⟨Z371,(R Z3979 u62 62),Z371,Z371⟩,(R u21 Z1145 21),Z2042,Z3105⟩,⟨⟨(R u28 Z577 28),Z4101,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u28 Z1407 28),(R Z2353 u62 62),Z3433⟩,⟨Z781,(R u91 Z1598 91),Z2586,Z3710⟩⟩,⟨⟨⟨Z146,(R Z3916 u62 62),Z146,Z146⟩,(R u28 Z1003 28),(R u101 Z1892 101),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1205 u56 56),(R u42 (R Z2139 u41 41) 42),Z3219⟩,⟨⟨(R Z616 u92 92),Z4140,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u85 Z1488 85),(R u43 Z2399 43),Z3501⟩,⟨Z797,Z1659,Z2630,Z3756⟩⟩,⟨⟨⟨Z183,Z3937,Z183,Z183⟩,(R Z1041 u92 92),(R u101 Z1936 101),(R u120 Z2901 120)⟩,⟨⟨(R u42 Z477 42),Z4042,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u57 Z1245 57),(R u43 Z2229 43),Z3271⟩,⟨⟨Z681,Z4160,Z681,Z681⟩,Z1539,Z2456,Z3570⟩,⟨Z820,Z1735,Z2663,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,Z827,(R Z1763 u106 106),Z2676⟩,⟨⟨Z189,Z3943,Z189,Z189⟩,(R u85 Z1064 85),Z1958,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z488,(R Z4048 u62 62),Z488,Z488⟩,(R u121 (R u91 Z1274 91) 121),(R u42 Z2236 42),Z3318⟩,⟨Z697,Z1544,Z2461,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,Z1818,(R u120 Z2692 120)⟩,⟨⟨(R Z323 u5 5),Z3964,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨⟨(R u91 Z541 91),Z4086,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1384 91),(R u37 Z2291 37),Z3395⟩,⟨Z749,(R u91 Z1584 91),Z2511,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3898,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z971 91),Z1865,(R u120 Z2793 120)⟩,⟨⟨Z400,Z3990,Z400,Z400⟩,(R u85 Z1167 85),(R u120 Z2051 120),(R u121 Z3138 121)⟩,⟨⟨Z596,Z4108,Z596,Z596⟩,(R u28 Z1412 28),Z2375,Z3449⟩,⟨Z786,(R u28 Z1619 28),(R Z2593 u122 122),Z3718⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,Z1019,(R u101 (R Z1904 u69 69) 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z447 65),Z4027,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1219,(R (R u43 (R Z2191 u41 41) 43) u59 59),(R Z3234 u59 59)⟩,⟨⟨(R Z643 u5 5),(R Z4146 u62 62),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1512,Z2412,Z3515⟩,⟨Z807,(R u101 (R u65 Z1698 65) 101),Z2645,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z849 1) 21),(R u43 Z1773 43),(R u120 Z2680 120)⟩,⟨⟨Z261,Z3948,Z261,Z261⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1962 37),(R u57 Z2927 57)⟩,⟨⟨Z499,Z4067,Z499,Z499⟩,Z1296,Z2242,Z3323⟩,⟨Z720,Z1550,Z2470,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,Z929,Z1842,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z343,Z3969,Z343,Z343⟩,(R u85 Z1112 85),Z2018,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4090,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R u91 Z1389 91) u92 92),(R u101 Z2316 101),Z3422⟩,⟨Z773,Z1588,(R Z2562 u58 58),Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3904,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z982 91),Z1869,Z2797⟩,⟨⟨Z405,Z4003,Z405,Z405⟩,(R u85 Z1171 85),(R u120 Z2056 120),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z604,Z4113,Z604,Z604⟩,(R u21 Z1461 21),Z2385,Z3460⟩,⟨Z790,Z1640,Z2613,Z3724⟩⟩,⟨⟨⟨Z172,Z3927,Z172,Z172⟩,Z1028,(R u37 Z1910 37),Z2858⟩,⟨⟨Z465,(R Z4032 u62 62),Z465,Z465⟩,Z1225,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R Z3258 u128 128)⟩,⟨⟨Z657,Z4151,Z657,Z657⟩,Z1529,Z2424,Z3527⟩,⟨Z811,(R u42 Z1723 42),Z2650,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z899,Z1788,(R u120 Z2684 120)⟩,⟨⟨Z291,Z3954,Z291,Z291⟩,(R u21 Z1081 21),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,Z1331,Z2269,Z3328⟩,⟨Z730,Z1562,Z2479,Z3637⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R Z934 u81 81),Z1846,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z353,Z3975,Z353,Z353⟩,(R u21 Z1133 21),Z2029,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z566,Z4098,Z566,Z566⟩,(R u91 Z1393 91),(R u42 Z2340 42),Z3428⟩,⟨Z778,Z1595,Z2571,Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3910,(R u65 Z130 65),(R u65 Z130 65)⟩,Z992,(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨(R u1 Z417 1),Z4015,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1194,(R u42 Z2128 42),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z613,Z4136,Z613,Z613⟩,(R u85 Z1482 85),Z2392,Z3475⟩,⟨Z794,(R (R Z1655 u92 92) u128 128),(R Z2619 u59 59),Z3746⟩⟩,⟨⟨⟨Z178,Z3933,Z178,Z178⟩,Z1038,(R u101 Z1932 101),(R u120 Z2892 120)⟩,⟨⟨(R u42 Z474 42),Z4037,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1229,(R u43 (R u42 Z2226 42) 43),(R Z3262 u128 128)⟩,⟨⟨(R Z670 u69 69),Z4157,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1536,(R Z2434 u107 107),Z3563⟩,⟨Z815,Z1728,Z2657,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3839,(R u1 Z44 1),(R u1 Z44 1)⟩,Z920,(R Z1812 u107 107),Z2688⟩,⟨⟨Z300,(R Z3959 u62 62),Z300,Z300⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨⟨(R u43 Z525 43),Z4078,(R u43 Z525 43),(R u43 Z525 43)⟩,(R Z1339 u122 122),(R (R Z2273 u106 106) u107 107),Z3341⟩,⟨Z745,(R Z1574 u27 27),(R Z2486 u128 128),Z3652⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z967 91),Z1853,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z374,Z3980,Z374,Z374⟩,(R u85 Z1156 85),(R u120 Z2043 120),(R u57 Z3117 57)⟩,⟨⟨Z587,Z4102,Z587,Z587⟩,(R u28 Z1408 28),Z2358,Z3436⟩,⟨Z782,Z1603,(R Z2588 u122 122),Z3712⟩⟩,⟨⟨⟨Z148,Z3917,Z148,Z148⟩,(R u28 Z1006 28),(R u101 Z1895 101),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z437 65),Z4021,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3220⟩,⟨⟨(R Z617 u92 92),Z4141,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1496,(R u43 Z2400 43),Z3505⟩,⟨Z798,(R u37 (R u1 Z1666 1) 37),Z2632,Z3758⟩⟩,⟨⟨⟨Z184,(R Z3938 u62 62),Z184,Z184⟩,(R u21 Z1044 21),(R u101 Z1937 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u42 Z478 42),Z4043,(R u42 Z478 42),(R u42 Z478 42)⟩,(R Z1256 u27 27),(R u43 Z2231 43),Z3274⟩,⟨⟨Z684,Z4161,Z684,Z684⟩,Z1540,Z2457,Z3582⟩,⟨Z821,Z1750,Z2667,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z836 1) 21),Z1765,Z2677⟩,⟨⟨Z190,Z3944,Z190,Z190⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z491,Z4049,Z491,Z491⟩,(R u121 (R u91 Z1277 91) 121),(R u42 Z2237 42),Z3319⟩,⟨Z710,Z1545,Z2462,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,Z1819,Z2693⟩,⟨⟨Z331,Z3966,Z331,Z331⟩,(R u85 Z1109 85),Z2009,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z543,Z4087,Z543,Z543⟩,(R u91 Z1386 91),(R Z2299 u41 41),Z3399⟩,⟨Z751,(R u91 Z1585 91),(R u121 Z2516 121),Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3900,(R u65 Z116 65),(R u65 Z116 65)⟩,Z972,Z1866,(R u120 Z2794 120)⟩,⟨⟨Z401,Z3993,Z401,Z401⟩,(R u85 Z1168 85),(R u120 Z2053 120),(R u121 Z3143 121)⟩,⟨⟨Z598,Z4109,Z598,Z598⟩,(R u28 Z1413 28),(R Z2377 u106 106),Z3451⟩,⟨Z787,(R u28 Z1625 28),Z2594,Z3719⟩⟩,⟨⟨⟨Z160,Z3923,Z160,Z160⟩,Z1021,Z1905,(R u120 Z2842 120)⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,(R u120 Z1221 120),(R u43 (R Z2192 u41 41) 43),(R Z3236 u59 59)⟩,⟨⟨Z645,Z4147,Z645,Z645⟩,Z1514,Z2416,Z3519⟩,⟨Z808,(R u101 (R u65 Z1703 65) 101),Z2646,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R u43 Z1774 43),Z2681⟩,⟨⟨Z262,Z3949,Z262,Z262⟩,Z1076,(R u37 Z1969 37),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z502,Z4070,Z502,Z502⟩,(R u28 Z1300 28),Z2266,Z3325⟩,⟨Z722,Z1551,Z2472,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z930 u81 81),Z1843,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z348 u69 69),Z3972,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1129,Z2022,Z3052⟩,⟨⟨(R u91 Z555 91),Z4092,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R u91 Z1390 91) u92 92),Z2329,Z3424⟩,⟨Z775,Z1589,(R Z2563 u58 58),Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3905,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z985 u81 81),Z1870,Z2799⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,Z1182,(R u120 Z2057 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z606,Z4133,Z606,Z606⟩,(R u85 Z1475 85),(R u43 Z2387 43),Z3463⟩,⟨Z791,Z1646,(R Z2615 u59 59),Z3733⟩⟩,⟨⟨⟨Z175,Z3928,Z175,Z175⟩,Z1031,(R u37 Z1911 37),(R u120 Z2886 120)⟩,⟨⟨(R u42 Z466 42),Z4033,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u120 Z1226 120),Z2223,(R Z3259 u128 128)⟩,⟨⟨(R Z666 u69 69),(R Z4152 u62 62),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1530,Z2428,Z3534⟩,⟨Z812,Z1724,Z2651,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,Z1797,(R u120 Z2685 120)⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1082 21),(R u37 Z1974 37),(R u121 Z2938 121)⟩,⟨⟨(R u43 Z516 43),Z4074,(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2270 u106 106) u107 107),Z3331⟩,⟨Z736,Z1563,(R Z2482 u128 128),Z3644⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,Z936,Z1848,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z360,Z3976,Z360,Z360⟩,(R u21 Z1142 21),(R Z2034 u56 56),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u28 Z568 28),(R Z4099 u62 62),(R u28 Z568 28),(R u28 Z568 28)⟩,(R u28 Z1405 28),(R u42 Z2342 42),Z3430⟩,⟨Z779,(R u91 Z1596 91),Z2574,Z3707⟩⟩,⟨⟨⟨Z139,Z3913,Z139,Z139⟩,(R u28 Z994 28),(R u101 Z1889 101),Z2824⟩,⟨⟨(R u1 Z420 1),Z4017,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1196,(R u42 Z2135 42),Z3211⟩,⟨⟨(R Z614 u92 92),Z4138,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1484 85),(R u43 Z2394 43),Z3495⟩,⟨Z795,(R (R Z1657 u92 92) u128 128),Z2624,Z3749⟩⟩,⟨⟨⟨Z181,Z3934,Z181,Z181⟩,(R Z1039 u92 92),(R u101 Z1933 101),(R u120 Z2897 120)⟩,⟨⟨(R u42 Z475 42),Z4038,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1235,(R u43 (R u42 Z2227 42) 43),Z3263⟩,⟨⟨Z671,(R Z4158 u62 62),Z671,Z671⟩,Z1537,Z2435,Z3564⟩,⟨Z816,(R u42 Z1729 42),Z2661,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,(R Z1813 u107 107),Z2689⟩,⟨⟨Z305,Z3960,Z305,Z305⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨(R u43 Z530 43),Z4079,(R u43 Z530 43),(R u43 Z530 43)⟩,(R (R Z1340 u92 92) u122 122),Z2276,Z3352⟩,⟨Z746,(R u91 Z1580 91),(R Z2487 u128 128),Z3653⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3889,(R u1 Z100 1),(R u1 Z100 1)⟩,Z968,Z1857,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z376,Z3981,Z376,Z376⟩,(R u85 Z1157 85),(R u120 Z2045 120),(R u57 Z3118 57)⟩,⟨⟨Z592,Z4105,Z592,Z592⟩,(R u28 Z1409 28),Z2365,Z3439⟩,⟨Z783,Z1606,(R Z2589 u122 122),Z3713⟩⟩,⟨⟨⟨Z152,Z3918,Z152,Z152⟩,Z1012,(R u101 Z1896 101),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z440 65),Z4022,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1215 120),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3226⟩,⟨⟨Z619,Z4142,Z619,Z619⟩,Z1500,(R u43 Z2401 43),Z3506⟩,⟨Z803,(R u37 (R u1 Z1672 1) 37),Z2641,Z3759⟩⟩,⟨⟨⟨Z185,Z3939,Z185,Z185⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u42 Z479 42),Z4044,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u121 (R u91 Z1265 91) 121),(R u43 Z2232 43),Z3283⟩,⟨⟨Z692,(R Z4165 u62 62),Z692,Z692⟩,Z1541,Z2458,Z3585⟩,⟨Z822,Z1754,(R Z2672 u56 56),Z3791⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
