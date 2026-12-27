import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2728003 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11363716796102272647188) (lf 15638257833) (lf 139650862661696)) (node (lf 29139004497941) (lf 1564735) (lf 17114783927) (lf 29139004497941)) (node (lf 88521357615255) (lf 1794255) (lf 3359007) (lf 88521357615255)) (node (lf 10920940888539839889416) (lf 16980386011) (lf 3375461) (lf 10920940888539839889416))) (node (node (lf 4764803079) (lf 9076653869361651925158) (lf 140203773255855) (lf 4764803079)) (node (lf 1237015) (lf 140200686117039) (lf 2089087) (lf 1237015)) (node (lf 106113677910169) (lf 14966989007) (lf 3260721) (lf 106113677910169)) (node (lf 3288702989) (lf 69825364418591) (lf 3482023) (lf 3288702989))) (node (node (lf 9740061023700435124228) (lf 106115288604825) (lf 2056439) (lf 9740061023700435124228)) (node (lf 118209782145171) (lf 869299194305118368) (lf 8120967233) (lf 118209782145171)) (node (lf 55528894275589) (lf 1728595) (lf 3350935) (lf 55528894275589)) (node (lf 7449485359) (lf 1843297) (lf 85771570872336) (lf 7449485359))) (node (node (lf 113810124955783) (lf 33538661785629) (lf 2023543) (lf 113810124955783)) (node (lf 50031738740763) (lf 15503843527) (lf 3244301) (lf 50031738740763)) (node (lf 56627600613383) (lf 103367511405016791359471638) (lf 3359063) (lf 56627600613383)) (node (lf 864788446778294416) (lf 128108474179749) (lf 126454441230366) (lf 864788446778294416)))) (node (node (node (lf 9798992004) (lf 846777897163571364) (lf 1941613) (lf 1835104)) (node (lf 99516071190675) (lf 69823216705591) (lf 13872496543863466164312) (lf 99516071190675)) (node (lf 18144022470681) (lf 5436448781) (lf 3309863) (lf 18144022470681)) (node (lf 8560118009301034123400) (lf 2072801) (lf 3359079) (lf 8560118009301034123400))) (node (node (lf 11208302727) (lf 106115288719541) (lf 958547) (lf 11208302727)) (node (lf 30238650343447) (lf 140200551833775) (lf 1148555360443547838) (lf 30238650343447)) (node (lf 106113677893777) (lf 16040845519) (lf 3473717) (lf 106113677893777)) (node (lf 7315234829) (lf 123710025195679) (lf 3252619) (lf 7315234829))) (node (node (lf 11342520455) (lf 7084382990303170461848) (lf 2056403) (lf 11342520455)) (node (lf 7895918115861830975622) (lf 1613893) (lf 3227907) (lf 7895918115861830975622)) (node (lf 99517145063557) (lf 1761491) (lf 3195205) (lf 99517145063557)) (node (lf 12819226791) (lf 15101206689) (lf 92369177608216) (lf 12819226791))) (node (node (lf 7674638256168252850316) (lf 106115557187741) (lf 8523800679) (lf 7674638256168252850316)) (node (lf 981886983818403986) (lf 1035945575865442438) (lf 3326223) (lf 981886983818403986)) (node (lf 96218610196615) (lf 999917328870719638) (lf 3539291) (lf 96218610196615)) (node (lf 3959873587) (lf 57731273252903) (lf 1376296) (lf 3959873587)))) (node (node (node (lf 4630618117) (lf 846777897163456660) (lf 139104127590573) (lf 2031736)) (node (lf 10537345173) (lf 96114251527134608856825886) (lf 16712007864) (lf 10537345173)) (node (lf 53328528793617) (lf 1941709) (lf 3522857) (lf 53328528793617)) (node (lf 483375) (lf 2072781) (lf 3178861) (lf 483375))) (node (node (lf 13355901063) (lf 106115288719513) (lf 974931) (lf 13355901063)) (node (lf 47832446984211) (lf 1581121) (lf 8523849825) (lf 47832446984211)) (node (lf 123708011454609) (lf 1712209) (lf 3408183) (lf 123708011454609)) (node (lf 15906218149) (lf 123710025097375) (lf 3449251) (lf 15906218149))) (node (node (lf 11342585993) (lf 94905178124558541550665754) (lf 1728691) (lf 11342585993)) (node (lf 13745439023113) (lf 1876165) (lf 3293443) (lf 13745439023113)) (node (lf 125906229436549) (lf 1728709) (lf 3211591) (lf 125906229436549)) (node (lf 26941189333009) (lf 15436906723) (lf 86871887822876) (lf 26941189333009))) (node (node (lf 10134659219) (lf 106115557138589) (lf 7986798647) (lf 10134659219)) (node (lf 10478020867438799912972) (lf 114362498449544) (lf 3408153) (lf 10478020867438799912972)) (node (lf 1035927981531660455) (lf 53332287348761) (lf 3318163) (lf 1035927981531660455)) (node (lf 12148170899) (lf 9076870068535266394310) (lf 117659958689846) (lf 12148170899)))) (node (node (node (lf 11074183301) (lf 11437512784544503578646) (lf 1957999) (lf 11074183301)) (node (lf 99516339626117) (lf 106115691372719) (lf 17114816699) (lf 99516339626117)) (node (lf 53328528777233) (lf 7449731143) (lf 3309867) (lf 53328528777233)) (node (lf 12483674284) (lf 53332690034719) (lf 3342701) (lf 12483674284))) (node (node (lf 22541666164743) (lf 106115288703129) (lf 811091) (lf 22541666164743)) (node (lf 118207768879251) (lf 106115691389089) (lf 8523620417) (lf 118207768879251)) (node (lf 55528357437477) (lf 15101206735) (lf 3440955) (lf 55528357437477)) (node (lf 1433647) (lf 140202699579599) (lf 3187075) (lf 1433647))) (node (node (lf 918820095555379332) (lf 33539064504349) (lf 8121131061) (lf 918820095555379332)) (node (lf 10330573015638421438472) (lf 56630687948871) (lf 3547567) (lf 10330573015638421438472)) (node (lf 1368103) (lf 1761367) (lf 3342667) (lf 1368103)) (node (lf 106114751783081) (lf 107598678076773038304280612) (lf 139648446742556) (lf 106114751783081))) (node (node (lf 7748434236364146507923) (lf 139100905971885) (lf 16712130775) (lf 7748434236364146507923)) (node (lf 86441664234464075638292494) (lf 647245) (lf 3244315) (lf 86441664234464075638292494)) (node (lf 22542605918217) (lf 6376087579) (lf 3440993) (lf 22542605918217)) (node (lf 1482805) (lf 66527500754985) (lf 139650191573046) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 11363716799950764670996) (lf 16712016101) (lf 126458199326806)) (node (lf 29138736029701) (lf 35738356244535) (lf 16577781975) (lf 29138736029701)) (node (lf 7010483411371519295630) (lf 14631420108) (lf 3522847) (lf 7010483411371519295630)) (node (lf 10920940892388331929608) (lf 15101288605) (lf 3391845) (lf 10920940892388331929608))) (node (node (lf 2617434119) (lf 9076653869361651925142) (lf 131407076245678) (lf 2617434119)) (node (lf 17044108140563) (lf 140200686117023) (lf 8523735103) (lf 17044108140563)) (node (lf 123705863954577) (lf 16040730831) (lf 3326257) (lf 123705863954577)) (node (lf 7315267629) (lf 105785658223678075989245982) (lf 3359091) (lf 7315267629))) (node (node (lf 9731907719) (lf 136902151184553) (lf 2023651) (lf 9731907719)) (node (lf 100615985488007) (lf 869299194305052832) (lf 3162371) (lf 100615985488007)) (node (lf 10773132750418941878276) (lf 6107619411) (lf 3375425) (lf 10773132750418941878276)) (node (lf 4228243495) (lf 6510338129) (lf 86871082516496) (lf 4228243495))) (node (node (lf 1187857) (lf 68723570810909) (lf 8121147495) (lf 1187857)) (node (lf 10404369013426366930962) (lf 13893165191) (lf 3162383) (lf 10404369013426366930962)) (node (lf 56628540137479) (lf 103367511432038939215052822) (lf 3490135) (lf 56628540137479)) (node (lf 1466419) (lf 1062977070778040516) (lf 1294366) (lf 1466419)))) (node (node (node (lf 1409359877) (lf 846777897163571348) (lf 68726792429645) (lf 1867876)) (node (lf 10268876947) (lf 69823216672815) (lf 16712122600) (lf 10268876947)) (node (lf 53328528793629) (lf 7315497029) (lf 3375401) (lf 53328528793629)) (node (lf 8560118009301034107016) (lf 1843357) (lf 3408231) (lf 8560118009301034107016))) (node (node (lf 13355786375) (lf 101717107974313) (lf 958515) (lf 13355786375)) (node (lf 47830836387863) (lf 140200551833759) (lf 1148555359906676926) (lf 47830836387863)) (node (lf 123708011454621) (lf 14966972559) (lf 3506485) (lf 123708011454621)) (node (lf 11879686309) (lf 123710025162959) (lf 3375481) (lf 11879686309))) (node (node (lf 9731907717) (lf 4228358203) (lf 2056371) (lf 9731907717)) (node (lf 7896026205551489900690) (lf 55530505150469) (lf 3252619) (lf 7896026205551489900690)) (node (lf 125906229469349) (lf 1794259) (lf 3227973) (lf 125906229469349)) (node (lf 16040583343) (lf 123709957996704) (lf 105563317338136) (lf 16040583343))) (node (node (lf 1543675923) (lf 139101174472891) (lf 8523800663) (lf 1543675923)) (node (lf 33537050976269) (lf 15637995717) (lf 3522833) (lf 33537050976269)) (node (lf 100616656707719) (lf 1108007568553951382) (lf 3211615) (lf 100616656707719)) (node (lf 3691405331) (lf 108203214782563847118798886) (lf 136350717116456) (lf 3691405331)))) (node (node (node (lf 2483200005) (lf 1499191) (lf 138554371768524) (lf 2064508)) (node (lf 99516071190661) (lf 106115691405495) (lf 8255135803) (lf 99516071190661)) (node (lf 18143888220177) (lf 1695823) (lf 3162411) (lf 18143888220177)) (node (lf 163831125229612) (lf 2072733) (lf 3195245) (lf 163831125229612))) (node (node (lf 13356032135) (lf 136902151184567) (lf 974899) (lf 13356032135)) (node (lf 47832447049751) (lf 4362592305) (lf 8523849793) (lf 47832447049751)) (node (lf 7084274890716363292816) (lf 53331750412305) (lf 3473719) (lf 7084274890716363292816)) (node (lf 15906349229) (lf 140202833862815) (lf 3473785) (lf 15906349229))) (node (node (lf 11342651529) (lf 12819341499) (lf 1126035161941164210) (lf 11342651529)) (node (lf 10330320810210796666888) (lf 1613957) (lf 3326211) (lf 10330320810210796666888)) (node (lf 810742502202318980) (lf 1728661) (lf 3162443) (lf 810742502202318980)) (node (lf 26941055115281) (lf 1876069) (lf 105563585773596) (lf 26941055115281))) (node (node (lf 12013707411) (lf 139101174472885) (lf 7986667575) (lf 12013707411)) (node (lf 88521223397525) (lf 127556637982856) (lf 3473689) (lf 88521223397525)) (node (lf 1035923583082487942) (lf 66526426882073) (lf 3342687) (lf 1035923583082487942)) (node (lf 12550856883) (lf 1908841) (lf 1490998) (lf 12550856883)))) (node (node (node (lf 13221798021) (lf 11437512780695877238806) (lf 1648386740299874350) (lf 13221798021)) (node (lf 12147990677) (lf 106115691372703) (lf 2072701) (lf 12147990677)) (node (lf 53328528744465) (lf 7449862223) (lf 3178801) (lf 53328528744465)) (node (lf 1417261) (lf 69825498701911) (lf 3244399) (lf 1417261))) (node (node (lf 22541129293829) (lf 136902151184565) (lf 811059) (lf 22541129293829)) (node (lf 100615582834823) (lf 106115691323553) (lf 8389599329) (lf 100615582834823)) (node (lf 55528894308389) (lf 15101206733) (lf 3244349) (lf 55528894308389)) (node (lf 3288719399) (lf 140202699579551) (lf 3219847) (lf 3288719399))) (node (node (lf 9961593105863934074886) (lf 35738221977645) (lf 8389566565) (lf 9961593105863934074886)) (node (lf 828750302635278484) (lf 56630687883271) (lf 3383707) (lf 828750302635278484)) (node (lf 30239724216359) (lf 48934106488855) (lf 3178833) (lf 30239724216359)) (node (lf 106114751766697) (lf 107598678058756990325784612) (lf 92369580261406) (lf 106114751766697))) (node (node (lf 1220629) (lf 7084401006900703232156) (lf 16712130743) (lf 1220629)) (node (lf 86441664369572614550798358) (lf 745549) (lf 3391773) (lf 86441664369572614550798358)) (node (lf 26940786663433) (lf 12765696389844703002650) (lf 3490145) (lf 26940786663433)) (node (lf 11363464594523139899412) (lf 66527500738601) (lf 1572928) (lf 11363464594523139899412))))) (node (node (node (node (lf 1204357) (lf 103916265447603) (lf 15638241449) (lf 1753174)) (node (lf 29139004465157) (lf 35738356211759) (lf 16577781943) (lf 29139004465157)) (node (lf 8191210140627843072142) (lf 5436448837) (lf 3309861) (lf 8191210140627843072142)) (node (lf 10920940892388331913224) (lf 2072795) (lf 3457381) (lf 10920940892388331913224))) (node (node (lf 4764917767) (lf 9076626847213796245654) (lf 974965) (lf 4764917767)) (node (lf 30238247673875) (lf 140200551866551) (lf 1148555360443678942) (lf 30238247673875)) (node (lf 123708011454623) (lf 14966972615) (lf 3375413) (lf 123708011454623)) (node (lf 7315234853) (lf 123710025195735) (lf 3391859) (lf 7315234853))) (node (node (lf 92919001325703) (lf 136902151184537) (lf 2023635) (lf 92919001325703)) (node (lf 118209782210711) (lf 869299194036617376) (lf 3187075) (lf 118209782210711)) (node (lf 99517413531813) (lf 5839151123) (lf 3547567) (lf 99517413531813)) (node (lf 7449600047) (lf 6510338081) (lf 1179664) (lf 7449600047))) (node (node (lf 44533509398543) (lf 95509714830349899919687724) (lf 8121147479) (lf 44533509398543)) (node (lf 10404369013426501148690) (lf 15503909063) (lf 3244303) (lf 10404369013426501148690)) (node (lf 10847144912193109417990) (lf 122609976533143) (lf 3359067) (lf 10847144912193109417990)) (node (lf 3691421747) (lf 1044961022799544484) (lf 138549069316126) (lf 3691421747)))) (node (node (node (lf 4630585349) (lf 828761849185206420) (lf 68726792429613) (lf 1884262)) (node (lf 99516339626131) (lf 69823216672799) (lf 16712122552) (lf 99516339626131)) (node (lf 35736342749209) (lf 1712333) (lf 3408169) (lf 35736342749209)) (node (lf 385069) (lf 16980385997) (lf 3457383) (lf 385069))) (node (node (lf 11208351879) (lf 136901614297269) (lf 1007735) (lf 11208351879)) (node (lf 30238247673863) (lf 140200551768223) (lf 1148553160883421374) (lf 30238247673863)) (node (lf 106113677861009) (lf 16040714383) (lf 3522869) (lf 106113677861009)) (node (lf 15906250925) (lf 140202833862871) (lf 3408249) (lf 15906250925))) (node (node (lf 10268778629) (lf 4094124083) (lf 1859795) (lf 10268778629)) (node (lf 7896026205551489900678) (lf 178125984538628) (lf 3260675) (lf 7896026205551489900678)) (node (lf 125905424130181) (lf 1728659) (lf 3293509) (lf 125905424130181)) (node (lf 16040452239) (lf 6913040483) (lf 1245208) (lf 16040452239))) (node (node (lf 1812111379) (lf 139100906021045) (lf 8523800631) (lf 1812111379)) (node (lf 10477894764999764770828) (lf 15637979273) (lf 3277077) (lf 10477894764999764770828)) (node (lf 127005875314855) (lf 1108007568553853078) (lf 3244383) (lf 127005875314855)) (node (lf 12282405043) (lf 108203214755541699262988326) (lf 1474612) (lf 12282405043)))) (node (node (node (lf 4630683653) (lf 11437260579116744491030) (lf 130307430383788) (lf 2080894)) (node (lf 10268876933) (lf 106115691405471) (lf 17114833147) (lf 10268876933)) (node (lf 35736342732825) (lf 7449747535) (lf 3244331) (lf 35736342732825)) (node (lf 1433773) (lf 1135030266031079580) (lf 3244397) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 136901614297241) (lf 1007715) (lf 7305658333200028598407)) (node (lf 47832446984199) (lf 11806208975238779502624) (lf 8523817057) (lf 47832446984199)) (node (lf 8264866511433774596240) (lf 53331750395921) (lf 3506487) (lf 8264866511433774596240)) (node (lf 15906218125) (lf 140202699612375) (lf 3506553) (lf 15906218125))) (node (node (lf 42333143965709) (lf 9224227824150620029082) (lf 8389599349) (lf 42333143965709)) (node (lf 10330573015638421454868) (lf 15369543813) (lf 3350935) (lf 10330573015638421454868)) (node (lf 1026915284316102788) (lf 1613973) (lf 3195211) (lf 1026915284316102788)) (node (lf 35737416572945) (lf 59930162274341) (lf 1277980) (lf 35737416572945))) (node (node (lf 10403111059) (lf 106115557073053) (lf 17114800375) (lf 10403111059)) (node (lf 34636696870935) (lf 127557309087880) (lf 3490073) (lf 34636696870935)) (node (lf 1384489) (lf 66526963769369) (lf 3375457) (lf 1384489)) (node (lf 12282388627) (lf 66527500755045) (lf 136351656640566) (lf 12282388627)))) (node (node (node (lf 1105927) (lf 11437512784544503480342) (lf 140203773452495) (lf 1105927)) (node (lf 12147925125) (lf 140200686117047) (lf 8389615725) (lf 12147925125)) (node (lf 53330676293657) (lf 6375989263) (lf 3211569) (lf 53330676293657)) (node (lf 3288703013) (lf 53332690001951) (lf 3285391) (lf 3288703013))) (node (node (lf 22541666164741) (lf 136901614280873) (lf 679987) (lf 22541666164741)) (node (lf 118207768879239) (lf 106115557105825) (lf 8389599297) (lf 118207768879239)) (node (lf 55528088969221) (lf 15101206673) (lf 3244351) (lf 55528088969221)) (node (lf 4228259887) (lf 140202699514015) (lf 3416479) (lf 4228259887))) (node (node (lf 9961593105864873598982) (lf 35738221977629) (lf 8389566517) (lf 9961593105864873598982)) (node (lf 828750302635278472) (lf 1468220762757849094) (lf 3178761) (lf 828750302635278472)) (node (lf 30239321546759) (lf 103366625961301253300994070) (lf 3211601) (lf 30239321546759)) (node (lf 106114751733905) (lf 107598678076773038304034852) (lf 100066161770526) (lf 106114751733905))) (node (node (lf 15944596496403) (lf 9298023808194401697948) (lf 17114783975) (lf 15944596496403)) (node (lf 86441664369572614550798350) (lf 745551) (lf 3490077) (lf 86441664369572614550798350)) (node (lf 26940786647049) (lf 1827035) (lf 3514795) (lf 26940786647049)) (node (lf 11363716799950764785700) (lf 15638257893) (lf 136352327729216) (lf 11363716799950764785700))))) (node (node (node (node (lf 1204359) (lf 101716973740181) (lf 16712016041) (lf 136353804124246)) (node (lf 10182836931262867980292) (lf 35738356211743) (lf 16577650871) (lf 10182836931262867980292)) (node (lf 1318945) (lf 7315529805) (lf 3162407) (lf 1318945)) (node (lf 6789194545579406164104) (lf 1843405) (lf 3539301) (lf 6789194545579406164104))) (node (node (lf 10134560903) (lf 9076653869361651826838) (lf 958563) (lf 10134560903)) (node (lf 17044108140551) (lf 140200551866527) (lf 1148555360443678910) (lf 17044108140551)) (node (lf 106113677893785) (lf 16040714439) (lf 3391797) (lf 106113677893785)) (node (lf 7315365933) (lf 140202833862875) (lf 3539315) (lf 7315365933))) (node (node (lf 10268778631) (lf 136901614182553) (lf 2023603) (lf 10268778631)) (node (lf 118209782145159) (lf 869298094524989600) (lf 3195139) (lf 118209782145159)) (node (lf 125905692598437) (lf 6107586579) (lf 3178821) (lf 125905692598437)) (node (lf 16040468655) (lf 12986944728738332016672) (lf 86871619387416) (lf 16040468655))) (node (node (lf 82209907356971112272592904) (lf 106115557187765) (lf 8121147447) (lf 82209907356971112272592904)) (node (lf 981886983952629915) (lf 118211393151111) (lf 3260687) (lf 981886983952629915)) (node (lf 100617059377319) (lf 1108007568553951430) (lf 3391835) (lf 100617059377319)) (node (lf 3557187603) (lf 1892455) (lf 105564391079976) (lf 3557187603)))) (node (node (node (lf 1409392645) (lf 846776247694688404) (lf 1639378441399271468) (lf 139653412798566)) (node (lf 12147925139) (lf 96114251527134608856891438) (lf 136905708339384) (lf 12147925139)) (node (lf 53328528793625) (lf 15906513101) (lf 3457321) (lf 53328528793625)) (node (lf 483373) (lf 15101173917) (lf 3539303) (lf 483373))) (node (node (lf 11208417415) (lf 106115288719529) (lf 974947) (lf 11208417415)) (node (lf 47832447000599) (lf 7084410014100092207262) (lf 8523849849) (lf 47832447000599)) (node (lf 123708011454617) (lf 8781650092566125265038) (lf 3359031) (lf 123708011454617)) (node (lf 12684992677) (lf 140202833862863) (lf 3424633) (lf 12684992677))) (node (node (lf 11342520453) (lf 4228341787) (lf 1859763) (lf 11342520453)) (node (lf 1253401) (lf 1679557) (lf 3285391) (lf 1253401)) (node (lf 125906229502117) (lf 14698602707) (lf 3342661) (lf 125906229502117)) (node (lf 1450033) (lf 15504023779) (lf 136349643374616) (lf 1450033))) (node (node (lf 5570207763) (lf 106115557138605) (lf 7986798679) (lf 5570207763)) (node (lf 10478020867438799962124) (lf 127557309087940) (lf 3375385) (lf 10478020867438799962124)) (node (lf 100617059360903) (lf 66526963769431) (lf 3277151) (lf 100617059360903)) (node (lf 12550840499) (lf 108203214782563847118569510) (lf 105565330604086) (lf 12550840499)))) (node (node (node (lf 4630814725) (lf 11437512784544503578662) (lf 138554371571884) (lf 139654889193596)) (node (lf 12147957909) (lf 140200686117051) (lf 17114816731) (lf 12147957909)) (node (lf 53328528777241) (lf 5436465167) (lf 3260715) (lf 53328528777241)) (node (lf 1532077) (lf 1826911) (lf 3309933) (lf 1532077))) (node (node (lf 1122313) (lf 106115288703145) (lf 1007667) (lf 1122313)) (node (lf 100615582834835) (lf 106115691421873) (lf 8523817025) (lf 100615582834835)) (node (lf 1351717) (lf 1513254010252525584) (lf 3522871) (lf 1351717)) (node (lf 8707709976289488437388) (lf 140202699612319) (lf 3539321) (lf 8707709976289488437388))) (node (node (lf 9887797121270329483268) (lf 1548349) (lf 8121131109) (lf 9887797121270329483268)) (node (lf 10330573015638421454856) (lf 1630279) (lf 3514795) (lf 10330573015638421454856)) (node (lf 1026919682362613892) (lf 14094467220) (lf 3244363) (lf 1026919682362613892)) (node (lf 11215908654132681342992) (lf 107598678076773038304280644) (lf 138548935098396) (lf 11215908654132681342992))) (node (node (lf 14161207443) (lf 139101174472877) (lf 16712130791) (lf 14161207443)) (node (lf 52228882882575) (lf 127557309071496) (lf 3522841) (lf 52228882882575)) (node (lf 26940786663461) (lf 8255168603) (lf 3408225) (lf 26940786663461)) (node (lf 837769598330101906) (lf 57731273498665) (lf 138550679928886) (lf 837769598330101906)))) (node (node (node (lf 2617319431) (lf 7010591510958326464662) (lf 140203773452463) (lf 2617319431)) (node (lf 6641530511650192507012) (lf 106115691307167) (lf 139105000063164) (lf 6641530511650192507012)) (node (lf 106113677910173) (lf 14027448519) (lf 3244337) (lf 106113677910173)) (node (lf 4094042157) (lf 53332689936415) (lf 3342703) (lf 4094042157))) (node (node (lf 22541666230281) (lf 136901614280857) (lf 111830139851395718072385586) (lf 22541666230281)) (node (lf 100615985488019) (lf 869299194305118384) (lf 8389402689) (lf 100615985488019)) (node (lf 55528894341157) (lf 1008921229322190992) (lf 3277119) (lf 55528894341157)) (node (lf 3288719375) (lf 8265145767599913156766) (lf 3383707) (lf 3288719375))) (node (node (lf 113809185431687) (lf 68723839311901) (lf 7852564533) (lf 113809185431687)) (node (lf 828750302635262088) (lf 14430101703) (lf 3178765) (lf 828750302635262088)) (node (lf 56628540153895) (lf 103367511432038939215151126) (lf 3244369) (lf 56628540153895)) (node (lf 864788446912512144) (lf 130307766132901) (lf 105563719991326) (lf 864788446912512144))) (node (node (lf 15944596496389) (lf 9298023808193998979228) (lf 17114783959) (lf 15944596496389)) (node (lf 86441664369572614550765582) (lf 181425459019852) (lf 3522845) (lf 86441664369572614550765582)) (node (lf 10920940892388331929636) (lf 1843419) (lf 3539297) (lf 10920940892388331929636)) (node (lf 11363716799950764785684) (lf 16712016103) (lf 138551351017536) (lf 11363716799950764785684))))))
set_option maxRecDepth 65536 in
private def p2728003 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87e10f8447044d 0x842113c1ed0445 0x66204cc0990292 0x160a30cc2970542) (w 0x10c41ae45838b7a 0xe741b8835d86c6 0x11fc1dc836686c7 0x15862df85608c37)) (q (w 0x13bc30ec5bf0a5d 0x111422484a48c3f 0xd7c2b084ee8c43 0x10cc21e835e8c47) (w 0x2cc0f282188c4b 0xda4222836c8c4f 0xd5a1b4c3ab05be 0x7fa1b6c09d05a6))) (q (q (w 0x2ac1b146298102 0x17f412385e686c7 0xa5414f81988bcf 0xa7e2de84fa852b) (w 0x185227dc2450bcd 0x15522fec48d08ea 0x9042f545558b76 0x10fa27dc5e709f6)) (q (w 0x12422d1c4db0b46 0x10141f145e7880e 0x15ee2be857a8bd7 0x17242e582430b9d) (w 0x125424f44fb89f6 0x133e26784e68b93 0x66211ec23d0bcd 0x76c0cc44e7828a)))) (q (q (q (w 0x173e29782168b97 0x7ee101842b03f5 0x17b2101c4d709f9 0x11e424644d7812e) (w 0x18ae23d848c89fb 0x123a316c1f10415 0x16f42d6462f880e 0x120411146318a4e)) (q (w 0x51430c82be8c67 0x16f4293463584e6 0x18e62be852a8c6f 0x122a152c2a50331) (w 0x16c42d7463b88ea 0x16c62df85888b5f 0x18f622284510449 0x123228cc5190325))) (q (q (w 0x2dc004463f88ea 0x19061b7835c816f 0xf92321c4770915 0x1254252464585a2) (w 0x19262d484c88c8f 0x105a325c0010a2a 0x19361f183e50362 0x662327c1b10315)) (q (w 0x155a136c26d04f2 0x9e617f80010c92 0x85a324c1e503f9 0x1354269465183ca) (w 0x13560f8807889a7 0x14d42b1c57d0ac5 0x236046862c8ca7 0x662316c13b02fd))))) (q (q (q (q (w 0x11cc313465583e6 0x195e24c81988c4f 0x1852329c6530435 0x136427b46598962) (w 0x132c264800089ef 0x132e26d85ce8993 0x3522e7c03f01ad 0x7b4104465b8142)) (q (w 0x144626c85108cbb 0x14b229bc4d90a6d 0x192c0c944d989b2 0x145628a81928a5b) (w 0x6622abc55705fd 0x814229464b84ce 0x149c2de84f0840b 0x197e2c1850c8a4f))) (q (q (w 0x83a0d7c1af0415 0x45c2e941e383c6 0x130c0004661823a 0x168428744c3898a) (w 0x143e24a84a6898b 0x85610e84330429 0x185210ec0ab0bb9 0xb541f245dd8972)) (q (w 0x136c297821a85ab 0x13d431c81fe89b7 0x16fc285452f884a 0x198e1a4836a8c73) (w 0xe8c17f85550ad5 0x199602980de8aab 0x8fc2474667848e 0x192e137864a8cd3)))) (q (q (q (w 0x9f613e819704fd 0x111c24f83df0411 0x9fe248848d0882 0x1600280030191) (w 0xe961a783a506cd 0x121c14e83ad0951 0x9a413a819887bf 0x9d61d984a884d3)) (q (w 0x8222a4c5bb0a91 0x19ae0cb81ef02aa 0x123a336c43907d9 0x7240b9466f87fe) (w 0x5ce228863d0446 0xb14163829904d1 0x16362d0858c8393 0x16122c4c6390b11))) (q (q (w 0x19b41b045858b42 0x120414e822086c3 0x18e616483da8b43 0x231ec09706ad) (w 0xfec30544d389a6 0x17cc05985e28cdb 0xa9615482a48ce3 0x89a154c3cd07d5)) (q (w 0x6bc1064673890a 0x19d60ea85c4835f 0xfb233bc2a5044d 0x120433b4679879a) (w 0xa7424082268cef 0xd5c1688154844f 0x1c065467b841a 0x9ac0cc4007819a)))))) (q (q (q (q (q (w 0x71c28740cb84ee 0x151428140cd8196 0x12de25b8614838f 0x12a225ec4bd0c25) (w 0x140e32b8199054e 0x12ae25584410959 0x89a256c4790915 0x11dc33742278452)) (q (w 0x5ce22281728cdf 0x2268c4d10001 0x133400044c7898e 0x133628981928003) (w 0x9420c9c5170325 0x154c17f42518a72 0xbfe2ac82fe8a27 0xdea28bc56506f5))) (q (q (w 0x15a41bd45398ace 0x154e2d2843e86f7 0x140221fc5a7087d 0x16fc28b45018b7e) (w 0x14e62de85388a2f 0x13d22a9c5bd0aa5 0x151427f44f58afa 0x13ae2a284ea89ff)) (q (w 0x141a271c5b909c5 0x16e426645078b72 0x144e2dc8512899b 0x131a2a2c5bb0b25) (w 0x16a42a544c78b76 0x14862ce85208a97 0x64a000c59d0001 0x15c42a641938b3a)))) (q (q (q (w 0x13462b884d08a9b 0x148a274c54109d1 0xadc06645238a82 0xade11b8634819b) (w 0x18ca2a0c63103fd 0x52410642a5854a 0x15661fa860c8293 0x32c06682a10589)) (q (w 0x159614c82c4819b 0x822066c0cd0581 0x159e33581ef0032 0x15a618881b10829) (w 0x1104223849f0412 0x15c624a84a88883 0x159e0f785670415 0x134a2bec15f0551))) (q (q (w 0x7ac10c4593815a 0xa6c111459d814a 0x121c0f68229018a 0x169e083865a8b4b) (w 0x19722d4c47f0ae1 0xed418145b98452 0xeec15185a88b77 0x600084ec8b7b)) (q (w 0xf5c1ec813d0599 0x1f406a44ed88ae 0x57c1f645bf814a 0xb8c1784631879a) (w 0x186e16f861a8c6b 0x86a32dc07d09a1 0x29c06b415d82ba 0x2a410c466b8072))))) (q (q (q (q (w 0x35c03f85928cfb 0x14fa2c9c0d90b7e 0xa4612582910326 0x9e233fc3cd02c9) (w 0x1ec06c4681814e 0x35c01181808d07 0x1a1628884f70072 0x1472343c2ab0b51)) (q (w 0xc1c0eb840f0a8a 0x164420746898346 0x68c183868b8a26 0x1a3e01e81808d1b) (w 0x15340eb82cd0376 0x103c2cc85970a46 0xf560d183d50616 0x148e0eb84cd0a35))) (q (q (w 0x156a348c01507b9 0x85a289c3370a26 0xf5c1ee843b02ee 0x16b42c185b70a6e) (w 0x120c17283668ab7 0x1a560d1840e8d27 0x1a5e16684d30a9d 0x8a41054699802a)) (q (w 0xe4c2ec469b83da 0x17242cc85930bb3 0x164e1398409081e 0x198a34ec2ab0ae1) (w 0x86a062c487018a 0x13dc29b80d702f6 0x1a7e00a80d882f7 0x131c09e803d07ba)))) (q (q (q (w 0x78a350c0a5015a 0x160c1ec8553026e 0x31c06080088aa7 0xd2433180c186da) (w 0x1a063408554818f 0x1a8e0de81bb0429 0x198a000c001010d 0xf6a043c60f0906)) (q (w 0x1802307c1810cfe 0x178a33fc5df0776 0x941f645a58b4a 0x177c3438600804b) (w 0x1a1e2f985a50bfe 0x7060e081bb0551 0x16ca352c5a90c25 0xf3424483d90b0a))) (q (q (w 0x842353c45708c6 0x1aae11486a98c96 0xaa434a81770d4d 0x7041d1841b05f6) (w 0x115c24485ab0b62 0xb2c1ed42a988c6 0x15b42aa84c9027a 0x1a542ad45558746)) (q (w 0x2b421d85548adb 0x6ec2ce8215042e 0x15bc29081d7037a 0x160c2db85370746) (w 0x1a5435045218b5a 0x14740f4854502f6 0x155627b81d70a46 0x1a5427646a185f6))))))) (q (q (q (q (q (q (w 0x4f4269854f0b32 0xf641ea83da8d5b 0x2b421d86ad07ab 0x6ec2ce8215042e) (w 0x16dc2888537037a 0x119c24485ad0b06 0x148417d86a108ae 0x12242d685830b6e)) (q (w 0x15b2290c45708ce 0x36426986990b32 0x167427b817d027a 0x10ec1ea85b70a6e) (w 0x6ec10a8217015a 0x148417c8555037a 0x16b429b85110b06 0x1a1c23384890b6e))) (q (q (w 0x1a7a290c39708ae 0xbec34b4555807a 0xbe434b456d8aaa 0x134c2b9856d0746) (w 0x10ec0bd80a50aaa 0x1a142c183d907ba 0x12242db85ad09ee 0x68c0ce868708ce)) (q (w 0x14861cb84570a42 0x36406b806b09a5 0xb322b6c17d027a 0x15b41ee85738aaa) (w 0x1a2c2ab82ff0a96 0x6e435585f28b3b 0x1ac264851f03ae 0x4f406c80d700f6)))) (q (q (q (w 0x175a342c13702fa 0x1a6a2ebc27304e2 0x17cc309868b84e6 0x183a34fc0d500f6) (w 0x131c283803d0596 0xb2e0eb851d0a36 0x7042f98227010d 0x1a7c05080a30596)) (q (w 0x16c4335859d0d0a 0x16ac27b85110b06 0x115c24485b70b5a 0xc0c17383668597) (w 0x23c1c883850012 0x1a2c10480190692 0x7b4114861304e6 0x552173c4610be6))) (q (q (w 0x9cc34582090032 0x17cc0f682290c26 0x17ec17382cb0336 0x5f41ea419b82ea) (w 0x5ec2c180d70876 0x16dc2d684f70a22 0x66c23380a90912 0xdd42908399073e)) (q (w 0x12d41cb83c508ae 0x920cdc4c10976 0xe5c34340238046 0x3c02e8066804b) (w 0x15ac2b784c7099e 0xa0435280868597 0x19c075825107ab 0x145402e82a903d2))))) (q (q (q (q (w 0x427285950b36 0x16bc0e983970992 0xb2c1d1837706f2 0x119c24485b709d6) (w 0x1662075c1d108ae 0x19c207805d09d2 0x4f400a800f07ba 0xb2c1d182fb01d6)) (q (w 0x16dc27581d103a6 0x119c24485ad0b06 0xa04352405d88ae 0x13242ca86950ab6) (w 0x19c34c8087001e 0xbe418d831d0afa 0x28405680a500ba 0x13ac2d880d701b2))) (q (q (w 0x12242db85ab09ee 0x115c0fc802508ce 0x1a02012c03f072e 0x19c007800100aa) (w 0x35c06c80f70146 0x16dc27b84eb0cd6 0x7e42fd82e70912 0x9401f839708ae)) (q (w 0x3e27b85b68003 0x2a402ac48901ae 0xe641cf800108ce 0xf0c0cd803f004a) (w 0x130422b8375078a 0x12a2000c4b50976 0x1254155847f0776 0x17fc2ef86010bde)))) (q (q (q (w 0x178c1dd85f8804b 0x9601286870b4a 0x179402ec3930ba1 0xa8c2ec861680cf) (w 0x19e2eb82c300ce 0x19c2ff83930cc1 0x19e0e78117020e 0x5f421d868907b1)) (q (w 0x14dc06b817b0d46 0xeec2f240eb89ee 0x5ee18282cc81ef 0xf740cdc3070d29) (w 0x134c2ca854f02f6 0xf40be81e98992 0x12242d6858304a3 0x154a154c45708ce))) (q (q (w 0x10f421d843704e6 0xb9e25d86128597 0x75c0de81e3042d 0x5dc09e84c90a3e) (w 0x1a620f1c137033a 0x6ec34483dd060a 0xb9c13981e30302 0x2b428885370bf6)) (q (w 0x16b42c180eb014a 0x36403d84c10976 0x119c24485b709ee 0x185a0f1c45706ea) (w 0xaa40f140f781ee 0x19c07580a5015a 0x16dc2d68583096a 0x130425d84670912)))))) (q (q (q (q (q (w 0x178a0f1c37508ae 0xf5a154c5a90546 0xaa40438593079a 0x12ec26085fb05ce) (w 0x2842d68583096a 0x29406c80ad0d32 0x12242db84f701ae 0xc761ba845708ce)) (q (w 0xbfc28a824f0a71 0x15b421a84390992 0xf742ad83d7027a 0xc7433f80f70b26) (w 0x36405680a50d32 0x744199833501ae 0xf1c0f1803f03a6 0x13dc2c1857b00ce))) (q (q (w 0x12242db85ad0b6a 0x115c1ba802508ce 0x9625a84bb0982 0x35406c80a304a1) (w 0x6740f440678cd6 0x115c264851f03ae 0x2b609e8690814b 0x10d418285170a25)) (q (w 0x5f418b83d907ba 0x1b405180d701f2 0x2b433580a500de 0x1be22b868900ce) (w 0x1664261856d0d1d 0x9b410740a58b22 0x2b60f686ab0bfe 0x3440c081370be6)))) (q (q (q (w 0x6fc07f806700f6 0x1bc0dc81bd0376 0x71c2c1857b078e 0x16ac2da84f70a22) (w 0xdd424485b70b5a 0x131a033c10f08ae 0x78e06b806f8146 0xc2c1ed817d027a)) (q (w 0x75c28e85450d2a 0x19ac2bb85830346 0x14720f4c57f09ee 0x4f40eb80d700de) (w 0x7a41ec819d02fa 0x13dc33585770b06 0x9cc2e4406f8afe 0x17dc2f785f903d3))) (q (q (w 0x5f406c807b015a 0x1a5418583db026e 0x160c2bf84f70812 0x1a0c05642518aee) (w 0xf6409b817d04db 0x3fc05180a504a2 0x6e40de81bb037e 0x160c0e3851100de)) (q (w 0x15fc27b866b0aee 0x29633581e280df 0x19720f1c54902f5 0x1472128c22904e6) (w 0x67409e81d703c6 0x78e34483d907ae 0x132217fc66b0ad9 0x140407f80a3014e))))) (q (q (q (q (w 0x166409e82ff09de 0xf426442ff8b2a 0x3fc0c080a3014e 0x13bc2798501098a) (w 0x153417f83db0ae6 0xc1c0cd85970b2a 0x944113861685ff 0x17fc1c985d284a3)) (q (w 0x9940788251063b 0x1ec270853b00ae 0x28c05380ad0992 0xa7c28080ff0142) (w 0xc1413684f109de 0xf5c09b817d027a 0x6ec0df82ff07b2 0x6e40c8818d037a))) (q (q (w 0x1bc1e381f903c6 0x14740eb40ad821e 0x4f413680a50372 0x29609b819d02fa) (w 0x3fc0cec31700b5 0x147c0eb818f051e 0xa3a0dcc53d09ca 0x146c29f81d7031e)) (q (w 0xc5c02d84e3099e 0x132403680fb01f2 0x35c06a803d0372 0xbec19b405b8cd6) (w 0x67407e406d85fa 0x344078806d01c6 0x6840cf8181051e 0x14240eb8165031e)))) (q (q (q (w 0x139427c851f0abe 0x28c26484d10a7a 0x894114831c81f7 0x60406c815900fe) (w 0x16c05080fb007a 0x16e33585f303da 0x38c078830900ad 0x14ec2af826500da)) (q (w 0x28c26484e109f2 0x3fc07e803d01a2 0x6f40dd81bf0302 0x29402d8191031a) (w 0x13fc33585f303f2 0x161c27b8511038e 0x43c03783c7015a 0x118421784630be6))) (q (q (w 0x16e22b837500ce 0x1422033c2510bf5 0x6042aa816509a2 0x17cc033813707b6) (w 0x284051842f08c6 0x16bc33580d70912 0x15e427b85110b06 0x1be22b857f0aee)) (q (w 0x29618883b90605 0x7b411282290bf5 0xbfc07a837a815b 0x10c41ec80e38d1a) (w 0x16cc244842d085e 0x143426285110b06 0x4dc05681590302 0x115c06b80a100ce)))))))) (q (q (q (q (q (q (q (w 0xa3a033c5f3090e 0x3e412781930a7e 0x151c0bd40ad81fe 0x29c07184c307ae) (w 0x5dc09e80ad0146 0xdec07084cc8147 0xf640cd868d0b22 0x10b421784310146)) (q (w 0x160c28085b50912 0x13c427784f509ee 0xf1c032833300ce 0x43c22b837500de) (w 0x16c0e881d3007e 0xf1c01f80ea80b7 0x13dc2c1857b01ae 0x12242db85ad0b6a))) (q (q (w 0x43c02d84670152 0x12ec25a8001004a 0x622b83750982 0x9623183cd0045) (w 0x60202dc4630cf1 0x430540658026 0x19e24380c68003 0x178c30a83bb0189)) (q (w 0x13cc262818280df 0x130425d85fe8147 0x2b6054821a814f 0x17ca062c4c10bf5) (w 0xaa42ec406780ce 0x2841ea40c78c26 0x13b421d821b042e 0x119c0bf8139081e)))) (q (q (q (w 0x3ba070c5910a8e 0x63c0d381a901ca 0x3840bc83dd081e 0x130c264859109f2) (w 0x14dc01c803d0b7e 0x16dc27f851109ee 0x119c24485ad0b06 0xb342be80e388ae)) (q (w 0xe5c17c82fd0636 0x130c2a385ab0b62 0x12242db84f70b7e 0xf401c845708ce) (w 0x38602d80e081d7 0x103c0d381a901dd 0xb34070817907ba 0xb741d182fb06f2))) (q (q (w 0x15ac2a3859101d6 0x16fc26384c30aa2 0x13fc2c185b1018e 0x16ac29b84f70a22) (w 0x119c24485b70b5a 0xf422b839700ce 0x1bc2f940678072 0x17641dd805c80df)) (q (w 0x39202ec613018e 0x85c06880ed049e 0x13b4063c43b0436 0x5fc09c8057081e) (w 0xbe4233803f007a 0x172430a405785fa 0x15c0bc83dd0812 0x15f407180f704e6))))) (q (q (q (q (w 0x14dc17c82fd062a 0x16c42d6858309fe 0x13e42c884df0b56 0x130c2a3817b0992) (w 0x144401c84f70b7e 0x115c23384890b6e 0x5e40634057807a 0xc1c18483dd07ae)) (q (w 0x5ec02b833700da 0x13242ae854709f2 0x1742df84c70986 0x13fc2c1857b078e) (w 0x16b42da853709ee 0x1bc23384890b6e 0xf401c803f00ce 0x198a01ec45706ea))) (q (q (w 0x185202bc08708fe 0x83c225849f014a 0x15c1be80f704e6 0x28403d813702be) (w 0x35c06c81850306 0x12242db84f70a22 0x31401e806f08ce 0x12ec25a845706ea)) (q (w 0x15e30d8302807b 0x1761a48391070a 0x12d426080a70c02 0x19dc1a480c080cf) (w 0x8a4139826f0c2e 0xafc14e861480db 0x1a6c00c81550356 0x17cc114806d0b72)))) (q (q (q (w 0xa04165821880db 0x11fc2e485710812 0x115c309861504e6 0xc0a037c0a908ce) (w 0x2942e440878622 0x9cc30a80a586fa 0x35403d806f0c26 0x16dc2d6853709ee)) (q (w 0x1b423380a90912 0xdd40ba803d00ce 0x425d84b508ae 0xf618885c88003) (w 0x19e13980a50551 0x1b6000811d0bf5 0x12ec30980670bb1 0x1b4000810f022e))) (q (q (w 0x1814336860b096a 0x23c0d7867a8003 0x15f2033c36d03e2 0x16240c1406d88e2) (w 0x11c40af857d00df 0xf6c32f8180814b 0x1a6a053c3cd02be 0xfb2060c2710136)) (q (w 0xf341fb857d0632 0xd5a062c15f08e2 0xd2434940c7859e 0x6000861081a3) (w 0x852070c5370b1d 0x142a071c0d70c3e 0x1bc1f640e58996 0xfdc1e6847102be)))))) (q (q (q (q (q (w 0x14d427a80d280df 0x3b611d84fc81d7 0x17ea077c08f0011 0x23c1ab40f583aa) (w 0xe441c2830281ef 0x3ee25f861281f3 0xd2430d80f90bf6 0x3f60e5842281f3)) (q (w 0x17ea07fc5a90c8e 0x123207cc0f90bba 0x423c80f90476 0x59c11040018c0a) (w 0x4761da836681f3 0x85209bc1a50285 0xf2a09cc0a9050e 0x5661d881438672))) (q (q (w 0x24e026809301bd 0x33614e84810199 0x5520b2c0470011 0x37a00dc01b07c2) (w 0x5520bbc0db004e 0x15c20aac20d035e 0x6bc00d417988ea 0x61630e85aa8037)) (q (w 0x4120c6c08101a9 0xfc20c7c4ab039a 0x64623e841d05c2 0xd5a0c9c3af0955) (w 0x6c40a9419b85a2 0x125413b849e833b 0x91c31741a18822 0x6a626c8586834b)))) (q (q (q (w 0x6ae2d1852503fd 0xf2a0dcc3ff0c85 0x3f425441238246 0x5c401a40fd894a) (w 0x6fe0f281fe8377 0x12220e3c3fb0911 0x119c0e341cb88ce 0x7461a6819a838f)) (q (w 0x74e19083230955 0x186a091c3b30245 0x6741f141d58692 0x7420cec44d07ca) (w 0x11c06e41d18116 0x122205dc0bb01bb 0x8d431541d78b5a 0x83e04b820c83c7))) (q (q (w 0xbc20ebc58303ad 0x189410d404b8096 0x52c0f78208844b 0x8d60ec85ca8413) (w 0x862127c4850441 0x1352128c42b084a 0xc0a132c34d011e 0x1222136c3390676)) (q (w 0x189410c428f88b2 0x158430e80af08e6 0xaa61c985d4853f 0x81c0fb42cb8102) (w 0x4240c6407380e6 0x11fc1a7811c83ef 0x7341968422823b 0x3540078488839b))))) (q (q (q (q (w 0x3e614c80f8801f 0x3220a4c09d0291 0x15c203ac16b00ea 0xfaa064c47f075a) (w 0xb02103c5330b1a 0xd240cd42cf8242 0xb8623e850e85bb 0x123217cc44906d5)) (q (w 0x25c33242fb847e 0xd3403342fd825e 0x8dc133820880cf 0x36608980d88413) (w 0xb3a17fc30f07c5 0x91424642cf8482 0x16e1fa805a860b 0x71a012c3f50049))) (q (q (w 0x11d425441c788ae 0xc261fa86a6860f 0x29a07fc47f01fd 0x11cc11240a787ee) (w 0x77c0ca81e0844b 0x1b61fb806c83bf 0xf3409d845f07b5 0xc5603f865a83c3)) (q (w 0x118c1fa81d703c1 0x11642a0828e83af 0x1ac011852c851f 0x8040fe81bd0496) (w 0x1364328821b02fe 0x11c40f285370a22 0x67c0fe41bd82be 0x144426c81bd02fe)))) (q (q (q (w 0x5fa0cfc15f03ca 0xfdc0e081c501ca 0x396036815f08e2 0x54011806b09a1) (w 0x187410083db0436 0x143428586370b06 0x11c41e681e508be 0x560af83f70276)) (q (w 0x13640cf800b0401 0xc2c166402383ca 0x161c1ed83d9001a 0x153400a81810046) (w 0x57c1fb845f0a32 0x4ec0f280e5079a 0x124c1a3843e802b 0x155c2a582cc80d7))) (q (q (w 0x1ac34b40e58616 0xc2c0d1801501ca 0x8c2c383db07b2 0x840bf80c508be) (w 0x57c1fb83ed0302 0x802011c3cd08e2 0xe40c0406b8282 0x8b4315403982c2)) (q (w 0x18f400d820e818b 0x25c2468445088e 0x1584112401b847e 0x6a41ed40e58c3a) (w 0x1a720a0c45f0402 0x93410b419f8902 0x12bc30a41bd8496 0x862107c6130383))))))) (q (q (q (q (q (q (w 0x2740774185830a 0x2c40f5821a81df 0x2e404480da83d7 0x37e09780de8173) (w 0x8e40a4845106d9 0x92e11a82c4842f 0x9361de83b70605 0xc5e23284670be1)) (q (w 0xc5c2fa84730c0d 0x61e0b48186862f 0x66218cc23d0c21 0x240228235030e) (w 0x834137826703e2 0x85c11c80970422 0xafc30c820e808b 0x7bc0a282350472))) (q (q (w 0x25c02282390416 0x31c20a849f0632 0x25c105844b08a2 0x1140a2814b0472) (w 0x31e1738608808b 0x116022831904e6 0x4662e181190ba1 0x46408581110b81)) (q (w 0x8bc0b685a08223 0x120c17283a48233 0xa340598214828b 0x12e169804a830f) (w 0x10602084c309b9 0x1822106c4750c8d 0xfaa10bc6150972 0x14dc2d8821b0876)))) (q (q (q (w 0x802133c5b70b56 0x6b416142018276 0x59c32a41b38366 0x8620b3c21f054a) (w 0x8660f28473015e 0x852152c15f0ca1 0x1242161c15f0152 0x69c00a43198806)) (q (w 0x79415281fd0512 0x16c430e863708d2 0x14342c183d90a16 0xc6e1fb83cd0276) (w 0x37e026809501bd 0x1120bfc31b02fd 0x2bc1ae404585fa 0x2c6058835e85fb))) (q (q (w 0x5fa18ec1ed0441 0xfdc0af813b08be 0xb6c05a836082ff 0x120415582748667) (w 0x4ec22f81fc84eb 0xbf61cd82fc866f 0x4de1ed813707ad 0x16e0b082db00b5)) (q (w 0xcca0b0c15f0449 0x7141f5416382c6 0x9740fd41c58386 0xa640cc42258276) (w 0x2c03243338526 0x36e11880da80cb 0x12a219dc2390d51 0xfba1a3c481053a))))) (q (q (q (q (w 0x340c0434f82be 0x5e0f584d3002e 0x14620a9c41102a5 0xe341814285850a) (w 0x47c2ea43618702 0x9bc30c411f8bf6 0xb02137c2c5058e 0x7640ed864b0c32)) (q (w 0x76c30c426f84de 0x8d2162c2c1058e 0x84410582b703de 0x1864125436b84e6) (w 0xb16162827704d6 0xb1c16082930469 0x32c11a85648583 0xf621bbc2c104d6))) (q (q (w 0x40403a4379879a 0x6640f982550442 0x41203ac48102ce 0x11f415384ab039a) (w 0x63a080c5030332 0x7da080c101055a 0x42400741678156 0x736232818f8156)) (q (w 0xafc0ec81db00e9 0xc9c2524075853a 0xefa0fbc2e9064a 0xa9e2b8850f0652) (w 0x4fe12d813f03f9 0x62a12dc16d049d 0x52c1048405046a 0xb1c0ed82948297)))) (q (q (q (w 0x76413442ad859e 0x17220e4c2c10392 0x139a134c03d082a 0x82e105821103de) (w 0x722160c2a3060d 0x11f432341c98256 0xc7c17442cf883a 0x6aa174c2f305ee)) (q (w 0x30c00441ab83ce 0x70c14840bf817e 0x72611781c88387 0x1852086c10d01a9) (w 0x91c2f342918966 0xb6c16c8278848f 0xa16141828484f3 0x9dc13582950495))) (q (q (w 0x1d2125c121055a 0x1d61178377092a 0x4320c5c0510315 0x16c4011410d8156) (w 0xa56329835e84d7 0x161c2c0851104d5 0x7941e6813b07b2 0xab60d0861884d7)) (q (w 0xca42b842d98952 0x173a179c495094e 0x9cc220411b8236 0x100c245431f8476) (w 0xf8c0a983e48653 0xdde33685e882a7 0x6220f9c1f3049d 0x107c170424f846a)))))) (q (q (q (q (q (w 0x15c41be82a685c3 0xe0623e82ad06f7 0x32c13b861905c1 0x109c103821a84ef) (w 0x1d430a42078856 0xfdc1bc40758be6 0x17340f185f285c3 0x936126819e86f3)) (q (w 0x9ea1c6c39702f1 0xa7c277425384a6 0x7861fb81e084f7 0x1120f5c47303d5) (w 0x11640e540458472 0xdae11b836a8397 0x75a0dfc459037d 0x117c03541d788ae))) (q (q (w 0xa9623882a480d7 0xbf21a7c471069d 0x117c09f42fd86e2 0x52e11b814a827f) (w 0x92a137c23704dd 0x11cc0b1424b8482 0x81e238820682c7 0x9aa0e6c0810399)) (q (w 0x11cc14a426b87ee 0x8e09d8022852b 0xc6a066c2310199 0xdcc0e6431b88be) (w 0x9ae22f826a839b 0x8a1ccc22d0c7d 0x12321cdc5b1098a 0xd3a1cfc47b0466)))) (q (q (q (w 0x14c42c5821b06b6 0xd6c1f6434f82be 0x11bc298858b042a 0xe8e26d84ee86b7) (w 0x88a1d2c3f90bd1 0x182a111c443089e 0xe9c18143b18ab2 0xee631180d48767)) (q (w 0xbca1e1c3910605 0x117c10043c5853a 0x876057821c8403 0xf5620e83bd0419) (w 0x1942058c3450161 0x220adc28b02b6 0x572045c08b012a 0x6e4308415d816a))) (q (q (w 0xdbc308428b86de 0xd3c251835a87b7 0xfdc1e683370c6e 0xbda1a7c15f03ca) (w 0xab4168840503a6 0xf7624083c483a7 0x6921f0c5e70bd1 0x85c2e685e908ea)) (q (w 0xf861e083e109f6 0x17ec2e682450bf9 0xa0429b82a487c7 0x95c00a82bf0b1e) (w 0xd3c1308259039e 0xe4c30585d502fe 0x17342fd82450632 0xf8c23583790c1a))))) (q (q (q (q (w 0xdbc1ed83e10516 0xacc316425986e2 0x14a431b84c506b6 0xaa2159c3cd02be) (w 0x182c159833704ba 0x18ec0f283f30806 0x96410b83790c1a 0xdbc1b883c107c2)) (q (w 0x17b212cc3db0516 0x17b2145c4910036 0x1734123828b047e 0x6e00d84908517) (w 0xdc412c828b07b5 0x9e4042806a84b3 0xd7c1e38343066a 0x15842bd86410162))) (q (q (w 0x16dc2d585b509b2 0x17cc33881e50396 0x1ae2f1839d08ca 0x1ac240829d06f5) (w 0x1004305860d00d7 0xf041ac83f3080a 0x92c08383930baa 0x904162812d0b8a)) (q (w 0xec4035860a8163 0xe4c2ea83c106b2 0xc3419f406b8c1a 0x72e16881d305ee) (w 0xa9c20a82bb0c9d 0x9dc2e483850722 0x2c40e5806b08fa 0x14c083812d0b8a)))) (q (q (q (w 0x17a4120824b058a 0xf041ac86110bf6 0x79c34c405384b2 0x172412b81fd03f6) (w 0xc2402d84090616 0x16dc26c81d70276 0xfe424485ab0b62 0x58202dc45908ca)) (q (w 0xe7424085f30ce2 0xf041ac85e3054e 0x4041de83c280d7 0x7940af821b0142) (w 0x1ac09080cd0be6 0x182c15681a1070a 0x16ac29b856100b6 0x11941fc84890b6e))) (q (q (w 0x6140e3405b88b2 0x17cc338860b03ca 0xf1414082ad0546 0xe141c8830305e6) (w 0x17ec02d860d08fa 0x964029861108ca 0x184425a861480a7 0x1ae260861080b7)) (q (w 0x14e035805300b5 0x2c606a839704f5 0x352066c15f01c9 0x2bc0f2815f0746) (w 0x2b412b807482c3 0xd8c31283e903fe 0xe9431b861d0ac2 0x59c0e684f109de))))))))) (q (q (q (q (q (q (q (q (w 0x11941ac80ab073a 0x18342e6808108b2 0x86c13081c280eb 0x18dc30e81bf0432) (w 0x79406a84f109de 0x6160408465015e 0x6142f983910499 0x45c25080750bc6)) (q (w 0x17342fd83930baa 0x17cc10e80b080eb 0xf1432382810546 0xe44181841d05e6) (w 0x45c03a847d070a 0x17ec1c985d50102 0x1ac02986110b9a 0x8a029c25900b6))) (q (q (w 0x13142c68201010a 0x79429885330c6e 0x35429381be80d7 0x189421481fe80eb) (w 0x13bc31b856106be 0x882042c0d509e2 0x332058c44508a2 0x2040b040cd8166)) (q (w 0x20408b8160830b 0x10ac2148294822f 0x57c06685ab0912 0x17320b0c465074a) (w 0x6c42d5833b053e 0x105414082a1038e 0x11f41c082a70c16 0x19c42f481610c1a)))) (q (q (q (w 0xd64345836b0be6 0x178c1ce85ed0782 0x11f41f4860c82c3 0xa0421482a70912) (w 0xa7c2da835d06be 0x13bc27a856101ca 0x2ac232835901aa 0xf742f941b18bc6)) (q (w 0x1ec04b85cd0362 0xe141c8830302c2 0x9cc085839d0b92 0xe4c2f685d50bc6) (w 0x16c02982590782 0xf1a04bc4c10bf6 0x153c255817b072e 0x58c03680170832))) (q (q (w 0x15842d8857b07ae 0x4f429b85110b06 0x16dc2d685ab0b6a 0x11940af81c70612) (w 0x17a41e683f508ae 0x11040d98237020e 0x102413983d3082a 0x173200bc47d0c1a)) (q (w 0x28405781010242 0x81c13384888203 0x17a41d2815f0202 0x182c0d081990412) (w 0x1064210860d002e 0xbcc2f984ab08fa 0xe44181824d077a 0x17b413985c9070a))))) (q (q (q (q (w 0x46a00bc4650546 0x5c02d4101815e 0x17ec04b805304b2 0xdea00bc6110982) (w 0x14e23a83c106b2 0x17842e381850bb5 0xf5c30540978ba2 0x114c03983570592)) (q (w 0xd7c21483410872 0x14c429a85830ac6 0x25c23980b30c4e 0xfcc15c80690222) (w 0x12541e8863b0c7e 0x10241568297053a 0x32c2e481b5035a 0xc1414086190542))) (q (q (w 0x1a6239839308ea 0xefc19583210372 0xf04029838506b2 0xcb4191806880e7) (w 0x83414e85f3083a 0xa742f9830300e6 0xa84065803d070a 0x45c2f0406980a6)) (q (w 0x17442e385db083a 0x1a41cb839d041a 0xa742f984730606 0xc140658385007a) (w 0x14c150839308ea 0xf4121863e807b 0x14c00b403d8bda 0x6540cb82ae80a7)))) (q (q (q (w 0x94c201826880d3 0x122c0f1839300d2 0x96400b803d08ea 0x10cc297405380a6) (w 0xb2c12e808501aa 0x2ac1ce85fb0baa 0x178c02985cd021e 0xe4c12c8017007a)) (q (w 0xbcc1e1403d8bda 0xa8c0bc83b708ea 0x1b4194860a80a7 0xa0415285330b1a) (w 0x10642f6847505e6 0xef40cf85f3041a 0xe4418183d50c1a 0x5c01e85e9070a))) (q (q (w 0x13d416580d480e7 0x198410c80af0a6a 0x17cc03981a50b9a 0xef4179819f0502) (w 0xe4c1c283910606 0x11d401e80530bda 0x80201ec01704b2 0x161c28884d900ca)) (q (w 0xfdc09d826b05c2 0x14e0af81e508be 0x1454291803b0991 0x5740ad81a30512) (w 0x14c328818103d6 0xc6c0bf83f700d6 0x4ec0f2847302be 0x19601e86148077)))))) (q (q (q (q (q (w 0x175401d83190c15 0xc1423b83930c1a 0xee2fd85cd048a 0xaa2039c1b90c19) (w 0x11ac01d8073022e 0xe7c2f9403b8bd2 0x1942fd803b010b 0xf410b801704b2)) (q (w 0x90c2f3403b8782 0x17b401d85fb00cb 0x5c1e0803d042e 0x6e11f801a8077) (w 0x39201ec23b0c7d 0x38c2778281071a 0x1b204bc0af01ae 0xa0420c821501c2))) (q (q (w 0x1b60af8179041a 0x1a41a8820504d1 0xbcc1de832505e2 0xe441e383030662) (w 0xe5c0728575070a 0x125430583d100da 0x18fc1f3821308ea 0x57c04b8037015e)) (q (w 0x5c01d83930cc2 0x11d4245840304b2 0x173401e85e9002e 0x1cc01d80170036) (w 0xe642f9401b802e 0x6e01d80170036 0x8ec246827f063d 0x6c30a403d84e6)))) (q (q (q (w 0x12e401e85fa8037 0x8f401d80170036 0x7ea00bc03b002e 0xdcc0c7401b8352) (w 0xe8408483b88077 0x1a61508192807b 0x1822036c081037d 0x12dc2fd4017802e)) (q (w 0x1a62108068812f 0x5a059c3af0765 0x108c25540178712 0x27e038809e8197) (w 0x4da070c3af059d 0x2bc0c640e38592 0x12402780088217 0x44620286448093))) (q (q (w 0x158407283e906b9 0x93c14981f281cb 0x2ac08480d6822f 0x8ac242831c8237) (w 0xeb41b3412182da 0x57624383df0892 0xf20b0c3a7068d 0x73201ec46b0156)) (q (w 0xb7c1b340ab88b2 0xeac0a141638756 0x5e42d3836882f3 0x1b6131806c82f7) (w 0x61606b800b01a9 0x35c00f802107d9 0x192c105401f804a 0x100c2564021846e))))) (q (q (q (q (w 0x63e1fc8488804b 0x794292839b0a51 0x656201864c8327 0x65e17782ff0c99) (w 0x168204ac09506ad 0x7b41148227005e 0x66c168819c805f 0x6600c8152833b)) (q (w 0x54e1c3837f0605 0x67e040826303f5 0x25207bc34d01ed 0xe24309409585a6) (w 0xe1c16881948343 0x1ec06941a38886 0x5360a68110834b 0x66c168844d0329))) (q (q (w 0x11fc15682f2832b 0x6c623f82d8835b 0x3fa091c33d0245 0x1340b240ff875a) (w 0x59624b80fc809b 0x220d9c0170c25 0x54400441b585aa 0x53c2dc4151836a)) (q (w 0x17ea0a7c3330c96 0x6fe30881b5897a 0x3620e1c6750bf5 0x8bc07c40d98102) (w 0x4641d680ca81f3 0x32e24380f9053a 0x58207cc3870605 0xa640a74119892e)))) (q (q (q (w 0x586231818e829f 0x8a080c3710201 0x119401d402383ca 0x7e1fa801e8077) (w 0x18a20c7c6190951 0x5020e3c45d04c6 0x6040c9800d0016 0x7940af831b0c92)) (q (w 0x62a005c13b079a 0xbec2f6400d83ba 0x62e1bf826c8283 0x64e1d783a701f1) (w 0x8a0e5c18b0796 0x14c431b82010106 0x8e299858d098a 0x134c0e2859f0835))) (q (q (w 0x16c40f5821507d6 0xf340af84730c3a 0x7160bb80088107 0x45a05ec0bd01b9) (w 0xb7c06540dd82da 0x32e1ef815d0896 0xea08bc30102c9 0xf61b9803d0852)) (q (w 0x12220aec4a1041d 0x13d430e85b504a2 0xe520b2c46709de 0x18fa0b6c30d04da) (w 0x1ac32841cd848a 0xafc09382810baa 0x5fc12b81cf058e 0x183422f815f0016))))))) (q (q (q (q (q (q (w 0xfcc1ff860b0bd2 0x9142488319048e 0x73430a85f308da 0x199c18c8154824f) (w 0x226122808903e2 0x22400484d702ed 0x22612285ed0126 0x1234139827f0881)) (q (w 0x226093808882ef 0x22409784b10c11 0x49c2f681770c26 0xe7c0e68615048a) (w 0x184c31f86588113 0x3aa093c23b02ee 0x178c01b81870212 0xf2c192815905e2))) (q (q (w 0xdfc03d826d0606 0xe1c0aa85d506aa 0x2bc0af838b06da 0x18142f48445088e) (w 0x3b4032848d0632 0x183430a81270c12 0x17342f9866f0c7e 0x2242f6823b018a)) (q (w 0x18dc0e381a081d7 0x7940af821b0a62 0x17542e68073015e 0x224075808502b3) (w 0xe2c23580650bd2 0x2cc0a1830282ef 0x61e1c783830287 0x2140acc47302b1)))) (q (q (q (w 0x2240bb8615030e 0x5de03285e901d6 0x5dc302817902a5 0x5e61da811682ef) (w 0x2841dd82f90581 0x8c056821b0bc6 0x11e40f2847102be 0x2162f48085015b)) (q (w 0x148a0c3c23309f9 0x69c0c0815b007e 0xc6c0bf8023037a 0x57c005c0530016) (w 0x11a40c385f303ca 0xac41fb80850c2a 0x1cc2f4813b08be 0x11e4194860b00ca))) (q (q (w 0x191400c8196810b 0xbf416b82d10336 0x110c22284750c2a 0x158c30584030652) (w 0x57c10d85350046 0x11cc0f285e903f2 0xe7c2f98073015e 0x1942e680850c0a)) (q (w 0x3ac04481770c12 0x4ec1fb800a8033 0x2e0af81e508d2 0xdb427a81a502a9) (w 0xa3401f82c30a6a 0x17143068445088e 0x19bc24685fd0bc6 0x182409281310632))))) (q (q (q (q (w 0x2bc03285e9024e 0x2242e68019020e 0x3b430240238476 0x3142f940238046) (w 0x4ac0ac40238046 0x6ca042c0650bd2 0x42c2788637038e 0x3ae2e685ed03ca)) (q (w 0x40427780cd00e5 0x4a42f185c5073a 0xdc407585d5023e 0x41c15880850c12) (w 0xe7c2f980650bd2 0x2242e680230bda 0x2c30a40198032 0x117c0dc860d015a))) (q (q (w 0x6430280250c16 0xe7c2f980650bd2 0x2242e680230bda 0x5c302400b8562) (w 0x8e1c486088033 0x9630a820f096a 0x592039c00b0c22 0x6c4140817b0762)) (q (w 0x12541d680c901fe 0x22604385c8810b 0x3c12b83b1035a 0x214304810f00ea) (w 0x11fc0bc845908ce 0x18142de85e30152 0xdd40114085802e 0x15a011c2cb010a)))) (q (q (q (w 0x11fc1a48179070e 0xdd430280578c12 0xb9c02b408586e6 0xcf42e240ad8046) (w 0x44c1cb80c98796 0xa3c03a80e5020e 0x20403682630a4a 0x1d605781e508ce)) (q (w 0x1d4066c38b0ba9 0x2b430282e70c12 0x1cc0118613010a 0x8e00586110c1a) (w 0x15c417983b50111 0x13bc30e867d0502 0x178c054810f01aa 0x9dc30285bd0596))) (q (q (w 0x119c1ba82e7002e 0x11f40f2800b0c22 0x3841b040738046 0x2161d680d080eb) (w 0x63408381130191 0x1754036852b09ea 0x2bc1b981930716 0x1d430980850c0a)) (q (w 0x2c30880730c12 0xe2410740238046 0x1844011802480db 0xb9c30840238016) (w 0x186c2dd40258016 0x11fc1c883490cc6 0x9400b860500b6 0x75418140738016)))))) (q (q (q (q (q (w 0x5c302811d0722 0xb7c1b280fc80eb 0x1254039807505ca 0x5c302805b08fe) (w 0x50a012c00b004a 0xdfc0368609070e 0x94304812f00e7 0x2c30880230b9a)) (q (w 0x2e405e80088047 0x19c0e240758126 0x4bc04984d7008a 0x1ca042c5ed0472) (w 0x2c30880738782 0x24e0e5820e8113 0x12a41a982b9035d 0x18541c380b3031e))) (q (q (w 0x181400b8613095e 0x111422484510692 0xddc01f8054815b 0x2ce0cd80210bd2) (w 0x241f982e305dd 0x1ec04783550076 0x186c30283730166 0x184c181845500d2)) (q (w 0x41c1c483c906fe 0x4942f1812b0baa 0xe1c1b681310b8a 0x17b423380ad00da) (w 0x173409285e30152 0x18440118089010a 0x5c173406d8016 0x184403686090c0a)))) (q (q (q (w 0x16f402d40858016 0x1b4304808505ce 0x1d2044c00b0c22 0x9bc02d40758472) (w 0x6c41be8302815b 0x17a41888001035a 0x16c056849503d2 0x2b61ac861105ce)) (q (w 0x17240d6837d010d 0x1732043c4950362 0x17b40058075015a 0x21403686090046) (w 0x16c400f804080eb 0x1fc03e83cd09ee 0x3c30685b70b56 0xfcc200848900aa))) (q (q (w 0xb9a020c45702ea 0x1854020800d056e 0xdd4054860b096a 0x1442e685d50296) (w 0x119c031812d0252 0x1b4304800b0c22 0x1d408380890bc6 0x3601185ed046e)) (q (w 0x66430c865704a9 0x5a404d80208083 0x23402480090312 0x33c09a82710132) (w 0x1142e64051846e 0x1d4044806d00a2 0x3600680230bda 0x185403d836b05cd))))) (q (q (q (q (w 0xdd405484b5001e 0x182423380450b9a 0x115c2f681070bc6 0xfcc202860b0c22) (w 0x1b4011800b001a 0x102006c0750112 0x12d4010861501e6 0x7740f78045026a)) (q (w 0xaf40ec823503b6 0x17b40058611001a 0x22403686090046 0x9cc043400d80ea) (w 0xd64000805b05ce 0xb72000c6110bd2 0x182400085cd09ae 0x15a4108400f8bda))) (q (q (w 0x16c13985c909ae 0x8e4304861105ce 0x42e6800f0bda 0x1b43048085001a) (w 0x600580230bda 0x36a006c0250c11 0x522007c0bb0116 0x4c4049402183da)) (q (w 0x5ca011c6110712 0x2841b6829b0ce6 0x46c06b85ed0bc6 0x96089800301b2) (w 0xddc1e7819102a5 0x1224306820f07e6 0x5d4309845502c2 0x9411485ec8083)))) (q (q (q (w 0x1042db84f701b2 0x175401185c5007e 0x11940ba83890716 0x24a011c61106e6) (w 0xdcc0b385e3024a 0x962f685b709ee 0x942ea812b0125 0x159c07440258712)) (q (w 0x414081864b0752 0x30c10f802d02de 0xf42f1829b024a 0xf4c1fd815500f6) (w 0x17540f6822902ea 0x2401786150182 0xcc01482f0805b 0x9c01882f08053))) (q (q (w 0xb441368029043e 0xb4305814f06fe 0x5d411480670012 0xf3c0c880f8804f) (w 0x18341f983770232 0x940b08489041e 0x11941b98023004e 0x17cc1c4861308aa)) (q (w 0x83a011c1750c22 0xe1c181814500ae 0xd240b186110782 0x8c30284870712) (w 0x32c0e040238be6 0x83a012c3890c26 0x18cc1074027853a 0x87c0b5800903ea)))))))) (q (q (q (q (q (q (w 0xa61c48027045e 0xc5407b850501c5 0xec2f6801f030a 0xe2c2ea80ab0212) (w 0x16ac27b85830b62 0xf3424485b70b5a 0x66c306860b0762 0x7d403b807104b6)) (q (w 0x1194117861308aa 0x943028373004e 0x17a401480a10712 0x160c2828136803f) (w 0x16b403f8315079a 0x1224055803b0c1a 0x9b417a83f30802 0xd5c305837f0592))) (q (q (w 0xdcc23285e90336 0xec200ec0cd003a 0x27c01d81210296 0x7403d81c90baa) (w 0x1240b580310162 0x184c22a801f0012 0x1814013822f019e 0x17a40148389004a)) (q (w 0x7405f85e2803b 0x1ca00ec5e90052 0x100406e401f824a 0xec40554029845e) (w 0x88c1c5814d0baa 0x1401080270bda 0x178c01480250c0a 0x8bc00e804f003e)))) (q (q (q (w 0x184406780230bd2 0x2da002c5f30712 0x8c405d800f01be 0x142e6400f825e) (w 0x42f9800d001e 0x162fd80018016 0xa1405a801309a1 0x7ac0fe81ff027e)) (q (w 0x14dc26c86510436 0x140a005c47303ca 0x12cc2fd400d836e 0x17c0308132801f) (w 0x18ea009c3cb065e 0xa442fd401d880e 0xe24309801d00ca 0xba4001819c803b))) (q (q (w 0xd5c222804d0cd2 0x74416884030372 0x11e41a481628007 0x11d41d38116803f) (w 0x11241ab40218372 0x9604d85ec8047 0x17b2013c22d0bd9 0x2742f64029811e)) (q (w 0xbe0f785ec805b 0x55a018c1f90491 0x7e413e403383f2 0xf613285ec8077) (w 0x17b2020c0ef0bd9 0x3dc2f64045818a 0x13e0a885ec8093 0x68424d81950c21))))) (q (q (q (q (w 0xd40044051870e 0x39c16982ed00f2 0x12640118327065a 0xc1c25584490896) (w 0x6e403482b902e2 0x11d4245848d003a 0xebc1c583390796 0xd61c380210606)) (q (w 0xbe24c802f08a5 0x4c02f84210375 0xbc073803d0012 0xb4c1a882eb05da) (w 0xce41e5838b0266 0x10c0044013875e 0x1884193804b05e2 0x4c1ab8049005f))) (q (q (w 0x1c01a80310266 0x122c246801d0372 0xce41e5801f08ea 0x8418183af0716) (w 0x3d40524007870e 0x182c30685f30b8a 0xc9c17880370bd2 0x6e41ab86210832)) (q (w 0x11d424583f3003a 0x8418183af0672 0x4f40414013870e 0x1bc053850b05b6) (w 0x116c0af803f0306 0x17cc2e280af01ea 0x18142f4860b0c1a 0x49409180130592)))) (q (q (q (w 0x6e41e884a1000e 0x11d424583f3003a 0xce41e5801f0626 0xe1c0108303075e) (w 0x164019800c800f 0x8c25582d30842 0x4cc0ef82750556 0xce41e58475003a)) (q (w 0x8418183af0716 0x36022839f070e 0x4ec0f081a9033d 0x17a4305860d0baa) (w 0xd3401740138592 0xec006801306ae 0xe2c003839f008a 0x8418183af0672))) (q (q (w 0x104c30881b9003a 0x126c2e6838700a2 0x11340cd40078342 0xbdc0158041009e) (w 0x1842006c04905de 0x7c0ea861502ba 0xe1c1bf83890606 0x5614180148027)) (q (w 0xb8c0fb80970c21 0xbc417b840307fa 0xd240e8804d05a2 0x7600084450892) (w 0xe4400282b1037d 0x13416882f70806 0x7441a5801d0606 0x7e1a5816d003b)))))) (q (q (q (q (q (w 0x17ac0a3830f082d 0x7422682d10222 0x24400186108047 0xe0118349003e) (w 0x741a5826d018d 0xd2400c40038006 0x18d418140038006 0xb441bf838704da)) (q (w 0x2540e88009008e 0x28c06940038006 0x180a00cc0af02be 0x84c23883170372) (w 0x7e013863e803b 0x2a00ec4730039 0x101c2f4400b88be 0x9e0ba80308047))) (q (q (w 0xae30484c10009 0x5c017c0130c09 0x600081b50056 0x5e09d801b03c1) (w 0x6e00982170009 0x3ea015c4b90009 0x1822018c00500ba 0x6e00d80310026)) (q (w 0x12018c1b30c0a 0xce3048031097e 0xa4201ac1a30651 0x8c00280310c76) (w 0x123a01bc6110047 0x100c00181a3004e 0xa942c780148007 0x14c035800b081a)))) (q (q (q (w 0x18142f9860b02be 0x6e400d80030c1a 0x98c24d80330c22 0xdc00282b10062) (w 0x130c1a281aa8007 0x3c400882cd0a8e 0xe41ec840b093a 0x14ac26285850406)) (q (w 0x4ec11280170a52 0xd41f9860b079a 0x20408a82910c76 0x117424d81e30b9a) (w 0x6e4306846f04c6 0x1401b80030c0a 0xcc308801b0062 0xe2c01940038baa))) (q (q (w 0x1842001c0010006 0xac304400b8002 0x5630980118712 0x54201863b0c29) (w 0x62c00640158016 0xc00582d10806 0x12fc00a400d8c12 0x92006c005001a)) (q (w 0xc01440158006 0x6e001802c802f 0x7a012c0030281 0x6c00440038006) (w 0x3c3094009802e 0x185400282b10022 0x46011800a801f 0x2c23a80250b99))))) (q (q (q (w 0x18e41784017801e 0x34c15a82d702fa 0x163427a85430c62 0x14cc29a861d0b06) (w 0xa1c09c804306b6 0xac406785e30266 0x57c30583cd015e 0x6e0068011020e)) (q (w 0x70c2e2803f0031 0x187c09c40198022 0x48c2f1801b021a 0x184c22d825f0032) (w 0x17541c4815f020e 0x18340e583f304da 0x8403d80150012 0x184400381b90c76))) (q (w 0x17cc017801d0002 0x5c06782b10c16 0x440198013001e 0x2a000c005001a) (w 0x780010006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2728003 : (runProg 5 (evenMask 217) (s2728003,get4 s2728003 0) p2728003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h64 h81 h100 h108 h110 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u106 := (R (R (R Z4120 u42 42) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2728003 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1312 u28 28),(R u100 Z2683 100),Z4078⟩,⟨Z471,Z1553,(R u121 Z3038 121),Z471⟩,⟨Z751,(R u101 Z1895 101),Z3460,Z751⟩,⟨(R Z1013 u28 28),(R u110 Z2358 110),Z3775,(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z92 1),Z1389,Z2852,(R u1 Z92 1)⟩,⟨Z512,Z1588,Z3211,Z512⟩,⟨Z809,(R u101 Z1986 101),Z3548,Z809⟩,⟨(R u21 Z1079 21),Z2401,Z3830,(R u21 Z1079 21)⟩⟩,⟨⟨(R Z164 u36 36),Z1437,(R u121 Z2935 121),(R Z164 u36 36)⟩,⟨Z554,(R Z1655 u128 128),(R u64 Z3283 64),Z554⟩,⟨Z903,Z2064,Z3613,Z903⟩,⟨(R u21 Z1133 21),Z2435,Z3896,(R u21 Z1133 21)⟩⟩,⟨⟨Z344,Z1517,Z2999,Z344⟩,⟨Z634,(R u100 Z1797 100),Z3375,Z634⟩,⟨Z946,Z2194,Z3716,Z946⟩,⟨(R Z1234 u120 120),Z2583,Z3974,(R Z1234 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1336 u122 122),Z2753,(R (R Z4137 u56 56) u120 120)⟩,⟨Z488,Z1566,(R Z3076 u28 28),Z488⟩,⟨Z778,(R u37 Z1909 37),Z3505,Z778⟩,⟨Z1040,(R u110 (R u106 Z2367 106) 110),Z3784,Z1040⟩⟩,⟨⟨(R u65 Z117 65),Z1421,(R u57 Z2917 57),(R u65 Z117 65)⟩,⟨Z518,Z1597,(R Z3260 u128 128),Z518⟩,⟨Z817,(R u101 Z1998 101),Z3568,Z817⟩,⟨(R u21 Z1086 21),Z2412,Z3854,(R u21 Z1086 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1441,(R u121 Z2940 121),(R u100 Z177 100)⟩,⟨Z560,Z1712,Z3321,Z560⟩,⟨Z923,(R u121 (R u106 Z2093 106) 121),Z3633,Z923⟩,⟨(R u85 Z1166 85),(R u110 Z2476 110),Z3922,(R u85 Z1166 85)⟩⟩,⟨⟨Z403,Z1529,(R u57 Z3010 57),Z403⟩,⟨(R Z669 u69 69),(R Z1817 u97 97),Z3390,(R Z669 u69 69)⟩,⟨Z968,(R Z2218 u108 108),Z3741,Z968⟩,⟨(R u57 Z1248 57),Z2604,(R (R Z4030 u56 56) u120 120),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1340 u122 122),Z2797,(R (R Z4162 u56 56) u120 120)⟩,⟨(R u106 Z498 106),Z1577,(R (R (R Z3104 u108 108) u122 122) u128 128),(R u106 Z498 106)⟩,⟨Z786,(R u110 (R u101 Z1939 101) 110),Z3515,Z786⟩,⟨(R u21 Z1050 21),(R u110 (R u106 Z2372 106) 110),Z3810,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1426,(R u57 Z2921 57),(R u65 Z129 65)⟩,⟨Z528,Z1606,(R u64 Z3267 64),Z528⟩,⟨Z823,Z2011,Z3574,Z823⟩,⟨(R u85 Z1109 85),Z2417,Z3861,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1470,(R u121 Z2944 121),(R u100 Z186 100)⟩,⟨Z567,(R u106 (R u100 Z1752 100) 106),Z3325,Z567⟩,⟨Z929,(R u110 (R u106 Z2148 106) 110),Z3644,Z929⟩,⟨Z1188,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3940,Z1188⟩⟩,⟨⟨(R u65 Z434 65),Z1538,(R u57 Z3014 57),(R u65 Z434 65)⟩,⟨(R Z697 u46 46),(R (R u100 Z1866 100) u108 108),Z3433,(R Z697 u46 46)⟩,⟨(R Z984 u81 81),Z2230,Z3756,(R Z984 u81 81)⟩,⟨(R u121 Z1271 121),Z2641,Z4055,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1364 u28 28),Z2806,(R u65 Z69 65)⟩,⟨Z502,Z1584,(R u121 Z3144 121),Z502⟩,⟨Z792,(R u37 Z1970 37),Z3524,Z792⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2386,Z3817,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z149,Z1432,(R u57 Z2926 57),Z149⟩,⟨Z542,Z1638,(R u64 Z3274 64),Z542⟩,⟨Z896,(R u100 Z2042 100),Z3593,Z896⟩,⟨Z1129,Z2425,Z3866,Z1129⟩⟩,⟨⟨(R Z295 u69 69),Z1506,(R u57 Z2950 57),(R Z295 u69 69)⟩,⟨(R Z591 u28 28),Z1782,Z3339,(R Z591 u28 28)⟩,⟨Z936,Z2170,Z3670,Z936⟩,⟨Z1213,Z2563,Z3960,Z1213⟩⟩,⟨⟨Z455,Z1544,(R u121 Z3028 121),Z455⟩,⟨Z746,(R u37 Z1873 37),Z3445,Z746⟩,⟨Z992,(R u37 Z2291 37),Z3760,Z992⟩,⟨Z1288,Z2656,Z4064,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1314 u28 28),(R u100 Z2687 100),Z4126⟩,⟨Z473,Z1554,(R u121 Z3039 121),Z473⟩,⟨Z771,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3467,Z771⟩,⟨(R Z1014 u28 28),(R u110 Z2359 110),Z3776,(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),Z1390,(R (R Z2855 u117 117) u120 120),(R u1 Z102 1)⟩,⟨Z513,Z1589,(R u64 Z3220 64),Z513⟩,⟨Z812,(R u101 Z1987 101),Z3551,Z812⟩,⟨(R u21 Z1080 21),Z2408,Z3833,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1438,(R u121 Z2936 121),(R u100 Z174 100)⟩,⟨Z555,(R Z1656 u128 128),Z3317,Z555⟩,⟨(R Z904 u17 17),(R u57 Z2076 57),Z3614,(R Z904 u17 17)⟩,⟨(R u21 Z1140 21),(R u64 Z2443 64),Z3897,(R u21 Z1140 21)⟩⟩,⟨⟨Z353,Z1519,(R u57 Z3001 57),Z353⟩,⟨(R Z643 u5 5),(R u100 Z1798 100),Z3382,(R Z643 u5 5)⟩,⟨Z956,Z2195,Z3722,Z956⟩,⟨Z1235,(R Z2588 u122 122),(R (R Z3977 u56 56) u120 120),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1337 u122 122),Z2770,(R (R Z4144 u56 56) u120 120)⟩,⟨(R u106 Z489 106),Z1571,(R (R (R Z3099 u108 108) u122 122) u128 128),(R u106 Z489 106)⟩,⟨Z781,(R u37 Z1911 37),Z3508,Z781⟩,⟨Z1041,(R u110 (R u106 Z2368 106) 110),Z3786,Z1041⟩⟩,⟨⟨(R u65 Z118 65),Z1422,(R u57 Z2918 57),(R u65 Z118 65)⟩,⟨Z519,Z1598,(R Z3261 u128 128),Z519⟩,⟨Z819,(R u101 Z1999 101),Z3569,Z819⟩,⟨(R u85 Z1103 85),Z2413,Z3858,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1449 21),(R u121 Z2941 121),(R u100 Z180 100)⟩,⟨Z561,Z1731,Z3322,Z561⟩,⟨Z924,(R u121 (R u106 Z2096 106) 121),Z3635,Z924⟩,⟨(R u85 Z1170 85),(R (R Z2486 u108 108) u128 128),Z3925,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1530,(R u57 Z3011 57),(R u1 Z408 1)⟩,⟨Z688,(R u100 Z1847 100),Z3399,Z688⟩,⟨Z970,(R Z2219 u108 108),Z3752,Z970⟩,⟨(R u57 Z1251 57),Z2616,Z4031,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1341,(R (R Z2800 u117 117) u120 120),(R (R Z4163 u56 56) u120 120)⟩,⟨Z499,Z1580,(R u57 Z3124 57),Z499⟩,⟨Z788,Z1958,Z3517,Z788⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u110 (R u106 Z2374 106) 110),Z3811,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),Z1427,(R u57 Z2922 57),(R u65 Z130 65)⟩,⟨Z531,(R u64 Z1615 64),(R u64 Z3268 64),Z531⟩,⟨Z824,Z2020,Z3577,Z824⟩,⟨(R u85 Z1111 85),Z2418,Z3862,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1475 85),(R (R u121 Z2945 121) u122 122),(R u100 Z187 100)⟩,⟨(R Z586 u28 28),(R u106 (R u100 Z1753 100) 106),Z3327,(R Z586 u28 28)⟩,⟨(R Z930 u81 81),(R u110 (R u106 Z2150 106) 110),Z3661,(R Z930 u81 81)⟩,⟨Z1194,Z2541,Z3946,Z1194⟩⟩,⟨⟨(R u65 Z440 65),Z1539,(R u57 Z3015 57),(R u65 Z440 65)⟩,⟨Z698,(R (R u100 Z1868 100) u108 108),Z3436,Z698⟩,⟨(R Z985 u81 81),Z2233,Z3757,(R Z985 u81 81)⟩,⟨(R u121 Z1274 121),Z2647,(R (R Z4061 u56 56) u120 120),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1365 u28 28),(R (R Z2830 u53 53) u56 56),(R u65 Z71 65)⟩,⟨(R u106 Z504 106),Z1585,Z3158,(R u106 Z504 106)⟩,⟨Z795,(R u37 Z1972 37),Z3545,Z795⟩,⟨Z1076,Z2388,Z3821,Z1076⟩⟩,⟨⟨Z153,Z1433,(R u57 Z2927 57),Z153⟩,⟨Z546,Z1640,(R u64 Z3276 64),Z546⟩,⟨Z898,(R u100 Z2048 100),Z3601,Z898⟩,⟨(R u21 Z1130 21),Z2427,Z3868,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1511,(R u57 Z2951 57),(R Z323 u5 5)⟩,⟨(R Z614 u108 108),Z1785,Z3341,(R Z614 u108 108)⟩,⟨Z941,Z2179,Z3689,Z941⟩,⟨Z1219,Z2565,Z3963,Z1219⟩⟩,⟨⟨Z459,Z1547,(R u121 Z3029 121),Z459⟩,⟨Z747,(R u37 Z1875 37),Z3452,Z747⟩,⟨Z995,(R Z2299 u46 46),Z3762,Z995⟩,⟨(R Z1309 u28 28),Z2662,(R (R Z4075 u56 56) u120 120),(R Z1309 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1315,(R u100 Z2689 100),(R (R Z4129 u56 56) u120 120)⟩,⟨Z476,Z1558,(R u121 Z3040 121),Z476⟩,⟨Z775,(R u37 Z1906 37),Z3495,Z775⟩,⟨(R Z1015 u28 28),(R u110 (R u106 Z2361 106) 110),Z3780,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z103 1),Z1391,(R u57 Z2914 57),(R u1 Z103 1)⟩,⟨Z515,Z1592,(R Z3258 u128 128),Z515⟩,⟨Z813,(R u101 Z1995 101),Z3563,Z813⟩,⟨(R u21 Z1083 21),Z2409,Z3835,(R u21 Z1083 21)⟩⟩,⟨⟨Z175,Z1439,(R u121 Z2937 121),Z175⟩,⟨Z557,(R Z1657 u128 128),Z3318,Z557⟩,⟨Z920,(R u57 Z2080 57),Z3620,Z920⟩,⟨(R u21 Z1144 21),(R u64 Z2445 64),(R (R Z3914 u56 56) u120 120),(R u21 Z1144 21)⟩⟩,⟨⟨Z363,Z1522,(R u57 Z3002 57),Z363⟩,⟨(R Z644 u5 5),(R u100 Z1799 100),Z3385,(R Z644 u5 5)⟩,⟨(R Z962 u17 17),Z2214,Z3733,(R Z962 u17 17)⟩,⟨(R u57 Z1239 57),(R Z2591 u122 122),Z3979,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1338 u122 122),Z2771,(R (R Z4150 u56 56) u120 120)⟩,⟨Z491,Z1572,(R (R (R Z3101 u108 108) u122 122) u128 128),Z491⟩,⟨Z783,(R u110 (R u101 Z1933 101) 110),Z3509,Z783⟩,⟨(R u21 Z1044 21),(R u110 Z2369 110),Z3789,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1424,(R u57 Z2919 57),(R u65 Z126 65)⟩,⟨Z520,Z1599,(R Z3262 u128 128),Z520⟩,⟨Z820,(R u101 Z2000 101),Z3570,Z820⟩,⟨(R u85 Z1106 85),Z2414,Z3859,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z182 100),(R u21 Z1452 21),(R u121 Z2942 121),(R u100 Z182 100)⟩,⟨Z563,(R (R (R Z1734 u33 33) u36 36) u42 42),Z3323,Z563⟩,⟨Z925,(R u121 (R u106 Z2100 106) 121),Z3639,Z925⟩,⟨(R u85 Z1171 85),(R u57 Z2490 57),(R (R Z3936 u56 56) u120 120),(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z411 1),Z1533,(R u57 Z3012 57),(R u1 Z411 1)⟩,⟨(R Z693 u46 46),(R u100 Z1860 100),Z3417,(R Z693 u46 46)⟩,⟨Z971,(R Z2221 u108 108),Z3753,Z971⟩,⟨(R u121 Z1265 121),Z2618,(R (R Z4046 u56 56) u120 120),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1362 u28 28),(R (R Z2802 u117 117) u120 120),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u106 Z500 106),Z1582,(R u121 Z3132 121),(R u106 Z500 106)⟩,⟨Z789,(R u37 Z1961 37),Z3521,Z789⟩,⟨(R u85 Z1060 85),(R u110 Z2379 110),Z3813,(R u85 Z1060 85)⟩⟩,⟨⟨Z139,Z1430,(R u57 Z2923 57),Z139⟩,⟨Z532,(R Z1627 u28 28),(R u64 Z3270 64),Z532⟩,⟨Z825,Z2026,Z3578,Z825⟩,⟨(R u85 Z1112 85),Z2420,Z3863,(R u85 Z1112 85)⟩⟩,⟨⟨Z262,Z1496,(R u57 Z2947 57),Z262⟩,⟨(R Z588 u28 28),(R u106 Z1758 106),Z3328,(R Z588 u28 28)⟩,⟨(R Z932 u81 81),(R u110 (R u106 Z2161 106) 110),Z3663,(R Z932 u81 81)⟩,⟨Z1199,Z2560,(R (R Z3957 u56 56) u120 120),Z1199⟩⟩,⟨⟨(R u65 Z443 65),Z1540,(R u121 Z3026 121),(R u65 Z443 65)⟩,⟨Z736,(R (R u100 Z1869 100) u108 108),Z3437,Z736⟩,⟨Z989,Z2242,Z3758,Z989⟩,⟨(R u121 Z1277 121),Z2649,Z4062,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨Z88,(R Z1366 u28 28),Z2849,Z88⟩,⟨(R u106 Z505 106),Z1586,(R u64 Z3160 64),(R u106 Z505 106)⟩,⟨Z796,(R u37 Z1973 37),Z3546,Z796⟩,⟨(R u21 Z1077 21),Z2389,Z3823,(R u21 Z1077 21)⟩⟩,⟨⟨Z155,Z1435,(R u57 Z2928 57),Z155⟩,⟨Z547,Z1646,(R u64 Z3277 64),Z547⟩,⟨Z899,(R u100 Z2055 100),Z3609,Z899⟩,⟨(R u21 Z1131 21),Z2428,Z3875,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z326 u5 5),Z1512,(R u57 Z2953 57),(R Z326 u5 5)⟩,⟨(R Z616 u108 108),(R (R Z1787 u33 33) u36 36),Z3351,(R Z616 u108 108)⟩,⟨Z944,Z2192,Z3690,Z944⟩,⟨Z1225,Z2567,Z3965,Z1225⟩⟩,⟨⟨Z460,Z1549,(R u121 Z3036 121),Z460⟩,⟨Z748,(R u37 Z1879 37),Z3456,Z748⟩,⟨Z1001,(R u110 (R u101 Z2304 101) 110),Z3763,Z1001⟩,⟨(R Z1310 u28 28),(R u100 Z2676 100),Z4076,(R Z1310 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1317,(R u100 Z2693 100),Z4130⟩,⟨(R Z484 u42 42),Z1559,(R u121 Z3041 121),(R Z484 u42 42)⟩,⟨Z777,(R u37 Z1908 37),Z3498,Z777⟩,⟨Z1036,(R u110 (R u106 Z2366 106) 110),Z3783,Z1036⟩⟩,⟨⟨(R u65 Z116 65),Z1392,(R u57 Z2916 57),(R u65 Z116 65)⟩,⟨Z517,Z1595,(R Z3259 u128 128),Z517⟩,⟨Z815,(R u101 Z1996 101),Z3564,Z815⟩,⟨(R u21 Z1085 21),Z2411,Z3841,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1440,(R u121 Z2938 121),(R u100 Z176 100)⟩,⟨Z558,(R Z1658 u128 128),Z3319,Z558⟩,⟨Z922,(R u57 Z2083 57),Z3632,Z922⟩,⟨(R u85 Z1159 85),(R Z2457 u46 46),Z3919,(R u85 Z1159 85)⟩⟩,⟨⟨Z375,Z1527,(R u57 Z3003 57),Z375⟩,⟨(R Z668 u69 69),Z1809,Z3386,(R Z668 u69 69)⟩,⟨Z967,(R Z2217 u108 108),Z3735,Z967⟩,⟨(R u57 Z1245 57),Z2594,Z4019,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1339 u122 122),(R (R Z2777 u53 53) u56 56),Z4153⟩,⟨(R u106 Z495 106),Z1575,(R (R Z3102 u108 108) u122 122),(R u106 Z495 106)⟩,⟨Z784,(R u101 Z1934 101),Z3512,Z784⟩,⟨(R u21 Z1046 21),(R u110 Z2370 110),Z3792,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1425,(R u57 Z2920 57),(R u65 Z128 65)⟩,⟨Z522,Z1600,(R u64 Z3265 64),Z522⟩,⟨Z822,Z2009,Z3572,Z822⟩,⟨(R u85 Z1107 85),Z2416,Z3860,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1461 21),(R u121 Z2943 121),(R u100 Z183 100)⟩,⟨Z565,(R u106 (R u100 Z1749 100) 106),Z3324,Z565⟩,⟨Z927,(R u121 Z2102 121),Z3641,Z927⟩,⟨Z1182,(R u121 Z2516 121),Z3937,Z1182⟩⟩,⟨⟨(R u1 Z415 1),Z1537,(R u57 Z3013 57),(R u1 Z415 1)⟩,⟨(R Z695 u46 46),(R (R u100 Z1865 100) u108 108),Z3432,(R Z695 u46 46)⟩,⟨Z979,Z2229,Z3754,Z979⟩,⟨(R u121 Z1268 121),Z2619,Z4050,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1363 u28 28),(R (R Z2803 u117 117) u120 120),Z4167⟩,⟨(R u106 Z501 106),Z1583,(R u121 Z3143 121),(R u106 Z501 106)⟩,⟨Z790,(R u37 Z1962 37),Z3522,Z790⟩,⟨(R u85 Z1062 85),Z2382,Z3816,(R u85 Z1062 85)⟩⟩,⟨⟨Z141,Z1431,(R u57 Z2925 57),Z141⟩,⟨Z541,Z1634,(R u64 Z3271 64),Z541⟩,⟨Z883,(R (R Z2034 u36 36) u56 56),Z3579,Z883⟩,⟨Z1128,Z2424,Z3864,Z1128⟩⟩,⟨⟨(R Z270 u5 5),Z1500,(R u57 Z2948 57),(R Z270 u5 5)⟩,⟨(R Z590 u28 28),Z1765,Z3337,(R Z590 u28 28)⟩,⟨(R Z933 u81 81),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3665,(R Z933 u81 81)⟩,⟨(R Z1206 u56 56),Z2562,Z3959,(R Z1206 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z1541,(R u121 Z3027 121),(R u65 Z447 65)⟩,⟨Z742,(R (R u100 Z1870 100) u108 108),Z3439,Z742⟩,⟨Z990,(R u37 Z2290 37),Z3759,Z990⟩,⟨(R Z1282 u81 81),Z2651,Z4063,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1388,Z2850,(R u1 Z91 1)⟩,⟨Z506,Z1587,(R (R Z3206 u122 122) u128 128),Z506⟩,⟨Z806,(R u101 Z1985 101),Z3547,Z806⟩,⟨(R u21 Z1078 21),Z2391,Z3825,(R u21 Z1078 21)⟩⟩,⟨⟨Z158,Z1436,(R u57 Z2929 57),Z158⟩,⟨Z550,(R Z1654 u128 128),(R u64 Z3280 64),Z550⟩,⟨Z901,(R Z2061 u120 120),Z3610,Z901⟩,⟨(R u21 Z1132 21),Z2430,Z3881,(R u21 Z1132 21)⟩⟩,⟨⟨Z333,Z1516,(R u57 Z2955 57),Z333⟩,⟨(R Z617 u108 108),(R u100 Z1796 100),Z3372,(R Z617 u108 108)⟩,⟨Z945,Z2193,Z3691,Z945⟩,⟨(R Z1233 u120 120),Z2580,Z3966,(R Z1233 u120 120)⟩⟩,⟨⟨Z470,Z1552,(R u121 Z3037 121),Z470⟩,⟨Z749,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3458,Z749⟩,⟨(R Z1011 u28 28),(R u110 (R u106 Z2356 106) 110),Z3764,(R Z1011 u28 28)⟩,⟨(R Z1311 u28 28),(R u100 Z2681 100),Z4077,(R Z1311 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2728003 ok2728003)
