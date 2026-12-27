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
private def s2728368 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260675) (lf 286725) (lf 286725)) (node (lf 53328528793617) (lf 100067638165556) (lf 53328528793617) (lf 53328528793617)) (lf 9150449853405299277976) (lf 2056411)) (node (node (lf 10268844169) (lf 3522869) (lf 10268844169) (lf 10268844169)) (node (lf 88859811084653856798556166) (lf 126458199326806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 59930162274341)) (node (node (lf 117108257235091) (lf 3359079) (lf 117108257235091) (lf 117108257235091)) (lf 7315234829) (lf 127008023044231) (lf 59930162339885)) (node (node (lf 88520954929289) (lf 126454038577176) (lf 88520954929289) (lf 88520954929289)) (lf 12282388627) (lf 16040714439) (lf 8389566517))) (node (node (node (lf 1409392645) (lf 3326223) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454623) (lf 14228570166) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026781) (lf 16980385949)) (node (node (lf 17043571204103) (lf 3408193) (lf 17043571204103) (lf 17043571204103)) (node (lf 26940786663461) (lf 15435915366) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 57731273252903)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 647245) (lf 1958095)) (node (node (lf 10404369013426501148690) (lf 125354795368476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 846777897163571348) (lf 14027432081) (lf 16577781975))) (node (node (node (lf 4764803079) (lf 3359007) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 12885778496) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 123710025195735)) (node (node (lf 97317584773257) (lf 3244363) (lf 97317584773257) (lf 97317584773257)) (lf 128105521160357) (lf 680003) (lf 57731273498665)) (node (node (lf 84023517546408279781031942) (lf 3391869) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416622121) (lf 1794243) (lf 130857454665904)) (node (node (lf 12684861595) (lf 125354929586206) (lf 12684861595) (lf 12684861595)) (lf 101717107859607) (lf 8043744303020015894674) (lf 16980598971))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 1597547) (lf 99517413499013) (lf 99517413499013)) (lf 35738356244535) (lf 1843297)) (node (node (lf 14161207443) (lf 3162463) (lf 14161207443) (lf 14161207443)) (lf 10994736881380318609442) (lf 125908377182341) (lf 2040041)) (node (node (lf 118209782145159) (lf 15771762704) (lf 118209782145159) (lf 118209782145159)) (lf 106114751733905) (lf 1941709) (lf 111830139851395718072385586)) (node (node (lf 105014166282391) (lf 16643981347) (lf 105014166282391) (lf 105014166282391)) (lf 101717107875993) (lf 1108007568553951430) (lf 137455464202430)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 14228553780) (lf 53328528777241) (lf 53328528777241)) (lf 8254906427) (lf 14698569883)) (node (node (lf 1155085) (lf 3506487) (lf 1155085) (lf 1155085)) (node (lf 127005338443943) (lf 138552827412566) (lf 127005338443943) (lf 127005338443943)) (lf 12819292319) (lf 107598678076771388835266596)) (node (node (lf 99516339658901) (lf 3539303) (lf 99516339658901) (lf 99516339658901)) (lf 15906250925) (lf 13356277897) (lf 15906676909)) (node (node (lf 101715631349897) (lf 138548666662936) (lf 101715631349897) (lf 101715631349897)) (lf 33538661720085) (lf 8781650092566125265038) (lf 8121147479))) (node (node (node (lf 4630683653) (lf 3211543) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454621) (lf 126456051843126) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977629) (lf 16980222109)) (node (node (lf 9961593105864873598982) (lf 3178821) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 10920940892388331929636) (lf 16643981419) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115557171361) (lf 108202919607636519910162470)) (node (node (lf 17044108140551) (lf 3539315) (lf 17044108140551) (lf 17044108140551)) (lf 11879702695) (lf 745551) (lf 16040911023)) (node (node (lf 981871590655615122) (lf 136349911810076) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 1712273) (lf 8121032793))) (node (node (node (lf 4765048839) (lf 3178789) (lf 4765048839) (lf 4765048839)) (node (lf 55528894308389) (lf 1736771) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 123710025162911)) (node (node (lf 7674638256168252850312) (lf 3211601) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8560118009301034123428) (lf 1728707) (lf 15638257893)) (node (node (lf 87421443301511) (lf 3211649) (lf 87421443301511) (lf 87421443301511)) (lf 35737416572945) (lf 5436448837) (lf 958547)) (node (node (lf 6936696433977169445004) (lf 138549069316126) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9076653869361651925158) (lf 52232775721031) (lf 2072701))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 22541666230281) (lf 22541666230281)) (node (lf 810742502202318980) (lf 16912449603) (lf 810742502202318980) (lf 810742502202318980)) (lf 34638307647519) (lf 6510288977)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (lf 1532079) (lf 56630151012359) (lf 1925227)) (node (node (lf 7896026205551489900678) (lf 86871619387416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 7084346957107568115856) (lf 5436465223) (lf 2023603)) (node (node (lf 7010483411371519295630) (lf 105564391079976) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115288703129) (lf 1108007568553853078) (lf 1126035162746568894)))) (node (node (node (node (lf 1597575) (lf 3490055) (lf 1597575) (lf 1597575)) (node (lf 35736342700049) (lf 126455917625396) (lf 35736342700049) (lf 35736342700049)) (lf 12685107355) (lf 16980336853)) (node (node (lf 42333143932933) (lf 3244349) (lf 42333143932933) (lf 42333143932933)) (node (lf 100617059360903) (lf 15772418144) (lf 100617059360903) (lf 100617059360903)) (lf 4362592317) (lf 128108474179749)) (node (node (lf 117110136316053) (lf 3309933) (lf 117110136316053) (lf 117110136316053)) (lf 15906349229) (lf 14027366537) (lf 139104127590573)) (node (node (lf 828750302635278472) (lf 98966515908636) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363716796102272647188) (lf 1513254010252525584) (lf 7986667575))) (node (node (node (lf 13221568645) (lf 3408153) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454609) (lf 138550679928886) (lf 123708011454609) (lf 123708011454609)) (lf 33538661785629) (lf 1826911)) (node (node (lf 783713206245908614) (lf 3293509) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318121824421) (lf 138555109113976) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305118384) (lf 131407143297191)) (node (node (lf 47830433718279) (lf 3424633) (lf 47830433718279) (lf 47830433718279)) (lf 12819226791) (lf 12175328519692063703106) (lf 16040927441)) (node (node (lf 1286173) (lf 98966650126366) (lf 1286173) (lf 1286173)) (lf 11437512784544503578662) (lf 5839151123) (lf 136905708339384))) (node (node (node (lf 11208302727) (lf 3211559) (lf 11208302727) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 15033172035) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103915996946589) (lf 14967070935)) (node (node (lf 5570207763) (lf 3473751) (lf 5570207763) (lf 5570207763)) (lf 8560118009301034107016) (lf 1459208065340948484) (lf 15638257833)) (node (node (lf 118207768879239) (lf 86871082516496) (lf 118207768879239) (lf 118207768879239)) (lf 106114751783057) (lf 7315496973) (lf 974931)) (node (node (lf 52228882882575) (lf 12885426211) (lf 52228882882575) (lf 52228882882575)) (lf 9076653868811560468630) (lf 103367511432038939215151174) (lf 14020088513050675347516))) (node (node (node (lf 92919001325703) (lf 3244337) (lf 92919001325703) (lf 92919001325703)) (node (lf 1368103) (lf 15302557796) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 15101321377)) (node (node (lf 15944596496389) (lf 3440993) (lf 15944596496389) (lf 15944596496389)) (lf 1417261) (lf 14430101703) (lf 1007723)) (node (node (lf 10330320810210796666888) (lf 100065759117336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187603) (lf 7449731143) (lf 1859795)) (node (node (lf 1318945) (lf 117659019165736) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 66526426882073) (lf 8120967233)))) (node (node (node (node (lf 872488965) (lf 3162383) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 138550545711156) (lf 106113677910169) (lf 106113677910169)) (lf 12550824091) (lf 16980386005)) (node (node (lf 112711552835717) (lf 3277119) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035923583082487942) (lf 15301697636) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11806208975238779502624) (lf 1044961022799544484)) (node (node (lf 7822122132367603810436) (lf 3244399) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719399) (lf 1044949476048404616) (lf 1648378493627121710)) (node (node (lf 50029859676187) (lf 13087506460) (lf 50029859676187) (lf 50029859676187)) (lf 99517816152213) (lf 15101206735) (lf 16712130743))) (node (node (node (lf 13221666949) (lf 3244315) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 117660629778496) (lf 303139) (lf 303139)) (lf 106115557187765) (lf 53332690001951)) (node (node (lf 1187857) (lf 3260743) (lf 1187857) (lf 1187857)) (lf 101716705222821) (lf 869298094524989600) (lf 9076870068535266164902)) (node (node (lf 30238650327047) (lf 3539321) (lf 30238650327047) (lf 30238650327047)) (lf 16040583343) (lf 1925325) (lf 130857723298000)) (node (node (lf 10477894764999764770828) (lf 13087522846) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 93696104730988573316399126) (lf 14295916691) (lf 8255135803))) (node (node (node (lf 13355835527) (lf 3457321) (lf 13355835527) (lf 13355835527)) (node (lf 125905692598437) (lf 15435874371) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 122609976598687)) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (lf 876589) (lf 15369674949) (lf 1908965)) (node (node (lf 118209782145171) (lf 14228258832) (lf 118209782145171) (lf 118209782145171)) (lf 11879686313) (lf 14027432077) (lf 1007667)) (node (node (lf 86441664369572614550798350) (lf 15033172003) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136901614297269) (lf 103367511432038939215052822) (lf 16577847487))) (node (node (node (lf 9731907717) (lf 3391797) (lf 9731907717) (lf 9731907717)) (node (lf 56628540153895) (lf 16644735096) (lf 56628540153895) (lf 56628540153895)) (lf 12953575607) (lf 6913040483)) (node (node (lf 10182728842672787832836) (lf 3375461) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7315267629) (lf 14430036103) (lf 2056427)) (node (node (lf 10330573015638421454856) (lf 14228324376) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12282405043) (lf 14027448519) (lf 8389599349)) (node (node (lf 53328528793629) (lf 11275165736) (lf 53328528793629) (lf 53328528793629)) (lf 136901614182553) (lf 6376087579) (lf 3187075))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 53330676293663) (lf 105565196386356) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 1794203)) (node (node (lf 11342585993) (lf 3359031) (lf 11342585993) (lf 11342585993)) (node (lf 88859811120685952352403462) (lf 14362173526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819325111) (lf 107598678076773038304280644)) (node (node (lf 99516339626131) (lf 3408231) (lf 99516339626131) (lf 99516339626131)) (lf 90673421238059478307602444) (lf 8486466157489704943750) (lf 13429788191944845393964)) (node (node (lf 101715631349911) (lf 10201423896) (lf 101715631349911) (lf 101715631349911)) (lf 12550824083) (lf 13893165199) (lf 7852564533))) (node (node (node (lf 2483134469) (lf 3457297) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893785) (lf 117659958689846) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504349) (lf 16980287693)) (node (node (lf 25840603766799) (lf 3440961) (lf 25840603766799) (lf 25840603766799)) (node (lf 22542605918217) (lf 15772467302) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389089) (lf 56631493189671)) (node (node (lf 17044108140563) (lf 3359091) (lf 17044108140563) (lf 17044108140563)) (lf 7449468967) (lf 630851) (lf 1958063)) (node (node (lf 87421711769747) (lf 126454307012636) (lf 87421711769747) (lf 87421711769747)) (lf 828761849185206420) (lf 15101206733) (lf 16577781943))) (node (node (node (lf 4764852231) (lf 3408159) (lf 4764852231) (lf 4764852231)) (node (lf 29140078370853) (lf 15772155968) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 15101321435)) (node (node (lf 6493974569610265067656) (lf 3293515) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 128104447385737) (lf 811075) (lf 66527500754985)) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (lf 26941189333009) (lf 1925339) (lf 129757943038128)) (node (node (lf 10805813397) (lf 126454441230366) (lf 10805813397) (lf 10805813397)) (lf 105015642841239) (lf 14295802005) (lf 2056411))) (node (node (node (lf 22541129293831) (lf 3244331) (lf 22541129293831) (lf 22541129293831)) (node (lf 125906229502117) (lf 1925315) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211759) (lf 6510338137)) (node (node (lf 12013756563) (lf 3211615) (lf 12013756563) (lf 12013756563)) (lf 1433773) (lf 8412670172895966150788) (lf 16712016041)) (node (node (lf 6715326495144419672198) (lf 136349106503696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953460905) (lf 1679501) (lf 2056439)) (node (node (lf 122606352326807) (lf 16912449571) (lf 122606352326807) (lf 122606352326807)) (lf 136901614297257) (lf 999917328870719638) (lf 137455464071358)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 35736342732817) (lf 117659824472116) (lf 35736342732817) (lf 35736342732817)) (lf 94905178124558541550665754) (lf 15101288661)) (node (node (lf 15944059559941) (lf 3522871) (lf 15944059559941) (lf 15944059559941)) (node (lf 100616656707719) (lf 125359358771296) (lf 100616656707719) (lf 100616656707719)) (lf 12819226783) (lf 107598678076773038304034852)) (node (node (lf 117108525703317) (lf 3178861) (lf 117108525703317) (lf 117108525703317)) (lf 12684992677) (lf 14027382921) (lf 16980484301)) (node (node (lf 720660063086346376) (lf 86871887822876) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 1712209) (lf 8121147447))) (node (node (node (lf 4630814725) (lf 3227927) (lf 4630814725) (lf 4630814725)) (node (lf 106113677861009) (lf 12214689846) (lf 106113677861009) (lf 106113677861009)) (lf 68723839311925) (lf 1008926177527169180)) (node (node (lf 87420906365063) (lf 3195205) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920940888539839889416) (lf 16644923512) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115557105825) (lf 108203214755541699262988326)) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 876623) (lf 16040960233)) (node (node (lf 981886983952629915) (lf 138548935098396) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307680295) (lf 15101206673) (lf 13872496543863466164312))) (node (node (node (lf 79187223900077411688054791) (lf 3195173) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 55528088969221) (lf 1736899) (lf 55528088969221) (lf 55528088969221)) (lf 106115557073053) (lf 15101321423)) (node (node (lf 7674638256168252833928) (lf 3244369) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560081976655523119240) (lf 1859779) (lf 128108608659625)) (node (node (lf 100615985504407) (lf 3309953) (lf 100615985504407) (lf 100615985504407)) (lf 11215908654132681342992) (lf 7315529805) (lf 958515)) (node (node (lf 1302559) (lf 11274616867) (lf 1302559) (lf 1302559)) (lf 9076653869361651925142) (lf 48934106488855) (lf 8389615725))) (node (node (node (lf 9739988966106397196292) (lf 3391789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026915284316102788) (lf 16913031292) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 11732417495893935570990) (lf 6510288929)) (node (node (lf 15944596496403) (lf 3342687) (lf 15944596496403) (lf 15944596496403)) (lf 1925295) (lf 56630687883271) (lf 893035)) (node (node (lf 7896026205551422750854) (lf 10200834072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466419) (lf 7449747535) (lf 2056419)) (node (node (lf 8191075032088930599054) (lf 11274838056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136902151184565) (lf 9076798001593970114710) (lf 8389599329)))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 53328528744465) (lf 12080472116) (lf 53328528744465) (lf 53328528744465)) (lf 16845873339) (lf 14698586269)) (node (node (lf 9887797121270329483268) (lf 3162431) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (lf 4362592305) (lf 130307497435301)) (node (node (lf 117110136348821) (lf 3342701) (lf 117110136348821) (lf 117110136348821)) (lf 15906218125) (lf 15637979273) (lf 130307497500845)) (node (node (lf 828750302635262088) (lf 100066027552796) (lf 828750302635262088) (lf 828750302635262088)) (lf 93091568025196665124454420) (lf 15101206735) (lf 2040055))) (node (node (node (lf 11074117765) (lf 3473689) (lf 11074117765) (lf 11074117765)) (node (lf 7084274890716363292816) (lf 12885450816) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 53332690034775)) (node (node (lf 927828394321764486) (lf 3342661) (lf 927828394321764486) (lf 927828394321764486)) (lf 92919941079177) (lf 869299194305118368) (lf 9076870068535266394310)) (node (node (lf 47832447000599) (lf 3449251) (lf 47832447000599) (lf 47832447000599)) (lf 11745419407) (lf 1695949) (lf 16040927409)) (node (node (lf 33537051025429) (lf 100066161770526) (lf 33537051025429) (lf 33537051025429)) (lf 11437512784544503578646) (lf 6107586579) (lf 16712007864))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 15033983072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (lf 385069) (lf 14295867589) (lf 16712016103)) (node (node (lf 118209782161559) (lf 9663963152) (lf 118209782161559) (lf 118209782161559)) (lf 12953460911) (lf 14027432133) (lf 974899)) (node (node (lf 86440483642843358226989070) (lf 1597475) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115288719541) (lf 103366625961301253300994070) (lf 16980484285))) (node (node (node (lf 10268778631) (lf 3260721) (lf 10268778631) (lf 10268778631)) (node (lf 30239724216359) (lf 15436775526) (lf 30239724216359) (lf 30239724216359)) (lf 12953575611) (lf 15101206689)) (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (lf 3288703013) (lf 15503843527) (lf 1941739)) (node (node (lf 84628054144109948558278664) (lf 105563317338136) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3959873587) (lf 5302181903) (lf 1859763)) (node (node (lf 18144022470681) (lf 123156577386536) (lf 18144022470681) (lf 18144022470681)) (lf 106115288604825) (lf 66526963769369) (lf 211114555015232)))) (node (node (node (node (lf 1409359877) (lf 3244303) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 105565330604086) (lf 123705863954585) (lf 123705863954585)) (lf 16845856923) (lf 15101239453)) (node (node (lf 918820095555379332) (lf 3309887) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1035927981128999046) (lf 15772450916) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 106115691421881) (lf 1062975421309026468)) (node (node (lf 7822230220957885309074) (lf 3260783) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4228259887) (lf 127556637982856) (lf 1958119)) (node (node (lf 50029859659795) (lf 14228357148) (lf 50029859659795) (lf 50029859659795)) (lf 103916265447589) (lf 14027448465) (lf 2023655))) (node (node (node (lf 13221798021) (lf 3391773) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 123158187999296) (lf 319523) (lf 319523)) (lf 106115557187741) (lf 53332689936415)) (node (node (lf 44533509398543) (lf 3342663) (lf 44533509398543) (lf 44533509398543)) (lf 97318121808009) (lf 1597507) (lf 9076870067985174806694)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (lf 16040452239) (lf 1695939) (lf 130857723297968)) (node (node (lf 10478020867438799962132) (lf 14228373534) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 101717107957911) (lf 14698602707) (lf 13946297033705294348346))) (node (node (node (lf 11208417415) (lf 3506473) (lf 11208417415) (lf 11208417415)) (node (lf 99517145063557) (lf 15436636262) (lf 99517145063557) (lf 99517145063557)) (lf 9298023808194401632412) (lf 14967038111)) (node (node (lf 14161191059) (lf 3391835) (lf 14161191059) (lf 14161191059)) (lf 385059) (lf 14295801989) (lf 15638241449)) (node (node (lf 100615985488007) (lf 117657408552976) (lf 100615985488007) (lf 100615985488007)) (lf 106114751766673) (lf 1679557) (lf 811091)) (node (node (lf 86441664369572614550765582) (lf 15301640227) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115288719529) (lf 103367511432038389123694614) (lf 16577716415))) (node (node (node (lf 92919001325701) (lf 3424565) (lf 92919001325701) (lf 92919001325701)) (node (lf 56627600613383) (lf 16913170556) (lf 56627600613383) (lf 56627600613383)) (lf 106115691307167) (lf 15504023779)) (node (node (lf 10182836931262867980292) (lf 3391845) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094009381) (lf 15503777927) (lf 1941613)) (node (node (lf 10330573015638421438472) (lf 117657945423896) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12550840499) (lf 14966989007) (lf 8121131109)) (node (node (lf 18144022437905) (lf 15771959336) (lf 18144022437905) (lf 18144022437905)) (lf 9150449853405433594008) (lf 12765696389844703002650) (lf 3195139))))) (node (node (node (node (node (lf 286739) (lf 3293443) (lf 286739) (lf 286739)) (node (lf 18143888220177) (lf 12080144436) (lf 18143888220177) (lf 18143888220177)) (lf 4228358203) (lf 16846151899)) (node (node (lf 11342651529) (lf 3408183) (lf 11342651529) (lf 11342651529)) (node (lf 100617059377319) (lf 15772336214) (lf 100617059377319) (lf 100617059377319)) (lf 12819325087) (lf 107598678076773038304280612)) (node (node (lf 117108525670547) (lf 3457383) (lf 117108525670547) (lf 117108525670547)) (lf 11879686309) (lf 14027382981) (lf 16980484325)) (node (node (lf 88520954912905) (lf 15771828248) (lf 88520954912905) (lf 88520954912905)) (lf 837769598330101906) (lf 16040845519) (lf 2023543))) (node (node (node (lf 4630618117) (lf 3522833) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938201) (lf 123157516910646) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860085) (lf 14295867549)) (node (node (lf 43432789794823) (lf 3522881) (lf 43432789794823) (lf 43432789794823)) (node (lf 26940786663433) (lf 136354877866086) (lf 26940786663433) (lf 26940786663433)) (lf 106115691323553) (lf 108203214782563847118798918)) (node (node (lf 30238247673875) (lf 3391859) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 745549) (lf 16040714415)) (node (node (lf 102815008792731) (lf 10469859356) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 1843409) (lf 16577650871))) (node (node (node (lf 2617434119) (lf 3490079) (lf 2617434119) (lf 2617434119)) (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138605) (lf 123710025162959)) (node (node (lf 7674566190327676371080) (lf 3342667) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 128105521160329) (lf 1614019) (lf 66527500738601)) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 1053962173398220994) (lf 974965)) (node (node (lf 103914654638221) (lf 15771877406) (lf 103914654638221) (lf 103914654638221)) (lf 105015642742935) (lf 117112082825364) (lf 2056379))) (node (node (node (lf 22541666164743) (lf 3260715) (lf 22541666164743) (lf 22541666164743)) (node (lf 125905692565637) (lf 16643981379) (lf 125905692565637) (lf 125905692565637)) (lf 35738356211743) (lf 6510338129)) (node (node (lf 14161240211) (lf 3244383) (lf 14161240211) (lf 14161240211)) (lf 1532077) (lf 1630279) (lf 1908905)) (node (node (lf 7895918115861830975622) (lf 138548129792016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879653521) (lf 15906480269) (lf 2023651)) (node (node (lf 105014166282383) (lf 98967321215016) (lf 105014166282383) (lf 105014166282383)) (lf 136901614297241) (lf 1108007568553951382) (lf 137454927200446)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 53328528777233) (lf 123157382692916) (lf 53328528777233) (lf 53328528777233)) (lf 12819341499) (lf 16980386011)) (node (node (lf 24740957921293) (lf 3359035) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875314855) (lf 126458870415456) (lf 127005875314855) (lf 127005875314855)) (lf 7084410014100092207262) (lf 130307766132933)) (node (node (lf 99516071190661) (lf 3195245) (lf 99516071190661) (lf 99516071190661)) (lf 11611185293) (lf 15637995657) (lf 16980484269)) (node (node (lf 828750302635278484) (lf 10469269532) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363716799950764785700) (lf 53331750412305) (lf 7986798679))) (node (node (node (lf 10000343173) (lf 3277079) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 15772074038) (lf 123705863905425) (lf 123705863905425)) (lf 35738221912093) (lf 1135030266031079580)) (node (node (lf 96216999387271) (lf 3227973) (lf 96216999387271) (lf 96216999387271)) (node (lf 10920940892388331929608) (lf 16912449643) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 106115288670369) (lf 108203214782563847118569510)) (node (node (lf 47830836387863) (lf 3375481) (lf 47830836387863) (lf 47830836387863)) (lf 11879702671) (lf 745539) (lf 16040960209)) (node (node (lf 981886983818403986) (lf 10603487262) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307581975) (lf 1728595) (lf 16712122600))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9597689991) (lf 9597689991)) (node (lf 55528894341157) (lf 14362001475) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 123710025097375)) (node (node (lf 1543675923) (lf 3359063) (lf 1543675923) (lf 1543675923)) (lf 8560118005452542083208) (lf 1613893) (lf 16712016103)) (node (node (lf 118208171548823) (lf 3342721) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 5436448781) (lf 1007735)) (node (node (lf 17044242358287) (lf 12080021539) (lf 17044242358287) (lf 17044242358287)) (lf 9076626847213796245654) (lf 52232641470535) (lf 8389615677))) (node (node (node (lf 9740061023700435124228) (lf 3178801) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026919682362613892) (lf 14363033686) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 11732417495893935505438) (lf 12986944728738332016672)) (node (node (lf 29138736029715) (lf 3375457) (lf 29138736029715) (lf 29138736029715)) (lf 1925307) (lf 12027664488512300269574) (lf 909419)) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 5436465167) (lf 2056403)) (node (node (lf 8191210140627843072142) (lf 13087604776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 101716973658265) (lf 66526963769431) (lf 8389599297)))) (node (node (node (node (lf 106662426886276) (lf 3178765) (lf 106662426886276) (lf 106662426886276)) (node (lf 53330676293657) (lf 15772057652) (lf 53330676293657) (lf 53330676293657)) (lf 12819325083) (lf 16980336797)) (node (node (lf 86321394720901) (lf 3211583) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005875298439) (lf 138553498501216) (lf 127005875298439) (lf 127005875298439)) (lf 4362575921) (lf 1062977070778040516)) (node (node (lf 117110136283269) (lf 3162479) (lf 117110136283269) (lf 117110136283269)) (lf 8707709976289488437388) (lf 127557309087940) (lf 9298226494919463764140)) (node (node (lf 17044376608787) (lf 105563585773596) (lf 17044376608787) (lf 17044376608787)) (lf 11363716799950764670996) (lf 1712335) (lf 16712130791))) (node (node (node (lf 13221601413) (lf 3490073) (lf 13221601413) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 13087801408) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810909) (lf 53332690034719)) (node (node (lf 927837190414786694) (lf 3162439) (lf 927837190414786694) (lf 927837190414786694)) (lf 128104447402149) (lf 869299194305052832) (lf 9076870068535266394278)) (node (node (lf 30238650327059) (lf 3473785) (lf 30238650327059) (lf 30238650327059)) (lf 16040452263) (lf 1679555) (lf 15906709681)) (node (node (lf 33537050976269) (lf 105563719991326) (lf 33537050976269) (lf 33537050976269)) (lf 11437512780695877238806) (lf 14430150867) (lf 2056315))) (node (node (node (lf 10134610055) (lf 3375401) (lf 10134610055) (lf 10134610055)) (node (lf 99517413531813) (lf 15301640259) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 14967070879)) (node (node (lf 10134659219) (lf 3539287) (lf 10134659219) (lf 10134659219)) (lf 368675) (lf 15369609413) (lf 15638257833)) (node (node (lf 100615985488019) (lf 100065222246416) (lf 100615985488019) (lf 100615985488019)) (lf 11879702673) (lf 1712333) (lf 1007715)) (node (node (lf 86441664234464075638292494) (lf 1736739) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 101717107974313) (lf 103367511432038939215151126) (lf 139105000063164))) (node (node (node (lf 11342520455) (lf 3326257) (lf 11342520455) (lf 11342520455)) (node (lf 56628003282983) (lf 1736811) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 123709957996704)) (node (node (lf 29138736029701) (lf 3514795) (lf 29138736029701) (lf 29138736029701)) (lf 4094042157) (lf 13893165191) (lf 1958123)) (node (node (lf 10330573015638421454868) (lf 10201096216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3691405331) (lf 7449862223) (lf 1728691)) (node (node (lf 18144022470673) (lf 125355600674856) (lf 18144022470673) (lf 18144022470673)) (lf 136902151184553) (lf 1549291054346977304) (lf 211114554818624)))) (node (node (node (node (lf 2483101701) (lf 3260687) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910161) (lf 12214362166) (lf 106113677910161) (lf 106113677910161)) (lf 9224227824150620029082) (lf 16980385997)) (node (node (lf 918828892453707908) (lf 3350935) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1035927981531652230) (lf 136354743648356) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691421873) (lf 1062977070777794724)) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288719375) (lf 127557309087880) (lf 16040911055)) (node (node (lf 50031738740763) (lf 117658213859356) (lf 50031738740763) (lf 50031738740763)) (lf 101716973625493) (lf 15101206733) (lf 2023639))) (node (node (node (lf 1105927) (lf 3490077) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 125357211287616) (lf 417827) (lf 417827)) (lf 139101174472891) (lf 52232909938719)) (node (node (lf 82209907356971112272592904) (lf 3162443) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 128104984289445) (lf 565315) (lf 1908841)) (node (node (lf 47832446984199) (lf 3195259) (lf 47832446984199) (lf 47832446984199)) (lf 8781505959783715618958) (lf 1794255) (lf 1071986469257216176)) (node (node (lf 10478020867438799962124) (lf 117658348077086) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 105015777091751) (lf 14430134419) (lf 2072827))) (node (node (node (lf 13355901063) (lf 3522857) (lf 13355901063) (lf 13355901063)) (node (lf 125906229469349) (lf 876611) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 14966972575)) (node (node (lf 10403111059) (lf 3490139) (lf 10403111059) (lf 10403111059)) (lf 483375) (lf 15369543813) (lf 16712016101)) (node (node (lf 118208171532423) (lf 123154966773776) (lf 118208171532423) (lf 118208171532423)) (lf 12953460909) (lf 15906480325) (lf 811059)) (node (node (lf 88521357615255) (lf 15435874339) (lf 88521357615255) (lf 88521357615255)) (lf 106115288719513) (lf 122609976631447) (lf 16040845503))) (node (node (node (lf 10268778629) (lf 3473717) (lf 10268778629) (lf 10268778629)) (node (lf 56628540203047) (lf 123159664394326) (lf 56628540203047) (lf 56628540203047)) (lf 12953575599) (lf 1053968771944571074)) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (lf 7315234853) (lf 127008023109831) (lf 68726792429645)) (node (node (lf 88520954929301) (lf 123155503644696) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 16040730831) (lf 8121131061)) (node (node (lf 35736342749209) (lf 136350717116456) (lf 35736342749209) (lf 35736342749209)) (lf 9150418326558640242840) (lf 1827035) (lf 3227907))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342732825) (lf 13087703092) (lf 35736342732825) (lf 35736342732825)) (lf 4228341787) (lf 14967070875)) (node (node (lf 6198790635083801870468) (lf 3473719) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 136353804124246) (lf 96218610196615) (lf 96218610196615)) (lf 12819292335) (lf 107598678058756990325784612)) (node (node (lf 117110136283283) (lf 3506535) (lf 117110136283283) (lf 117110136283283)) (lf 12685025453) (lf 15637995717) (lf 15906676941)) (node (node (lf 101715631349909) (lf 136349643374616) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 14966972559) (lf 8121147495))) (node (node (node (lf 2483200005) (lf 3277077) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893777) (lf 125356540198966) (lf 106113677893777) (lf 106113677893777)) (lf 35738221977645) (lf 16980287645)) (node (node (lf 9961593105863934074886) (lf 3547567) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 26940786647049) (lf 138553901154406) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171377) (lf 108203214782563847118798886)) (node (node (lf 47830433718291) (lf 3506547) (lf 47830433718291) (lf 47830433718291)) (lf 7449468943) (lf 647235) (lf 16040911055)) (node (node (lf 102815008776339) (lf 15771861020) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 15101206673) (lf 2039929))) (node (node (node (lf 4764917767) (lf 3522847) (lf 4764917767) (lf 4764917767)) (node (lf 29139809902597) (lf 138551351017536) (lf 29139809902597) (lf 29139809902597)) (lf 106115557138589) (lf 15101321431)) (node (node (lf 7674638247921714299016) (lf 3178833) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6789194545579406164104) (lf 1630403) (lf 15638257893)) (node (node (lf 118207768879251) (lf 3178881) (lf 118207768879251) (lf 118207768879251)) (lf 26941055115281) (lf 1679437) (lf 958563)) (node (node (lf 12684861589) (lf 136350046027806) (lf 12684861589) (lf 12684861589)) (lf 7010591510958326464662) (lf 1761367) (lf 16846119099))) (node (node (node (lf 22541666164741) (lf 3309867) (lf 22541666164741) (lf 22541666164741)) (node (lf 125906229436549) (lf 16644595832) (lf 125906229436549) (lf 125906229436549)) (lf 34638576148511) (lf 6510338081)) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1925293) (lf 56630687948871) (lf 16712016041)) (node (node (lf 7896026205551489900690) (lf 85772107743256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12953460881) (lf 1695823) (lf 2023635)) (node (node (lf 122606218076311) (lf 100066832859176) (lf 122606218076311) (lf 122606218076311)) (lf 106115288703145) (lf 1108003719927611542) (lf 135255903944894)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 125356405981236) (lf 53330676293661) (lf 53330676293661)) (lf 12685107379) (lf 15101288605)) (node (node (lf 42333143965709) (lf 3440955) (lf 42333143965709) (lf 42333143965709)) (node (lf 127004935774343) (lf 15033262176) (lf 127004935774343) (lf 127004935774343)) (lf 1581121) (lf 130307766132901)) (node (node (lf 117108257235077) (lf 3244397) (lf 117108257235077) (lf 117108257235077)) (lf 15906218149) (lf 15638077637) (lf 15906480301)) (node (node (lf 828746454143238280) (lf 92369446043676) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363716799950764785684) (lf 53331750395921) (lf 7986798647))) (node (node (node (lf 11074084997) (lf 3375385) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 136351656640566) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 1135026967093543068)) (node (node (lf 96217938927759) (lf 3260741) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920940892388331913224) (lf 16913358972) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 7121298999747529801888) (lf 108203214782563297027211302)) (node (node (lf 30238247673863) (lf 3408249) (lf 30238247673863) (lf 30238247673863)) (lf 16040468655) (lf 876635) (lf 16040960177)) (node (node (lf 981886983952621714) (lf 92369580261406) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437260579116744491030) (lf 6107619411) (lf 16712122552))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (node (lf 55528894275589) (lf 14362894422) (lf 55528894275589) (lf 55528894275589)) (lf 139101174472861) (lf 15101321375)) (node (node (lf 1812111379) (lf 3408215) (lf 1812111379) (lf 1812111379)) (lf 8560118009301034123400) (lf 55530505150469) (lf 1908967)) (node (node (lf 100615582834823) (lf 85771570872336) (lf 100615582834823) (lf 100615582834823)) (lf 11879702697) (lf 7315497029) (lf 974947)) (node (node (lf 34636696870935) (lf 12214255651) (lf 34636696870935) (lf 34636696870935)) (lf 9076653869361651826838) (lf 47834326425623) (lf 8389500989))) (node (node (node (lf 9731907719) (lf 3211569) (lf 9731907719) (lf 9731907719)) (node (lf 1026919682631049348) (lf 15034122336) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691405495) (lf 15101321425)) (node (node (lf 29139004465171) (lf 3408225) (lf 29139004465171) (lf 29139004465171)) (lf 128655344124076) (lf 12027736546106338197510) (lf 876643)) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 6375989319) (lf 2056371)) (node (node (lf 8191210140077751713934) (lf 14228455464) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136901614280873) (lf 53332287348761) (lf 8389402689)))) (node (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 106113677910173) (lf 136351522422836) (lf 106113677910173) (lf 106113677910173)) (lf 16845889723) (lf 15101239501)) (node (node (lf 95118293082253) (lf 3244351) (lf 95118293082253) (lf 95118293082253)) (node (lf 819750800968704134) (lf 126459138850916) (lf 819750800968704134) (lf 819750800968704134)) (lf 4362575905) (lf 1062977070778040484)) (node (node (lf 6641530511650192507012) (lf 3211631) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1433647) (lf 114362498449544) (lf 1957999)) (node (node (lf 32437673631771) (lf 10469531676) (lf 32437673631771) (lf 32437673631771)) (lf 103915996995749) (lf 14027448465) (lf 16712130775))) (node (node (node (lf 11074183301) (lf 3522841) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773776) (lf 14228652096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714830349899919687724) (lf 53332690001999)) (node (node (lf 927837191354310790) (lf 3211591) (lf 927837191354310790) (lf 927837191354310790)) (lf 101716705222823) (lf 869299194036617376) (lf 9076843046387410583718)) (node (node (lf 47832446984211) (lf 3506553) (lf 47832446984211) (lf 47832446984211)) (lf 12819226767) (lf 1794253) (lf 15906513073)) (node (node (lf 85835946946058649289785356) (lf 10603749406) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11437512784544503480342) (lf 14698586323) (lf 8389615707))) (node (node (node (lf 11208351879) (lf 3408169) (lf 11208351879) (lf 11208351879)) (node (lf 95119098552453) (lf 15302418532) (lf 95119098552453) (lf 95119098552453)) (lf 139100905906333) (lf 14967038159)) (node (node (lf 10403094675) (lf 3178841) (lf 10403094675) (lf 10403094675)) (lf 483373) (lf 13758931077) (lf 16712016101)) (node (node (lf 118208171532435) (lf 13087408144) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766697) (lf 15906513101) (lf 1007699)) (node (node (lf 86441664369572614550798358) (lf 14362001443) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107974297) (lf 103367511405016791359471638) (lf 16846282975))) (node (node (node (lf 92918464454789) (lf 3375413) (lf 92918464454789) (lf 92918464454789)) (node (lf 30239321546759) (lf 1925332) (lf 30239321546759) (lf 30239321546759)) (lf 106115691372703) (lf 1859683)) (node (node (lf 29139004465157) (lf 3539297) (lf 29139004465157) (lf 29139004465157)) (lf 3288702989) (lf 15503909063) (lf 1925347)) (node (node (lf 10330573011789929414664) (lf 13087473688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959840787) (lf 6375989263) (lf 1126035161941164210)) (node (node (lf 35736342749213) (lf 126455112319016) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184537) (lf 8255168603) (lf 3162371)))) (node (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954577) (lf 13087719478) (lf 123705863954577) (lf 123705863954577)) (lf 1548349) (lf 15101173917)) (node (node (lf 1171471) (lf 3375425) (lf 1171471) (lf 1171471)) (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 1892455)) (node (node (lf 7822230220957885309060) (lf 3342703) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449485359) (lf 127557309071496) (lf 16040911023)) (node (node (lf 10404369013426366930962) (lf 123155772080156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 846777897163571364) (lf 1712333) (lf 2023607))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 811043) (lf 126456722931776) (lf 811043) (lf 811043)) (lf 103916399665309) (lf 12913148743045081579550)) (node (node (lf 82209907429036952849072136) (lf 3195211) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101716168319113) (lf 581699) (lf 66527500755045)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450033) (lf 1925327) (lf 130857723101360)) (node (node (lf 10478020867438799912972) (lf 123155906297886) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 105015777091735) (lf 14698569875) (lf 16980599003))) (node (node (node (lf 13356032135) (lf 3162411) (lf 13356032135) (lf 13356032135)) (node (lf 125905424130181) (lf 1925187) (lf 125905424130181) (lf 125905424130181)) (lf 1564735) (lf 8265145767599913156766)) (node (node (lf 12013723795) (lf 3539291) (lf 12013723795) (lf 12013723795)) (lf 876591) (lf 125908377247941) (lf 15638241449)) (node (node (lf 118209782210711) (lf 126453501706256) (lf 118209782210711) (lf 118209782210711)) (lf 11879686289) (lf 13758931085) (lf 679987)) (node (node (lf 105014166282395) (lf 1925155) (lf 105014166282395) (lf 105014166282395)) (lf 136902151184567) (lf 122609976533143) (lf 137455464202462))) (node (node (node (lf 11342520453) (lf 3506485) (lf 11342520453) (lf 11342520453)) (node (lf 56628540137479) (lf 125358687682646) (lf 56628540137479) (lf 56628540137479)) (lf 12953575583) (lf 1876069)) (node (node (lf 99516071190675) (lf 3539301) (lf 99516071190675) (lf 99516071190675)) (lf 7315365933) (lf 118211393151111) (lf 68726792429613)) (node (node (lf 101715094462613) (lf 125354526933016) (lf 101715094462613) (lf 101715094462613)) (lf 12550856883) (lf 14966972615) (lf 8389566565)) (node (node (lf 53328528793625) (lf 138549740404776) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433495704) (lf 1794259) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ba378c6f10f75 0x26a23ddca6d0bda 0x1da41e74ab38c4e 0xde41e543c7878e) (w 0x11cc23e82ee879f 0x23ee4a188fa956b 0x174e2ec87510ba5 0x5e4417880f119a)) (q (w 0x174a2ecc6390bde 0xe8255bc6390bde 0x2aee2238ab987d2 0x2af63ce86570bc1) (w 0xed2466c9451199 0x220a55fc6ab0eba 0x2b0e4178ac1928a 0x2b161b681750766))) (q (q (w 0x1f7a4a0c9431281 0x1752563c7670eda 0xeca564c7530ebe 0x2b3609d8acb86da) (w 0x534567c79d0bc9 0x2b4e09d85d695a3 0x178e2f187670bd1 0x171256ac64509e2)) (q (w 0x2b6608a8ad789b6 0x3cc1c74adb8eda 0x2ade0968ab695bb 0x2b7e52283f913d1) (w 0x2b8650c8705141d 0x2b8e53d870514e1 0x2b961f683e913d1 0x2b9e238847b05dd)))) (q (q (q (w 0x1a92574c2190321 0x250c41d4aeb8cf2 0x271c1108a449077 0x250c4504aed9526) (w 0x2bc61fb8ade95df 0xcf2579c6e10f65 0x24fc45f4af58e46 0x2bc41f989fc95ef)) (q (w 0x11fc0f44adf95be 0x203c491876095e3 0xfb41f889fc9247 0x21ee499887a95f3) (w 0x2bee2da865b159d 0x234257ec47f0fc5 0x21da57fc9051242 0x2c0e1d88b019582))) (q (q (w 0x1ef423c871b0fc1 0x2724583c7a3160b 0x1eca584c9b31386 0x12241e54b0b8dce) (w 0x1af43534b0d8f3e 0x2c463828694961f 0x286a589c6df0d29 0x279a58ac9e907c2)) (q (w 0x2c5658a83dd07e6 0x25c44b683db12e5 0x23d44794b15962a 0x1264577887891e7) (w 0x2bec5434aef8716 0x13dc2f34afb94f2 0x25cc1fa8986962f 0x2bc258ccadf12da))))) (q (q (q (q (w 0xf9c4b94af18432 0x285a572cae512da 0x2be657c89e507f2 0x17a258dc7bd0fa9) (w 0x17a63ce865b09f2 0x207258ec4f90bc5 0x191c58e48039006 0x2c7e35f8a8a903b)) (q (w 0x227a590c5a50a39 0x21ec1ca4b239582 0x2bbc24c874b1146 0x228e12a82ee90f7) (w 0xbba577c7690741 0x29dc55a4b2586ae 0x2ca61b184b8964f 0xe42595c8830761))) (q (q (w 0x1d2c1c54b2d86da 0x44453c438b872a 0x1dbc3ea4395942e 0x2cc6088818e965f) (w 0x230a405c80b1079 0xb84298886711d2 0x230e39182ee907b 0x1cec21e844d0dea)) (q (w 0x1e5c3d74b338faa 0x2cde14583cc966b 0xe8259cc7990f5d 0x12c259dc10706fa) (w 0x13e400a4b3d86c6 0x2d0612a83a6967f 0x12da5a1c7230e75 0x21a25a2c21908fe)))) (q (q (q (w 0x2cb2434c2e11012 0x250c4974b039606 0x1e2c5814b4790f2 0x1e7c1e54b0386da) (w 0x95455a84b09693 0x1d743434b4b8892 0x121c38682ee969b 0x196c5684b4f8906)) (q (w 0x20ae495882a95a3 0x154e28d85530a39 0x21e25a8c30505dd 0x299c00a4b539286) (w 0x27e41f08a2a94cf 0x2d5e47a887e96ab 0xbba5acc285078d 0x1e4c3d644838906))) (q (q (w 0x28341178a0296b7 0x2cfe2638b3e96bb 0x2d7e53e822f1471 0x28ea5b0c36305a1) (w 0x24c25b1c2250446 0x251448049319266 0xf325b2c8f91267 0x1cea5b3c7670eea)) (q (w 0x219c1704b698e0a 0x86c327867490cf 0x1b5414782ce96d7 0x2dbe2ae873896db) (w 0x15fc2fe855b0a89 0x4240c94b718cea 0x26e400a4b738446 0x2dd62f685d29373)))))) (q (q (q (q (q (w 0x1b945bbc363059d 0x2dee3ca87ac96f3 0x28225bec6010eed 0x215a5bfc97907e2) (w 0x1a625c0c8791286 0x1ef43ef4b8389b2 0x2e1e49587fc970b 0xbba5c4c00710c6)) (q (w 0x23025c5c44108a6 0x2e1e2988007170e 0xe8a451c8a30745 0xdb41c6426184c2) (w 0x2e3e1bc83a2971b 0xbba5c8c36d0761 0x201a221c44308ae 0xdf407344579012))) (q (q (w 0x20261bf8776900f 0x2224469c8f511a5 0x2e5612482a89727 0x1dda5cbc37f05dd) (w 0x11bc2594b998f7e 0x15e438785449737 0x2e7626387410e76 0x2e7e3a083090e71)) (q (w 0x1c52566c7911599 0xbba5d0c739173e 0x2e4c1da4ba38f8a 0x176609685d89727) (w 0x2b9a41bc80d106d 0x85c25c84b70896 0x1ffc3fe8006974b 0x1ffe4078b2a8ffb)))) (q (q (q (w 0x2cae19883290961 0x2e9e19883290969 0x1cec3a085570e29 0x2eae03481789753) (w 0xf2a5d6c869123d 0xe7a5d7c293172e 0x203442e4bb186f2 0x222e406888a90bb)) (q (w 0x22025d9c28905dd 0x2e24170480d901a 0x218e43182e09103 0xbba460c8c10a61) (w 0x10fc1774b898872 0x104c451443f88a2 0x20c2228c6f90ede 0x215a43cc8791286))) (q (q (w 0xc2c1d048a391f6 0x2ede1b583a4976b 0x26525dcc7110d2d 0x1a5ddc2150412) (w 0x21623fbc7f90fee 0x216641987f99242 0x1f825decb930bad 0x1be45d14bbf88f2)) (q (w 0x2f0609781789747 0x17625e1c21d095d 0x11941db45d983fe 0x1ef43f04bc58f22) (w 0xedc3a983ae978f 0xede09689b2875f 0x1a625e4c36d0769 0x1d7c2eb4bcb89c2))))) (q (q (q (q (w 0x2f3e24487e8979b 0xed25e8c0f502f5 0xe3a407c80f1106 0x1d14441c83516ae) (w 0x2f4e1b583ca96af 0x21525eac4850fd1 0x1e445de4bd7928a 0x2f662da85e4977b)) (q (w 0x106620d84190eed 0x18fc2988af711c5 0x2bde3e28bd48837 0x64a5eac3330169) (w 0x11145c44bdb810a 0x2f7e185845a97bb 0xaa25f0cb01071d 0x16d42e24be390ba))) (q (q (w 0x2f9e3ae868497cb 0xfdc3d84be98722 0x1d042ab873a97d7 0x2fbe19980b697db) (w 0x9861d082611711 0x2e262eb875b0d49 0x12dc259835117b9 0x2fce182839e97e3)) (q (w 0x2fd618487d50ede 0x20f25fbc0af0191 0xc525fcc1970332 0x5925fdc35d0e56) (w 0xbba5fec00b0012 0x19142f04bff8e52 0x5642de85e69803 0x5645334c038f4a)))) (q (q (q (w 0xe9a603c05b180b 0x1f8a604c4b9060a 0x302e3d284790c8e 0x30362248aaf17b9) (w 0xbba607c12d1375 0x22aa21dc43b0896 0x9ac1cf48ab927e 0x304e172837b1823)) (q (w 0xf3260ac2290971 0x1aaa60bc05d00be 0x19ec35a4c198eb6 0x64c01783a29837) (w 0xd4c25b4c1d821a 0x12e423a843a983f 0x10ec5cd4c21896e 0x30841ae835305de))) (q (q (w 0x308e37d87d49737 0x12cc25c835d15cd 0x24164908904984b 0x19d2613c5990ce9) (w 0x191433a4c298c92 0x2f5c4804c2b8b32 0xca40a782989203 0x22025ebc3c90796)) (q (w 0x65c0ca80a10146 0x30b60fa81d703b6 0x63247ec92111f9 0x1eca617c191005a) (w 0x10345ef4c318d9a 0x12da5efc3a30742 0xd6c25c4c338652 0x2fc423e8ab517ba))))))) (q (q (q (q (q (q (w 0xd741774c358462 0x12cc25c846f08ea 0x30e614983c8986f 0xbba60ccc190bad) (w 0x69420e4c3b88de 0x1e7c23c83c8987b 0x8c41ad80c8987f 0x310e30c89789883)) (q (w 0x29ea622c41d05dd 0x16c14b4c478ef2 0x312e19883c51893 0x2aba626c7050fa9) (w 0x3a41d34c4f8faa 0x2d461958b5098a3 0x3022629c0530d6d 0xdec5a84c09888a))) (q (q (w 0x315625c83a1074e 0x1a6262bc1110b89 0x1dac3f04c598062 0x31763b9839e98b7) (w 0x315a62fc7730745 0xcbc3f04c618b6a 0x1b642d2874098c7 0x115e22b800698cb)) (q (w 0x6ec0df808d17f1 0x19042f14bf983ea 0x12dc19c873e98cf 0x191c2f14c6986a6) (w 0x31b61a98bdc98d7 0x31be23a8c330791 0x12e425b847517b9 0x31ce0888a7698e3)))) (q (q (q (w 0xa6263ac0ab0191 0x1f841e487230e36 0x121c2414c778f3e 0x31e6174845a8907) (w 0x1f8263dc2670745 0xcd41e44c7d8e2e 0x121c640c7e118ff 0xf32641c79f0f7a)) (q (w 0x32161bc83cf0662 0x30e2643c6790d4d 0x1e8c1e74c398f46 0x2ed65da83a29913) (w 0x5aa645c647159d 0x2292646c00b0012 0xca41e348a5914e 0x324624183ce991f))) (q (q (w 0x3242649c6790d55 0x1e7c1e74c918f3e 0x320c5c543cf88f2 0x2e8c3f04c9586f2) (w 0x326626c826a992f 0x1a1a64dc3a30b8a 0x1b3c28e4c9d96ca 0x3c0b34c9f8b4a)) (q (w 0x2b9c25b416782d2 0x2408c41698442 0x135434a4ca1801e 0x10f41774ca38e0e) (w 0xba422e4ca5889a 0xcbc5e34ca785c6 0x1dbc3f04ca9994a 0x11d464784b69957))))) (q (q (q (q (w 0x32b601885c4991f 0x32be3b3810f0326 0x327a423c8a7108d 0x1c8c5d14cb189f6) (w 0x28c2659c7e70fc6 0x30da65ac9c90276 0x12e2636cc7118da 0x1f8a638c44506ba)) (q (w 0x32de5d182ef090a 0x31543b786f30fa9 0x315622484b30742 0x1f963f287630fcd) (w 0x1f9e4e1813b1451 0x32e61bc837d02d5 0xc36019830d04d5 0x2f525f7c05717dd))) (q (q (w 0x131c281405780ae 0x19f6265867c8a07 0x138a2e0c4c90b81 0x1bcc38a44e3898a) (w 0x2f563cb87ac8e2b 0x2aea1e7c3d3079d 0x1bac38141098212 0xa0e11d82828e07)) (q (w 0x13b2140c23b0501 0x12fc27744ed897e 0x94611c825089df 0x134238cc6ed0e31) (w 0x8e412944d1897a 0x2aee3be8b2c84a7 0x2dca2f4c15d0bd1 0x1d45b64b2d87d2)))) (q (q (q (w 0x2c0e3be8b0296db 0x2fd25b9c13b1789 0x13145b84bc588a6 0x2ebe3d18bae96e3) (w 0x1a5cec2e71739 0x1fec0034805900a 0x1e40080068ff7 0xb82025c8110095)) (q (w 0x2184170480190be 0xb8643282e09023 0x102a181c86b0605 0x223c205485f911a) (w 0x218645e85308817 0x14c2432c8bf0a61 0x23642fd4531918a 0x223646d85fa90d7))) (q (q (w 0x17ea447c8dd0bf5 0x24943b045fb91be 0x22fe4948760917b 0x1bc23b0c9270ec1) (w 0x251442046f1927a 0x217e4a2885e9083 0xc0a435c94510d5 0x250c44643039286)) (q (w 0x22f64a188bc911b 0x20d2411c9211045 0x23d4422483591ea 0x12e47a804a908b) (w 0x20fa447c8f5111d 0x229c412483f914e 0x224e49d8892904b 0x213a40cc93b1031)))))) (q (q (q (q (q (w 0x24ec45a484f9276 0x22d649d88e0914f 0x2002462c93b1229 0x24ec43048019276) (w 0x212e49f884a90c3 0x1fea46cc93f1219 0x24fc40847fb927e 0x219649f88649023)) (q (w 0x2132378c93f0de1 0x24ac456484d9256 0x236e48e891a915b 0x21ca457c91d115d) (w 0x247445c4873923a 0x1e48e80069173 0x207a170c91d05c1 0x23a4458481f91d2))) (q (q (w 0x201647488049163 0x21d2410c89d1041 0x298c00a4875913a 0x14ee29d8014913b) (w 0x52264c4c90029 0x274c00a44c5898a 0x237e530801491bb 0x5225dc4bb0029)) (q (w 0x132c00a44c7898e 0x14d629a80148997 0x522a0c5410029 0x295c00a48e193da) (w 0x23d6525801491d3 0x52486ca350029 0x293c00a491594d6 0x247650f80149237)))) (q (q (q (w 0x52490ca5b0029 0x294c00a492592ee 0x24a65038014924f 0x52495c9570029) (w 0x4c2a240159332 0x3600685448027 0xf1a008c0110a89 0x12746544545975e)) (q (w 0x24f61f38b4a9277 0x220249fc24917d1 0x9dc07780270486 0xe3c1c6846908ce) (w 0x4ec1b68acd076a 0x12624a1c80d1116 0x119456689459646 0x9245a6838c92af))) (q (q (w 0x26660398cb092ef 0x274e214842b1355 0x91c1b8836f1101 0x147a4f6c38b071e) (w 0x281e2d286d909b2 0xe8c5da802f04d5 0x2d4c47d8976943f 0x4c53349778f06)) (q (w 0x28d6555800d0022 0x1b642d284dd0a3d 0x53c0a284c49497 0x53c0a28a66949f) (w 0x119409d83b294a7 0x296e3d186b694af 0x1a5c1bd870908b5 0x97462f83a70746))))) (q (q (q (q (w 0x168c39c4a618db6 0x192c0084a638e0e 0x116c1d04a6b8c86 0x2c8e3b787c5176a) (w 0xe8a5a5cb47071d 0x2d225a6c25d06fa 0x13342e24baf8906 0x1694372851c97d3)) (q (w 0x32a63bd8a7097eb 0x1bac17c854f1079 0x1cea65dc6850d0e 0x32fe3688cbd8e36) (w 0x2e143f183390919 0x131c28d4cc18f7a 0x330e0a2814f149e 0x2a7a662c25b0745))) (q (q (w 0x283a663c7790ef6 0x255a664c77b0efa 0xa3435a49578852 0x333623e84b69997) (w 0x30ea49dcca51276 0x12e4259835106b6 0x333e23a84b69877 0x30ee61d8ca506a2)) (q (w 0x30a49dc93b0965 0xe7a668c32b066e 0x304c1bd8cd3806e 0x2f1419582ef1827) (w 0x2f1662a84b90966 0x9d613a827b1101 0x2f1262ac7bd0fc5 0x304c1d04bc58892)))) (q (q (q (w 0xd441774c1386f6 0x184065435186b6 0xa7c120830d055e 0xd6e09287fc861b) (w 0x321a66ac0f102f5 0x8e41544cd784f2 0x55c0734cd98476 0x40c0d1837d0b7a)) (q (w 0x504003882c8347 0x4941ba83b299b7 0x57c23b83ca99bb 0x337e3d2837907a6) (w 0x2c6a670c79d18a9 0x29543418ce38df6 0x26ca672c4bd0986 0x2ec2673c47908fe))) (q (q (w 0x11fc4e34ce987a6 0x33b63288a3499d7 0x1e745e38ce10b0a 0x33c63af83b299df) (w 0x33ce07482410749 0x33d632d847f19c1 0x27267bc007104d 0x92c268455f8abe)) (q (w 0x33e63bd86830d0a 0x33ee09280eb02e9 0x19e467ec2790d55 0x41c08a84ba99ff) (w 0x340e27a85169a03 0x33ba682c55b1469 0x2af2677cb1b0ac2 0x184451a4d0789e2)))))))) (q (q (q (q (q (q (q (w 0x2012684cb1b0ac2 0x4c4864d0b81d6 0xed2686c00d0022 0x1e40654d0f84ee) (w 0x1bc63a4095812a 0x344623f84b498eb 0xf2a2cbc5970195 0x337c4c94d1387a6)) (q (w 0x5e268ac2091776 0x276a68bc0650252 0x346611c823f0d0a 0xeca1adc12f06b5) (w 0x57458e4d1b8256 0x7fc68a898a963b 0xb8444c4d158412 0xa0a68ec40508da))) (q (q (w 0x1e1c5754d1f8cf2 0x348627284f7154e 0x31d604a8c7514cd 0x55e2f4815714cd) (w 0x17f431645e995f6 0x17a62f48a8695f7 0x2c6a602c1611809 0x349655a8d238e1a)) (q (w 0xd2a693c7170e7d 0x2e1a16cc2d905be 0x2ad467042df8252 0x5ea5c3cb1b0e1a) (w 0x1141554d2981d2 0x217441b806502f2 0x34b63868ab49a57 0x2722697c48919c1)))) (q (q (q (w 0x85c6884d3199be 0x1c0c46c886e9a67 0x34d617c854b0696 0x34de430890b0e05) (w 0x34e637582f90a96 0xc6469dc0670555 0x21d4458834b09a2 0x153c38189131222)) (q (w 0x34da340c2f90d02 0x189c4dd4d378dd6 0xd2c400886c9a7b 0x3506014868a9a7f) (w 0x21862c88861118d 0x22ac43284c319f1 0xec2463c5911192 0x1a0c345875d0542))) (q (q (w 0x24bc47d89391116 0x1e8427b85e09a87 0x351e17c87029a8b 0x352626884571165) (w 0xe826a5c4bd0052 0x338a6a6c37907a6 0x1bbc67c4d4f8892 0x22ac46c8d47118e)) (q (w 0x2e126a8c5911192 0x354e51487a10e36 0xed26aac48918a9 0x20dc4458179054a) (w 0x3566014817a9aaf 0x1fec12580670d16 0x355c6adc125025e 0x351c68c8cf90eba))))) (q (q (q (q (w 0x232429688ab11b2 0x20dc3bd85911aa2 0x1e2c49788fb1272 0x35765168b869aa3) (w 0x106c473887305b1 0x9045db42d98c7e 0x23ec34288bd1abf 0x358e37786849ac3)) (q (w 0xde43bb871b0cf9 0x16d43de879d170a 0x359651b8a431436 0x1c5c38d8cd7147d) (w 0x32ca6b3c79d170a 0xf4c23c84b1088a 0xa943ae86aa9ad3 0x13dc0bc8d57154e))) (q (q (w 0x2f642f0812109ca 0x24b44998939106e 0x35a4518878b0b6a 0x35ae3ce833f0be6) (w 0x35b60b081591229 0x16d45ec8d6f95b2 0xb7e16f841a9ae3 0x12bc1e98d111365)) (q (w 0xeba20dcce7088e 0xec26b9c31b0632 0x8e41554d758636 0x8746884d778476) (w 0x1bec38d873e9af3 0x130c354868314b2 0x24bc47d84bf097a 0x3ea354c92d1266)))) (q (q (q (w 0x347c34340fb99ee 0x196c4da4cf78556 0x354e6a98a309a3f 0x1aaa6bdccdf1611) (w 0x34bc4da4047808e 0x34be6a98d7b148e 0x35f618f8319190d 0xdcc3fd812f1aad)) (q (w 0x35fe1a58d3f10de 0x33843f2871b154d 0x359e6b38a469b03 0x1eac34288fd1269) (w 0x360e3bd87870cf2 0x28ac6c2c79d1ad1 0x30341d34d879482 0x11245c34d8987a6))) (q (q (w 0x2e1e4ef89e313a2 0x321c6a382a11b05 0x35f431f87190a4a 0x1dec3d5892d1266) (w 0x15d43524d8b8f0e 0x23142b7cd8b0ade 0x21bc43688d9116a 0x24b44998d7d0696)) (q (w 0x1dec3c386790f56 0x92c2678686916b 0x18fc47282d90ffa 0x36366a38d4285b3) (w 0x1d7416c84bd0a46 0x33741d783b1025e 0x21cc1a5831b0632 0x18fc47188e711b2)))))) (q (q (q (q (q (w 0x24bc47d89391116 0x355c6a38d5a85b3 0x34fc437837311b2 0x14b4439c8370696) (w 0x351c67c4d5b8a4a 0x92c22b88b31226 0x1a1434086869b1f 0x4bc3ae8d8f0d03)) (q (w 0xc6466e83af0762 0x24e442e888b0636 0x1e2c3d5892f11f6 0x14bc6ad4d8f8ef6) (w 0xb6429685251b1e 0x1eac49788fb1272 0x363216cc77b0f16 0x5ec22b8d4b1226))) (q (q (w 0x337441b82a70496 0x1d7434089391116 0xc641d783b1025e 0x149c29588730636) (w 0x217447d82d90a42 0x1eac49c892f1116 0x1dec45a8d2f0f16 0x134216cc631170e)) (q (w 0x19c6ac452b9166 0x21cc2928d4890e7 0x18fc2908d48916b 0x21cc22b88eb116a) (w 0x1d742618d57024a 0x34ac47d86850d16 0x1eac49c892f106e 0xbcc6c18d2f0f16)))) (q (q (q (w 0x2e1c3bd82d905f2 0x33422b42d98c62 0xa9c125817b02f2 0x23ae43984d0916b) (w 0x14c445688b50d16 0x291a66ecd371182 0x36246a94d2b9aca 0x21c41a583171afa)) (q (w 0x5e407480cd0ffa 0x904153824b02f6 0x112422389aa9a6f 0x354c1e984b11ab3) (w 0x1c640e986ad08be 0x33c07580a709da 0x1fec40c88a7118a 0xcfc1a5886f10da))) (q (q (w 0x11246a64d5b970e 0x36366c28d529acb 0x19c1528d5b1afa 0x345c19f817502f2) (w 0x19c2678cf6854b 0x21bc43687fb109e 0xf3c6a944cf8696 0x48409184cf1afa)) (q (w 0x345c66e8d37054a 0x217442388fb1266 0x24e4497892d106e 0x361c5c3877b0f56) (w 0x11e425842a5867e 0x1e1c6b48d52899f 0x361450e484f8f0a 0xbcc6c18d8c99bb))))) (q (q (q (q (w 0x213c66e82a505f2 0x1a02152c33f1a56 0x23ec0bc875d054e 0x24bc41b885d1aae) (w 0x1e2c09587ab1272 0xb6431a863b054a 0x18c4333877b0be6 0x11a152c7f10fd6)) (q (w 0x23942b742d9808a 0x20b441588d911b6 0x33416c81411052 0x20dc499817902f6) (w 0x19e43d58939125a 0x18c43bd8d2f0f0e 0x8405480bc8adf 0x238c47387fb1006))) (q (q (w 0x20a622f8d808d03 0xdcc05e81b50816 0x246443180a91b16 0x1ff407d881b121e) (w 0x14bc49883470c62 0x1a0431f85f70bf2 0x1e2c3d58939104a 0x244a0dac3430ef6)) (q (w 0x2f438180a91042 0x92c01480210d16 0x1a0431f8525036a 0x24e44128343068e) (w 0x1e2c3d5892f11f6 0x353c34140a98ef6 0x6d625e84c314d2 0x243c6a388291a85)))) (q (q (q (w 0x2f46a580210ffa 0x14842ba857719ae 0x4bc09281b50152 0x24cc0bc817b1ace) (w 0x24b441b882511f6 0x1e2c3d58939125e 0x2e1c3bd83870ade 0x28ca054c0690c62)) (q (w 0x23c16f440b99ba 0x48c05e802101f6 0x345c0bc817b03a2 0x1eac49c8837104a) (w 0x361c2058d2b109e 0x2e1c3bd833f070e 0x8605480690c62 0x5e405ec8371271))) (q (q (w 0x1e2c09580fb8f56 0x2a431a863b0042 0x199c33282a500d2 0x1fac3f8877b0be6) (w 0x1e7432d87e28043 0x26d450d87bd0912 0x106c68a40a9948e 0x11c0bc41d183e2)) (q (w 0xbcc15382a11a6e 0x35f43368d350d0a 0x20dc47d893311e6 0x24e4497892d126e) (w 0x102c3c386790f56 0x1dec2f98b871a5e 0x11e19f80a903a2 0x336a152c65b1611))))))) (q (q (q (q (q (q (w 0x5e40bd82d9019a 0x1a1425e8873054e 0x19b469a8d190d06 0x23ec49988f31afa) (w 0x24bc4968937106e 0x1e1c33c87ab1272 0x1dec2f98047054a 0x11e19f80a903a2)) (q (w 0x336c12580290d0d 0x5e40bd82d9019a 0x24b441b88fb1266 0x19e43d58939125e) (w 0x2e1c697840b0f0e 0x13b435242df8ef6 0x20b446d88b90e32 0xb64066858d0282))) (q (q (w 0x23cc0bc817b0cda 0x24b449b88371266 0x1e1c33c87ab1272 0x1a41a182df054a) (w 0x17cc05481d1008e 0x262a023c77b067e 0x11fc4e481419a7a 0x28da0e8cd59096a)) (q (w 0x7445238bbb0c4e 0x74619f820903e2 0xa9c3ae8d350d09 0x222c0bc8d571ae6) (w 0x1c6c5e342a5906e 0xb7e4e289c3156a 0x1342205c65b1391 0x152c6a3441b8a92)))) (q (q (q (w 0x22cc20d868b0a5f 0x15be3fe8457121e 0x15de29385231aa1 0x23ec03382a70ade) (w 0x1dec3c587ab125e 0x1d642248d608bef 0x29ea332c75f0eba 0xec2333c7eb1ad6)) (q (w 0x21c41a5831b176e 0xbcc150824b0ffa 0x15246a546818482 0xaac18c8d350d16) (w 0x359c33384490d02 0x24b4499885d1116 0x23ec1528125025e 0x3a43f887eb125e))) (q (q (w 0x1eac49c883702f6 0x1d663bd85f30f16 0xbc43ce865b05bd 0x1a1443986ef1afe) (w 0xc6413c8d350d16 0x102c22486810556 0x217444587591a3e 0x23ec1528125025e)) (q (w 0x3a43f887eb125e 0x1eac49c883702f6 0x15dc3bd85f30f16 0xa94092812f0bee) (w 0x24e449788fb03a2 0x1fc43f5878b0f56 0x346216fc5f30ef6 0xb7c2bbc2db1a6a))))) (q (q (q (q (w 0x24bc47d87eb0fe2 0x1dec2f9878b0f56 0x17de3798d2c85bf 0x1d6667086819636) (w 0x1b3c410c71b0e81 0x20a633c8682904b 0x199c3acc4490eb1 0x24cc3f587f11ace)) (q (w 0x1dec3c587ab125a 0x101c44646678be6 0x1bbc3fe853110c6 0x92c45a87550eb6) (w 0x353c3458d430d06 0x199c68f840b036a 0x35dc09781251a96 0x16342c7817902f6))) (q (q (w 0xb7c03483470686 0x23ec47981d10cda 0x24bc49b883710ba 0x11c3c587ab1272) (w 0x1fac3f8877b0be6 0x15bc2618684808f 0x5ec0918067054e 0x15ba0dacd1702ea)) (q (w 0x1ff4438834b05e6 0x92c6a041d18ef6 0x1524435886085bf 0x1a1434587550dde) (w 0x5e40ea82a70ada 0x74406880cf0246 0x34d40da82df1a2e 0x14b446340d18ef6)))) (q (q (q (w 0x3442938a5d0a46 0x22d469d40d19a6a 0x74648589130fee 0xe92291c8251451) (w 0x36245238a431716 0x904291852786f2 0x6d4074816f0556 0x76c09181d10a5e)) (q (w 0xc6418e8d7d0d52 0x34418b831b063e 0x345c336858b0aee 0x211c47d893311e6) (w 0x24b449b883710ba 0x17cc3d58939125e 0x3460ff877b067e 0x5e40dac1230ff5))) (q (q (w 0x1a1c153824b0a47 0x21bc46c8d470a9e 0x23bc47d82f90696 0x14b647b88371a2e) (w 0xd2c0bc81b510dd 0x1a1417982a70496 0x345c47788fb0a5a 0x33920dac8f7106e)) (q (w 0x14b65348a330892 0x286c2b7c4491635 0x5ec07485271462 0x153c3438241054e) (w 0x23dc41b86fb1a8e 0x2f1a2bbc8ef11f6 0x1c6c58d86679a5a 0x286c5168a290892)))))) (q (q (q (q (q (w 0x34a429346a99462 0x1a1412082a70eab 0x76c09181d10aee 0xc5c18d8319063a) (w 0x23ec423885d036a 0x23dc41b8d1711de 0x27446a78d18836b 0x23ec29681b513c6)) (q (w 0x345c29141b591de 0x148e455841a83a3 0x15de1e984491761 0x21ba412caad1482) (w 0xbcc125834b0a46 0x148e69a86850d06 0x1ff2415cd171169 0x21040ed81230252))) (q (q (w 0x244c125882b105e 0x19c3fe482b921e 0x76c15581230252 0x20bc41988410ff2) (w 0x22c4415868711d6 0x152c2978911121e 0x213e31389949057 0xf3c430ca47146e)) (q (w 0x22440498437037e 0x149c3fe80e9102e 0x76c09081230252 0x20c4417883b1082) (w 0xa9c12585490eaa 0x20ac34286830482 0xb4c18d8319063a 0x14b4291831705ba)))) (q (q (q (w 0x7fc0da866d070e 0xc5c437834a8a47 0xa9c125875503a2 0x29a0e8c24105e6) (w 0x11ac0ed87558ada 0x206c438834b05ae 0xb5c235486b912e 0x200c43688990696)) (q (w 0x7542b680a71032 0x21ac3fe80cf03ae 0x345c0bc817500ce 0x14a42928590819f) (w 0x67c3aa81d88adb 0x11ac0b781bf0ada 0xb5c17b82f50556 0x232c429834b0506))) (q (q (w 0x225c40d883910e2 0xbde09187fd100a 0x3c41e683d310c1 0x19c155817b04e2) (w 0xde4067812105ee 0x24a067cd170d52 0x15b40cf81bf0a9a 0x20e444888cb086e)) (q (w 0x5bc09187fd102e 0xaac0ed81d900ce 0xb4c18d8319063a 0xe1c0e880cf05ba) (w 0x2962067cd170d52 0x67e5348a33160a 0x2174423883f019d 0x19b429188ff106e))))) (q (q (q (q (w 0x1aa40cf81ff036a 0x274458289dc819f 0x1e1c35480cf13c6 0x17cc06887850e9e) (w 0x121c5e340cf8ef6 0x149c1e78a470e46 0xa0c402885281a3 0x90434382ab10e6)) (q (w 0x1d3c3c386a901a2 0x48409180e90f0a 0x5e40bd852d0f56 0x217447d89311a2e) (w 0x23dc47788f1106e 0x4c48e419f8ef6 0x158432b800d0022 0x112458d8d5d0bfa))) (q (q (w 0x6d65188a1b145a 0x291c5218b4f1635 0xf441e683d30736 0x73c2fd41d186f2) (w 0x14b40e7cd391056 0x1d343a787510d0a 0x217447d89350f56 0x9c415588570ff2)) (q (w 0x3a4068824103a2 0x1dec0bc817b0242 0x11aa068c1b50f4a 0x75420382e11132) (w 0x22a420d41d183b6 0x4a40e787f70d06 0x92c41281d10246 0x73e0da82410542)))) (q (q (q (w 0x242c2fd819d1001 0x1a14375852f1a72 0x1d343a78751039e 0x210449b852d0f56) (w 0x20bc41a883711f6 0x2ec2c680d11062 0x1dec2f9819f0cda 0xd0c1a3806903fe)) (q (w 0xf4c26740bb819e 0x2ec4f189d10892 0xa9205dc33f036a 0x5e433680cf80d2) (w 0x24dc41b88fb11e6 0x4ac3d58939125e 0x11c0ff80bb0f16 0x17cc3f887eb0042))) (q (q (w 0xf4c4da40218ef6 0x1e941e883c902be 0x21a4489404786f2 0x2a205dc6eb1a8e) (w 0x1f92068c1b51af6 0x2a9c205819d8e36 0x1f9438b8cd6833f 0x2724205847f033e)) (q (w 0x2a46b28d30839f 0x2a46738d1283a3 0x1aca0eac3790f4a 0x1c6c36781d989ee) (w 0xa862d485188507 0x358a152c7871925 0xde468942d38dd6 0xb8601d84c485bb))))))))) (q (q (q (q (q (q (q (q (w 0x2f0217bc70d04d5 0x9c155431980ca 0x4c00888e8863b 0x31542c28437801a) (w 0x1c343088ab5178e 0x11243ce8b1b0e16 0x29c454d87eb153e 0x843f88a3d08d7)) (q (w 0x92c03382ae8043 0x1e946b88a7a8a47 0x321a297c40b0a4f 0x1e9416e458d8f0e) (w 0x1aa608a89148bf7 0x1d360bd8859055d 0x1d3e3ce871b0d71 0xdf417780ad1229))) (q (q (w 0x2722056caaf06f6 0x5d448a812b0156 0x2b41d280e90206 0xc3406480cb012e) (w 0x89c2d48367012a 0x1846ac89ab12ca 0x290c686409580d2 0x1fc43f58a46815b)) (q (w 0x27242058afc8207 0x67e670819e861b 0x2b23a8c12b0769 0x18443ce8b850e42) (w 0x40c51b8d1f0c46 0x315429347558fe2 0x149e0da8ce70f4a 0x200e29387590129)))) (q (q (q (w 0x1d741d8845f033d 0xaa4122870319f2 0x67e48588a90f16 0xbfc18081a10379) (w 0xa8c345870305ae 0x1ff44858839033e 0x1940338cfb0fee 0x20fc42e88371116)) (q (w 0x1eac49788fb1272 0x335c40cc77b0f16 0x1484294857509a2 0x22a449689330c62) (w 0x24e441b8cfb0fee 0x1943bd878b0f56 0xa940cf457580ce 0xbfc18081bc833f))) (q (q (w 0x67c151868b0e06 0x18fc29285f909a2 0x22a4485857509da 0x1fec3fb88b711c6) (w 0x24cc401852d19f6 0x20dc42e883f11f6 0x24e4497892d1116 0x2e1c293878b0f56)) (q (w 0x194033877b0c62 0x11241b384b0833f 0xf4c66f852f12a2 0x5020dec1b519ce) (w 0x6f404a88030cb6 0x101c0d0414180d2 0xed41d8816f0372 0x1c0c67c816f8eba))))) (q (q (q (q (w 0x19c15482450126 0x14a4290878b00d2 0xa8c671868a8343 0x206420584490342) (w 0x1484294856b19ae 0x24bc47d883f1116 0x242c40a892d1266 0x22a420d87fd1072)) (q (w 0x19441b8cfb0fee 0x1eac49c885d19b2 0x686033877b0f16 0x1a2c34182a302dd) (w 0x16442b6854b0a9a 0x22a441c841b0342 0x1fec3fb87fd1192 0x14b4336814119f6))) (q (q (w 0x20fc47d88f319b2 0x24dc445883710ba 0x1e2c3d58939125e 0x194034819f037a) (w 0x5063bd85f300ce 0x11240898235186d 0x74405c89bb138a 0x6f41e98cdf0a5e)) (q (w 0x2f6453d40b9836a 0x26e20b7c79d0eb2 0x196c32b800d0022 0xdf43ea86f30ac2) (w 0x102c22483a50ede 0x3a4120816f0bfa 0x5e40bd82af0242 0x1eac49c883710ba)))) (q (q (q (w 0x1d540a080b90f16 0x1dec2f9866102da 0x2b205cc7eb0fe2 0x16d431186111a0e) (w 0x1fc40818141946e 0x32442da8d6e82df 0x11242228a7b155e 0xc14267419f87a6)) (q (w 0x33a46a6803704d6 0x67e0da83d3033e 0x141c2ad87171741 0x16a42f085c51a42) (w 0x2abc4b285b50f3a 0x19941d941a194f6 0x2c6c62a86fb08be 0x1d420dcc4490f3a))) (q (q (w 0x6820dec2a91abe 0x4ac3c5877b0372 0x156c31641a180d2 0x16d40d881b98b8a) (w 0x1d3a04aca7b012a 0x4c49084c70d9e 0x1bcc2b0800d0022 0x9e42fe8b1b0cae)) (q (w 0x25422481bd04e2 0x5d407481a10bfa 0x20dc42e893302f2 0x24e4497892d1116) (w 0x67c3c5812b0f56 0xa7c33080b902de 0x1fac3f8877b0be6 0x2e63908b84812b)))))) (q (q (q (q (q (w 0x27240b08c830531 0xf4c66f81d5008e 0x6d4673869f06f2 0x8404a404781a2) (w 0x25648289348043 0x1e2c6b380d18f56 0x2a63bd80a91a3e 0x2c6a0b7c4531a45)) (q (w 0x4c4dc419f8ac2 0x1bcc2b0800d0022 0x2c6c2fe86570cb6 0xbba0d0c4490eb2) (w 0x1fac05441b19826 0x840ff82150be6 0x6d626285c48153 0x24b449981a1039d))) (q (q (w 0x1fac023878b0f56 0x8543bd85f3053e 0x86054802103fe 0x28f2023c013098d) (w 0x68601080a98fe2 0x85c659835d0969 0x11ac0d041cf88fe 0x1b1405440218042)) (q (w 0x84362846b0042 0x2a63918b8a8043 0x6861a0834510cd 0x74638f82930d69) (w 0x75601087f11471 0x288c540878b19ad 0x2e1424187170e36 0x114e3628a8518aa)))) (q (q (q (w 0x11e46b4835d1965 0x335c540446b8f3e 0x114c3f2879b0e2e 0x246a229c78b0d8a) (w 0x2a14009800d0022 0x4ac06781788a4b 0x19b4292865d137a 0x23cc22986310bfa)) (q (w 0x24dc41b88fb1266 0x1eac49c892f125a 0x12c41e98a230f16 0x1dec36285f3067e) (w 0x2a140b78ab5091e 0x2a242248b1b0ac2 0x1e140688452819f 0x1b142358cb31446))) (q (q (w 0x2a140b78ab50ef6 0x5d407481bc88a7 0x4ac445883710ba 0x2a04511893904f2) (w 0x1e143cd879f0f56 0x197439089bd0fc2 0x33c22985fd0a4a 0x5bc58d8ab50ac2)) (q (w 0x1fac54484490f7a 0x1dec3628a850be6 0x33e01081d514fe 0x256c22383671a65) (w 0x84c4ce8a39137a 0x33c104821503fe 0x1dc435940218042 0x1b3c27b871b0bd6))))) (q (q (q (q (w 0x312c3b587e8819f 0x1c6c3a780cf0d66 0x326a067c4f70f42 0x2b641be8107176a) (w 0x13e40b085e6837b 0x134c28b41d58f4a 0x149e3f78a4488a7 0x120c3f145298042)) (q (w 0x17aa296c7bd02de 0x2a4677452f8b6a 0x2aac0b78483178e 0x6c2054c7a51562) (w 0x155439f41b19716 0xcac51a870b0a97 0x2e143f086510cae 0x1ef40b781b10e46))) (q (q (w 0xffc5588aab0f3a 0x21140ed40a98152 0x5b429480a88a9b 0x2a60108a87053e) (w 0x32ca294c78f19ad 0x2404156456b956a 0xd4c55a8c968adb 0x11fc3f2457586ba)) (q (w 0x1a1c45182aa8bf3 0x353231fc67904f2 0x28ba332c4470226 0x33a345c63108d6) (w 0x11a469f40cf8d9e 0x1bec693475588ce 0x24143428cd70eb3 0xebc442888711f6)))) (q (q (q (w 0x1e3c33c82a70eaa 0x151c51a42a784f2 0x1f8c41e87210f86 0x117c23384690fca) (w 0x1d565328aa913c2 0xc4c1cf84a30195 0x1f7c3f2873f0ede 0xaa466b82410e2e)) (q (w 0x200e44387f9120a 0x18ec1538755075e 0x35e44e3812b0c6a 0x18403489630b52) (w 0xbc42478aa913c2 0x2ac43bf835d088a 0x2aac318856b02de 0x17a240cc2790f1e))) (q (q (w 0xaac12083150132 0x28d4484870f10ba 0x1c5c39087c319ae 0x111423f87e50fc6) (w 0x2aac3ce856b06ba 0x33c55282790f1e 0x2a1c345829f0c62 0x139456385e08133)) (q (w 0x17a666b86ab0e2e 0x1d541d78887120a 0x271c09586350c76 0x15ac17888190132) (w 0x1e3c33c8aab0f3a 0x18c40678aa504f2 0x1b04543868b053e 0x2a1c14f80cf154a))))))) (q (q (q (q (q (q (w 0x180c68240998c62 0x299c08380e70b8a 0x178c3b484f109f2 0x16d456c815717b2) (w 0x2a720abc9c714f2 0x26605480210132 0x167c28b802d143d 0x177c6038a3509ae)) (q (w 0xf3c61f86510cae 0x18d61bc83d308d6 0x1b0466b85710d55 0x18ee13c878f0cf2) (w 0xdcc1ba84691101 0x1a2e0958751075e 0x258c2d482a71006 0x184033806500d2))) (q (q (w 0x123c5328aa913c2 0x1b041ae844505e2 0x2ac43bf82790f1e 0x4ac555856b02de) (w 0xaac1b58cf2854f 0x20dc42e875102e2 0x17a23aac12b1116 0x111415387551212)) (q (w 0x1b04555879d0ad6 0x2a9413c878f0cf2 0x33e0ab829f019e 0x55e367871b17d9) (w 0x91415482f90d09 0x23ec3a8868b0e96 0x2424481888b10ba 0x1dfc4478760854f)))) (q (q (q (w 0xdd42d987b70336 0x1c2c3fd88651562 0x1c5c276873f116e 0xa9c66b86ab0c76) (w 0x151c5328aa913c2 0x1b0413c878f0cf2 0xd9c0ab8aa50337 0x19c032806912c6)) (q (w 0x15d40ab42a78b3e 0x13a402545e98e36 0xcfc125819b014a 0x241c42e82ad0556) (w 0x9e4095863b1212 0x1c641228bac8097 0x335c155837308d2 0x24cc3fc8751075e))) (q (q (w 0x4ac41788331582 0x1712052c2790f1e 0x29e42da819b89a6 0x292274c17101d2) (w 0x2a9427486c10096 0x4ac2cf82a70bd2 0x196c32b89c7146a 0x18d451780cf0ca2)) (q (w 0x2aa44f0829f0f3a 0x845438a9d1556 0x3512025c0990152 0x13dc28e40998b6a) (w 0x167c51a40a58d9e 0x16a463a40a98b2a 0x271c4b181a306ce 0x7fc10989a9148a))))) (q (q (q (q (w 0x12c0f88209042a 0x1f52010c021150e 0xce465b404b8f82 0x33e0b78ce1170a) (w 0x1f520d1c71f0d71 0xbbc5c582a78e1a 0x18d600882e089d3 0xec4345c88b1211)) (q (w 0x1d862458cb28eab 0x1ede0bc8ac3075d 0x1a1a3ffc7ff10a9 0x8e411f8d771146) (w 0x1b3636687ac9007 0x1e3c13c856d0d55 0x5c22b6c6c10cf2 0x206e4448819906a))) (q (q (w 0x20961ae835305dd 0x20ae37a86f90fbd 0xe8a419c16f1569 0x209425848398ede) (w 0x216627285ea9083 0x1a0a430c8ef0cd9 0xd9c25c486b91f6 0x13c427c804690db)) (q (w 0x21be3c78cfc808f 0x131a2a4c5490d05 0x16d456c4871820e 0x223626b851e90e7) (w 0x146a447c06f0a39 0xa5a448c55309c6 0x225e35b86b3066a 0x19f22b6c33f0ad9)))) (q (q (q (w 0xc428a467d8dee 0x41c2e248998a3a 0x22ae66983a09147 0x13e428388a3098d) (w 0x145a45ac8730b6a 0x1b843d648b7809e 0x231e20f8c229173 0x178a464c7971171)) (q (w 0x132246dc4f902c2 0x1c845d048e38b7a 0x239e39187e091cb 0x23ae391848b0fc1) (w 0x10fe089843f0741 0x82477c7750749 0x23c601086e116b6 0x26f2483c3eb0f65))) (q (q (w 0x304c420490f8256 0x22ac17b839e9083 0xbde3b187690faa 0x22d62da88b50bc1) (w 0xeca488c6fd0d05 0xed2498c12b08ca 0x218c402835b04fe 0x121c1e4435b90ce)) (q (w 0x10fc561c28514bb 0xa141e4443f86f2 0x13dc146874e95fb 0x19442f0474f8dca) (w 0x94617e8250960b 0xd6a141c79d0505 0x3426342fd8f1e 0x171430b860b01aa)))))) (q (q (q (q (q (w 0x1934613435b80ba 0x2d3e2bf85029613 0x64a5c3c4f71805 0x2ad25d6c07d021a) (w 0x1e7c5e34bb19812 0x11e43cf893a976f 0x2eee0a9818c9277 0x2f063cd871b0ae9)) (q (w 0x1d0a603c05118a5 0x1440c74c238e0e 0x1cbc58d4c4b879a 0x2f1c3918ca50962) (w 0xcd435882988e5f 0x2d9c2f34c5380be 0x1cc2644b6782a6 0x1ec636e87b098eb))) (q (q (w 0x12ca649c1490321 0x9aa64bcc71156a 0x64a348c03b0d22 0x326264dc18d009e) (w 0x317c34c4c9989b6 0x335e5da826a99a7 0x98c34b4cdb8746 0x23342ea4cdd8e12)) (q (w 0x31fe19c8c7e99bf 0x8d2671c5b50bcd 0x20cc3974cef818e 0x33de2c5873e99e7) (w 0xf1a67cc05b0531 0x2bfc3554cfb84e2 0x34163c98c5495ff 0x1f943f18c7f1745)))) (q (q (q (w 0x2ed43484d0d8906 0x30e01980c28d23 0x2e2646689331711 0x2fce3b78bf31745) (w 0x1d0a689c3290531 0x8c461d4d158b4a 0x164c45b8ad49877 0x182c2e186170022)) (q (w 0x169433a48b789f2 0x8ec11e83b09a2f 0x348609985d69a3f 0x12e4259841516a1) (w 0x34a6560892c9a4f 0xb82695c67b0eed 0xb861d383a106fa 0x5d2696c0f302e9))) (q (q (w 0x35c25d4215842a 0x34be39187e481af 0x7b63f2833b03d9 0x1eaa06bc10f01ad) (w 0x2932698c8cd125a 0x3cc4cb4d359a42 0x1fb45324d37871e 0x130425f8ad29a73)) (q (w 0x297c69784e895a7 0x13cc3594d3b8f7a 0x35063cd8d3d8e4e 0x1f7a6a1c6c50d0d) (w 0x28ca6a2c79b0e36 0x1fc45284d4f8fe2 0x2b426a9ca331aa3 0x1e840ec4ad18b6a))))) (q (q (q (q (w 0x34e669c8a6883b3 0x1f926abc0130975 0x10546adc7210c96 0x35760d481ab0026) (w 0x29a46afc6191491 0x12ea6b1c7ed1ac3 0x16646b3c013001a 0x35726b4ca5f0aaa)) (q (w 0x2dac52486170c36 0x358c6a94d5d94be 0x1de46b04d539466 0x104422381ac9ac3) (w 0x35be3ba8c569ad7 0x35ac6b8c3a105c2 0x6326b9c3e901ae 0x35fe0d58d7b8432))) (q (q (w 0x38c1d081090822 0x35c1f48d7301ba 0x10440e08d7e8213 0x35ce3ce872e8383) (w 0x360652f87eb14d2 0x9e452c8bc10961 0x3604526813b177a 0x8bc528808513d6)) (q (w 0x297c25f818d031e 0x36045264d858982 0x6341178a510bda 0x10540d389b71b0a) (w 0x3740e0836d1afe 0x1fac53441c1940a 0x35fe30d862714a2 0x1f40c941c18382)))) (q (q (q (w 0x88c10c81a89b03 0x70425d8d811b0b 0x354c524810901ae 0x62a0e0ca1d0c06) (w 0x361625d8d8500fa 0x350a6c3c7a10bcd 0x1df426184bd0492 0x362626c85c49a87)) (q (w 0x362e52485b501ae 0x171426d8d071aad 0xe343e68a690c46 0x23fc47c880d1246) (w 0x362c52a82491a86 0x130c2608a5f0b6a 0x1df41b680d70f16 0x180c5248109140a))) (q (q (w 0x7041f989eb143a 0x35a46ae4d579aa6 0x362e18782689abb 0x281c5c1869500fa) (w 0x296452a867b09b2 0x27ac35e86c30d8a 0x17b46ae8a509b1b 0x36140728d889abb)) (q (w 0x350c2eb8a550242 0x24bc49688fb119a 0x35c3c584c1097e 0x29a206bc109140a) (w 0x294434a87eb0e0a 0x29546c684d90cf6 0x1af436186c514b2 0x29346ae80d70f56)))))))) (q (q (q (q (q (q (q (w 0x28143be878b1aae 0x28743018a490212 0x354c0e083f313d6 0x426042818e81af) (w 0x33f20e0c7a1162d 0xe9a58bc4c3097e 0xd340b44cfd9a4e 0x111c2228bdd0356)) (q (w 0x33f652f8cfd0822 0x1124693c7051635 0x1dec52a877914d2 0x1b146988d209a87) (w 0x17cc6938a5511e2 0x27ac0d6862114a2 0xe941f3837b06fa 0x1e2c26084bf074e))) (q (q (w 0x180c06b89751a86 0x2942698c449143a 0x1eac2f98d539abe 0x1b1434388fb125e) (w 0x12ec12d8d5793d6 0x357612084c3097a 0x38c1d083e71aad 0x130c25e8a551aba)) (q (w 0x29226abc2410892 0x349c6ab4d5d9b12 0x350c3c584491a62 0x34c650e80d712ea) (w 0x99c25d80e51ab9 0x8a420881aa9aaf 0xf9c67e83a10442 0x17c40e08a4c99fb)))) (q (q (q (w 0x24bc58b87ab14b2 0x1a1c47c88fb1266 0x1e2c26184bd0d8a 0x33f43f58a509b0b) (w 0x3740718d8513d6 0x2932071ca5501ca 0x33f62f88a4910e6 0x1a1c47d892f0f56)) (q (w 0x12ec12d89eb0d8a 0x9046ab8a5501c6 0x350c3c584c3097a 0x287430180d712ea) (w 0xb22071cd3114d2 0x9c41b183e70dca 0x24cc58b82a513d6 0x12fc35f87ab125a))) (q (q (w 0x293225dca550f16 0x17c46ae8a490b6a 0x1c8c32787e49a87 0x126c2238bdd0356) (w 0x297c1d183a50822 0x20946b58d329aaf 0xdec1be81ad035e 0x38c3f58a511aae)) (q (w 0x180c52f8d3114d2 0x38c6808a4881c7 0x12cc1b183fc81c7 0x1fac52882211a22) (w 0x19743f24d318f4e 0x79c0b14d578e42 0x296404c81c101ba 0x79e2da80d70d7e))))) (q (q (q (q (w 0x23ec1c7841f19c9 0x1eac49c892f101a 0x1c6c3334d5d8efa 0x27ac5e0879b197e) (w 0x357435f86c514b2 0x297c30c8a510be6 0x199e52a836d0f16 0x1a0c3d481e71a69)) (q (w 0x233449188fd0f96 0x10d41c7887710fa 0x265c079866714d2 0x12f426084bf1afe) (w 0x35c4ba878b0986 0x28143be8a1d06da 0x79e5248a5501c6 0x113c65288eb0355))) (q (q (w 0x1ef43ce8d270822 0x199e52f87eb14d2 0x1ef469ac44d0fa9 0x6ac1148d169abb) (w 0x191c3ce87e308fe 0x4ac22f83b29ad7 0x34cc11489b7096a 0x6ac23f8d309aff)) (q (w 0xdb44ba878b1afe 0x34da698ca1d140a 0x21dc698841f0896 0x1ed445e8923110a) (w 0x1c246ae8a691ad6 0x191c2b582e506ba 0x130c2608a5f0f3a 0xdb406b89750f16)))) (q (q (q (w 0x38c502877d143a 0x180c0f3866714a2 0x34c63888d5c8ccf 0xe3c079861b132d) (w 0x1fac3e68a511492 0x189c4cb4d378efa 0xdb41c78a4901e6 0x357420f8d269abb)) (q (w 0x203445e8d3714d2 0x17c469088d5119e 0x130425f8667149a 0x35c4ba878b0986) (w 0x28143be8a1d06da 0x28ca06bc1e701c6 0x29a406b80e38fda 0x35c5198d511abe))) (q (q (w 0x79e5f188fe81af 0x22aa333c7bd11d5 0x203447f48eb87d6 0x354627885e69a6f) (w 0xe826aec7970bc9 0x1b845ad4d5f87e2 0x35fe1b68d1a9ad7 0x2dea6c2c88b1599)) (q (w 0x195c6ae46d38da6 0x363e1fb8af29b1b 0x29921f5c3eb15e5 0x1b8406b8d9196b6) (w 0x19d206bc0d714ca 0x1742f2421f843e 0x13fc2f14d938bc2 0x365626c869489ff)))))) (q (q (q (q (q (w 0x365e1b68781071d 0x366603883f3059d 0x181c32e86230021 0x189c30181a88c0f) (w 0x1f926cdc7eb14d2 0x443038d9d8e42 0x29a4301862308fe 0x3c52f87eb1b36)) (q (w 0x299406b8d4f1492 0x13ec28d46079ad6 0x181c30c8a509a9f 0x1db46c94d9b9492) (w 0x192458e4d9f8ec6 0x35ac6cd8d38963b 0x366e1b6838e9a73 0x2c2452486170021))) (q (q (w 0x180c0d4822114be 0x294469c8a33001e 0x345a06bc0d70c0e 0x186c5244d398c8e) (w 0x181c52880d71b43 0x181e0088d6881af 0xcac62dcc5b0d69 0x2e7c3a083690652)) (q (w 0x8bc116879b0e36 0xdf42de80e69ad3 0x2c5a6d1c14701fe 0x26da068c78b01a2) (w 0x348456989750436 0x1eaa569c4c1097e 0x1e2c3d54da58d8a 0x36a62da81c09b4f)))) (q (q (q (w 0x2962071c22f01c5 0x358c51984bb0132 0x1a1c5698241149a 0x24b447d88cd1492) (w 0x130c25e87ab125e 0x19fc3388d610f16 0x19cc1b188208977 0x293404c8a4895a7)) (q (w 0x36ae6b18a328133 0x1b1452c89eb15a6 0x287425d86bd0d7e 0x5e40308a068977) (w 0x7c449c88371492 0x1da45ee8c4495a7 0x2ad42b587230ec6 0x297c3a187410e12))) (q (q (w 0x2fcc1bd841c988b 0xd4c2558825094a 0x1af46228a5f095a 0x26dc0958ad30f56) (w 0x28cc117822112ea 0x19c425d8a551ac6 0x28743c580d70ce6 0x2ad420e44ad9ac2)) (q (w 0x20945ee837b1746 0x35c52f835306ba 0x12ee0088d6681af 0x1d0c3a085610b0a) (w 0x27aa569c5fd14be 0x1b1c36d8a5901a2 0x35c56940d18d7a 0x28746b080d10cde))))) (q (q (q (q (w 0x12a068c4ad1a2e 0x297c303404b8e0a 0x182c52440d78b32 0x35e2aa80d68c0f) (w 0x359a068c0d11b55 0x29a430e864b14d6 0x181c06b86750fda 0x1e2c6d24ad394be)) (q (w 0x31c455a84b697e7 0x311652f836307ce 0x17445268c2b0975 0x185c06b86750c62) (w 0x24b44668a490c16 0x28cc62289eb17e6 0x12b40688a5515a6 0x1e2c2608a5f097e))) (q (q (w 0x176a068cd61143a 0x193452689b70276 0x18c426084bf1856 0x12ee52f84ba895b) (w 0x19d22edc6171491 0x12b606b84bb095a 0x1bec52c86cf0e71 0x23ec4828683162e)) (q (w 0x12ec46788d10b0a 0x1e2c26184bd095a 0x35c33a86c51ac2 0x28742ed84ad8c0e) (w 0x11c55e84ba8c0f 0x293430586170b6a 0x25d42f88cfd1492 0x34452f8607045e)))) (q (q (q (w 0x1936195873e8c0f 0x2e2c22087211a76 0x29a43068ce50976 0x23ec34186fb0fda) (w 0x130c25e8a5f1206 0x19c43398a551ac2 0x25d42f8809895a7 0x2c5c52c86cf1ad2)) (q (w 0x1e2c339867115a6 0x12b452a89eb0d8a 0x28cc2ed8a5513d6 0x34450e89eb0c0e) (w 0xfb40c9409994aa 0x25d4256c0850222 0x292469c8a4d0be2 0x2e8439084ba8bb7))) (q (q (w 0x297c30c860b0c2e 0x176c33986e51492 0x13fa04cc0d10132 0x1f426444ff82a2) (w 0x350c6c489750b72 0x136428a80531a02 0x292436c85a5140e 0x362204cc0d10132)) (q (w 0x3cc5f040d18b72 0x117c4ba89b71afe 0x19d43f280e30442 0x10d4519864b0e42) (w 0x35c53484bb0fda 0x1e2c30c860b0c2e 0x28143be8a1d06da 0x36844cb8a490132))))))) (q (q (q (q (q (q (w 0x15ec2be87e48133 0x38e279851481af 0x87a2bec0850a39 0x2646c8421f8c9e) (w 0x26604c8a650dc2 0xe322edc5bb1b25 0x16f40e046078856 0x1ef422a8c4c932f)) (q (w 0x1afc43588ce88ab 0x18c45268a590ba2 0x2f1c3f2879d0f36 0x12ec55a877b0e42) (w 0x184437d870d14aa 0x1ef458d8c4d0c46 0x12f42608a5f097e 0x35ac532878b0986))) (q (q (w 0x16543a044c1943a 0x1b6426c85148987 0x1cea2e8c4f10b2a 0x1cc0c5486b8e4a) (w 0x26de06b873e919f 0x1f4c652835308fa 0x341a4f5c72114be 0x17b45268a058b6a)) (q (w 0x188c25d89eb0982 0x1fac5198a690c22 0x299404c8a510fe2 0x179204cca491ad6) (w 0x1dc434a44bb8b76 0x27ae38d8ac68983 0x287634c8d8b0d29 0x169428f4a4d8ee2)))) (q (q (q (w 0x29662c9851e94ab 0x20941b1837f17ad 0x1e7c23c84b71782 0x342569c09914be) (w 0x1cc0c84b178202 0x53c6254be1829e 0x312e49787aa988b 0x26411783dd15a5)) (q (w 0x3396191871895a7 0x33f623c879f0e5d 0x1fac3f88a691466 0x2992680c09914be) (w 0x2992680cd0115e6 0xf741f28a330fe2 0xf1a680c0991a02 0xf9459c4d3b88f2))) (q (q (w 0x2b4c5194d438132 0x29946808a510fda 0x34046a94a339a86 0xe8a519ca3314d2) (w 0xe40c74ad38222 0x14c5b340318062 0x2f625b3c7a500a2 0x23ec6254d018f4a)) (q (w 0x2e632580b89897 0x10725e7c79f179d 0xf541d041a7834e 0xf5412e8b8e9a87) (w 0x354e03c8516971f 0x145444c855d09c5 0x14cc2cc88e49ac3 0x1cec1a98ca491cb))))) (q (q (q (q (w 0xed26b1c705189a 0x4c47a4d679592 0x35a653b8011001a 0x178c2f2850111c5) (w 0xdec1cf48e38f42 0xd345924d8b84ba 0xa241a782ce964b 0x36863d183c89b23)) (q (w 0x147c2c080530a05 0x170c2714da58a2a 0x1e6c35940398072 0x20263d188089b57) (w 0x1c6c35cc79b0d71 0x36be01d82689b5b 0x1d163a587450765 0x24926d8c2211a21))) (q (q (w 0x261400680110026 0x16e408388069b67 0x164c2ce80109b6b 0x2ede2418bb69b6f) (w 0xeca6dcc77d0f55 0x4cc3c88dbb9592 0x34b26dec8cd1582 0x16ec5824d2d83e6)) (q (w 0x54c2f14b058f3a 0x1c4e389869a9b7f 0x213409e8d0f04a5 0x21364338863100a) (w 0x27726e0c56909dd 0x273c3c2878f0d9a 0x8e411e86068d9b 0x2f43d546078f02)))) (q (q (q (w 0xf6459c4dc382ea 0x371e27285d29b8b 0x37261d080d511b9 0x23746e5c10713a9) (w 0x373e08889d49b9b 0x374646e811513a9 0x179a57ec47515f9 0x1cc46e4dd382a6)) (q (w 0x331608a8cc49bab 0x324259bc161166d 0x23740ac8107176a 0x1e7c1bc89df166e) (w 0x120c1e44b3787aa 0x277c1d18bb5056a 0x32461ea879f06f2 0x27444d681f71b85))) (q (q (w 0xf3461f812102b6 0x25ac46e85f10516 0x32440748111020e 0x263459b89d70f12) (w 0xde44ef83d5087e 0x37144f087790d7a 0x1fb44e8443f8f3e 0x2cda648cc3f166f)) (q (w 0xde4648805b079e 0x9aa648cdc513c2 0x41c1d18bb50db2 0x10fc1bc8c9111ba) (w 0x32461e98b36887f 0x27546e289e1087e 0x371464889e0887f 0x1e7c64082609923)))))) (q (q (q (w 0xde408a8bb50906 0x278456d8b3713be 0x10fc4ea8c911b8a 0x10fe3f589d884c3) (w 0x372256dc6471b7d 0x31340d84c819156 0x277c64a8c8302de 0x278c0d8c7bd06f2)) (q (w 0x2742648c6e504c2 0x32441e98dbf8fe2 0x2752648cdc513c2 0x375e4f18dc98c32) (w 0x98664889d904c2 0x32460a7814511b9 0x275268cc6fb1a31 0x43446e4dd9998a))) (q (w 0x2f40bd40ff81fe 0x37666ec88dc817b 0xde41e6828b1b96 0xb41664dcb87aa) (w 0x9542414ddb84b6 0x376c46e804f059a 0xf5413089df078a 0xddb81aa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(16,74961813346609485027024921),(24,887310291930628229),(28,125358017388693),(35,8634058129426028748932),(37,139103590383803),(43,113260906021007),(74,3088743),(76,1491011),(82,127008023117960),(84,136354073288824),(86,981897982156210240),(92,139104731537615),(93,307042075775525141743355133986),(94,13909241365938074451976),(97,53198824209243672341971077),(103,76473634942673933424828575),(104,125908376780947),(107,14027448510),(113,1044962121103302852),(125,2454463750953809558968432324689928),(127,815235655193903139),(129,138551350992993),(132,828755250437603476),(160,139102650892352),(171,15503827120),(179,963870386419859607),(180,70730462351584870983368863),(183,16980025517),(205,117112082899092),(206,15503966398),(207,16980222140),(208,122105418783587037975224354),(209,9076843046385531347110),(211,75564874335441879278280851),(216,9334881264245931311139),(218,7859258812695676240004),(220,76170591758968490734878868),(222,7859258832489234628755),(224,127008023134358),(231,9076797989497865494685),(232,9076843046387410460847),(234,118211594346631),(236,1071984270166999255),(243,13171443669380897226788),(246,8191210148874247463062),(266,84628386437726844896854036),(271,123709018071185),(296,10773389459995748507652),(297,10773348923201055662084),(304,128105387040803),(314,17614360195764927671581866039235985412),(320,10847144907794660253702),(321,15503999191),(336,1044943978355630216),(338,108203325436006141721624614),(339,139104999669933),(361,13134604256868827963428),(364,108203214755541699262603271),(366,9076667383459068944534),(367,881448370804924729784841445381),(368,7268863942938726662278),(379,76473671809121789301661864),(382,28317776302989068642130713059196548773031746617348),(385,126034501461787381667758092),(390,76171551115762211568451614),(396,84628054247701536751951879),(398,89464347758918367367462917),(424,1053948428160475281),(429,579423948322170136128938082455),(453,1387141674136010772),(458,1116976830227611700),(471,1396149973036613654),(475,6715326459403781218327),(483,855785096552431766),(487,106115154485398),(501,16711688373),(517,1135029716073283614),(524,1108009767241474203),(525,178126320082948),(539,8634103167071704154212),(541,1053948428361777309),(543,123153691910179),(545,1139539361270186141),(552,75867068878839691840135316),(553,959381083598143624),(554,139103590326429),(555,15089733908562725355524),(565,122058744193205),(577,128655679742124),(598,959366237774938265),(605,1108007568822427798),(608,1062977070777917636),(609,130857454657712),(610,108311694327940),(611,109411205955716),(612,116008275722372),(613,124804368744580),(615,869298094525046960),(616,178125984538628),(625,1026937276964839556),(628,9335178529859219923118),(630,1468220762757849094),(631,1468229558850871302),(639,999917328669024391),(641,1035945575865442438),(657,89464348029139843910148101),(658,981902380337037398),(659,1116998269093740641),(660,108202919607636520111366185),(661,224305472905220),(662,9335160515463126376629),(663,9076798001594171441302),(664,15053020595190753755202),(666,112709740839044),(669,113809252466820),(672,120406322233476),(674,70730683699002957085638806),(676,881448370804924729788667142221),(677,130857723076784),(678,129660762420795607546511374),(681,127557107761288),(687,887303695062114436),(693,1108014166093340844),(694,53498768002128574111096840),(695,139104060186805),(698,1108016365921902769),(699,1139516820879220900),(702,1044949476048183449),(710,108203325463028289376133158),(715,7637744768020833730696),(736,981902380739747986),(744,125908511531215),(745,12617996333166656798742),(748,3579060201952221798408),(749,1108007568822427783),(753,122060220711062),(756,1108014166697418945),(763,139104127295679),(764,130856783454367),(765,7932969250889076744342),(771,1387177409069359139),(794,70730204155725630730969234),(797,13208332683068297371689),(799,2353017036685331531929664727842824),(806,1071986467646464175),(818,959372835784401053),(819,139104731127967),(830,15436906723),(832,139101174489276),(837,2941239),(840,576939604692820297115325735060),(852,76170185763930494244798588),(860,1071984270166769830),(870,136901412446243),(873,2040039),(888,1769982831532654650),(897,1639378441399271468),(905,8449626711987856973988),(906,1135037413527748780),(908,201218077605934),(919,9335160515461180276920),(930,1396180210076278806),(934,2109588490735310581555671108583432),(935,127008022913193),(936,93696104699460626340372505),(938,13245293703768039637030),(940,114361021358189),(944,1108007565869285535),(984,136905708314808),(987,217896187293743957622208512008),(989,1008923978503233625),(1010,15973728446),(1011,8486322015906839584791),(1019,14351864145614343290884),(1020,3481897),(1021,14499438098204019703812),(1022,14647012050793696116740),(1023,10957897438628055236646),(1024,14352044302795457003554),(1025,35062686146492526164729864),(1026,14942159955973048942596),(1027,7748447747163028619411),(1028,9224412492627606724791),(1029,3514653),(1030,3547445),(1031,15237542059880044871702),(1032,14499618255385133416482),(1036,15827450544176243048456),(1037,11474018942780788867080),(1038,123709487759495),(1039,3318031),(1040,127558852673712),(1041,3481873),(1042,128655813984433),(1044,107598678076773038438522948),(1045,16510705886),(1049,1139539361538760885),(1050,3514649),(1051,3547417),(1052,1130504673687797908),(1053,3416349),(1054,2150158270771006118241827568320546),(1055,3547421),(1056,579424854278575002263278231720),(1058,3514655),(1059,3547423),(1061,3219749),(1062,1900382778440186671201445867713481947895299497678977777668),(1063,1139527816598519836),(1068,9076798001593969721415),(1070,3547433),(1071,124826092160020613624643610),(1072,15348127970173154623520),(1073,14610298719827390726178),(1074,14499618272979467206722),(1075,14905446625006743552034),(1076,15089914065743839068194),(1077,1062977069301235887),(1078,869298094524858513),(1079,108202698242201285109932073),(1080,7859209291241918349444),(1081,118211795656837),(1082,3350833),(1084,2531609),(1085,160950945671151468505186172948),(1088,2150098843603384418178676142686212),(1089,10367592619970448998420),(1093,3547447),(1094,1044949476517675141),(1095,1044949476047986823),(1096,8560316187477793636484),(1097,3187007),(1099,609136625549358428175966994566),(1100,127557309087877),(1102,129202415255684),(1105,959382182505652371),(1106,3547457),(1107,3187015),(1109,846777897163571333),(1110,3252549),(1111,3285317),(1112,3318085),(1114,9076847545038497554613),(1115,8634089654624023912583),(1116,2040054),(1118,126035018231867610875183154),(1119,130568490055422470280331314),(1120,14610298737421724516418),(1121,131407344517292),(1122,3187055),(1123,139104999022653),(1124,2040023),(1126,3383639),(1127,720660063086346375),(1129,3514711),(1132,3219821),(1133,122060220588167),(1134,80273342496803),(1135,80273342496875),(1136,756685010740740136),(1137,1040453574142902404),(1138,9298212983021070196943),(1139,137455463809199),(1140,1026900988382969956),(1141,9187347846801680384133),(1143,950362887616233620),(1144,8412530502476195242009),(1145,3514721),(1146,116558031536260),(1149,3416421),(1150,3481957),(1152,2941225),(1154,3481959),(1155,136904768495797),(1158,864771401797632064),(1159,7895918079571503816727),(1160,881451091183166767883663024196),(1162,1134987379439861884),(1165,963850593599782998),(1166,819735405523927094),(1168,1035908187637710950),(1169,124826092412252981700476978),(1170,684627416702812184),(1171,1008886589873487968),(1172,810728206269186100),(1173,657604719426961424),(1176,93696104744499372198453273),(1177,3383655),(1181,9335106449725059424416),(1182,76473192036146037067686053),(1183,7221300425027028199148616788811796),(1184,3416445),(1185,39553203962142905817645230313881960625222430482461),(1186,11474167581912007573536),(1195,215421213909605470835264708637),(1211,126034354072493372836585513),(1227,127008022642835),(1228,127008693756039),(1243,1071986467579347120),(1244,711649014467035166),(1257,1134992872366907445),(1269,15503966419),(1270,3434472669205577010996348624683282611283591174),(1282,14430150863),(1283,125909182619784),(1294,70126147164355531113824388),(1295,68915560935102388437680265),(1305,1253443),(1306,1117012568181407864),(1317,125909181988997),(1318,70126147096801536703266948),(1319,887309742174822532),(1321,9150409303414520447096),(1322,127558449922184),(1323,93696104843584061894443039),(1324,1044958822501220488),(1325,8560329705973257527462),(1326,9076626847213796319398),(1328,623990997887383082222459519124),(1329,1071984270032773325),(1331,1116972980930379896),(1333,1053966022829768839),(1369,1139547059461750812),(1370,128655814025388),(1371,12618009843414641926169),(1372,7121289988699581522068),(1373,11363739315200122454036),(1374,118211594543302),(1375,7261870196598804012851693875413014),(1376,3383607),(1377,9076626847213796319401),(1378,2393542229418190921537392270819348),(1379,15973728467),(1380,12617996333166656643094),(1381,11437512784544503603222),(1382,11437373172956055117855),(1383,122060220809366),(1384,118211795476633),(1385,7859141737249454194841),(1386,123709488226454),(1387,117112082432133),(1388,117112082702469),(1389,1013428126947401881),(1390,93091568025196665124397081),(1391,833250051756654632),(1392,1067452076055625780),(1393,130306355986532),(1394,833265441161150488),(1395,1053948428495978655),(1396,7121271962204766388360),(1397,108203214782563847118823494),(1398,9150310206077084893214),(1399,1112492474403037332),(1400,7121159369465303056526),(1401,2039992),(1402,855780697969049742),(1403,1108016365116547231),(1404,833250051756556328),(1405,1135030266366623900),(1406,74356059178275094828277929),(1407,103669742931986839857840166),(1408,2548021),(1409,36572293687334791633207316),(1410,14698602694),(1411,139103724642487),(1412,123708950970527),(1413,16711614633),(1414,828762948696793238),(1415,108207457569732895869517862),(1416,1139538264443338948),(1417,1062975421309026473),(1418,833201119059836952),(1419,125908376821907),(1420,833231906056503320),(1421,16980476092),(1422,123709487833223),(1423,8412724170455587283040),(1424,127558449938568),(1425,76171587766038935874273428),(1426,1053948428160475305),(1427,116561186119852),(1428,869298094524932256),(1429,869298094524981415),(1430,869294244422164616),(1431,139104060145843),(1432,7859141737247776358536),(1433,9335178530961818656944),(1434,16711868600),(1435,105561505865763),(1436,16711614647),(1437,959370087072440467),(1438,869299194305118377),(1439,118210855846020),(1440,6936804533563641110676),(1441,129757942775983),(1442,869295894964723865),(1443,3088693),(1444,855785096552530070),(1445,13909367482122682908692),(1446,8449437547607555735699),(1447,1035950524204638342),(1448,1053947328648847525),(1449,3416373),(1450,833250050884157480),(1451,10367606130769331109908),(1452,7010591510958125162646),(1453,2040040),(1454,6641553030194527731764),(1455,7895931627206777421888),(1456,8560158546095726952584),(1457,725165861937872960),(1458,2941285),(1459,7932928714642126086279),(1460,1139541563179573424),(1461,123709018071193),(1462,1040432680804884615),(1463,1071984268623323333),(1464,8634089650774794084512),(1465,11437373174605322436639),(1466,103367622126017478889357334),(1467,8560158546095726968968),(1468,869295894495019144),(1469,16712007911),(1470,1108009767845642418),(1471,1121512867863363608),(1472,2531625),(1473,1044961022799683748),(1474,139104731644126),(1475,127008022913171),(1476,8376927353406708660923870835425302),(1477,1139539361270243502),(1478,11363716799950899028004),(1479,1031424932129874068),(1480,11437512784544503603238),(1481,12654997889560707645462),(1482,89464348029142593159110694),(1483,1053942930132549804),(1484,9335160511064878760114),(1485,8633945522391504650397),(1486,8781695134059420057773),(1487,130857454665901),(1488,76171108339870595209101516),(1489,16845750444),(1490,8633945522391034880157),(1491,869298093920936096),(1492,76171108339870595208839340),(1493,84628054184646193696653329),(1494,828761847977156741),(1495,8633904989444767056022),(1496,70729281750956954652770452),(1497,8634116660276118233255),(1498,828761849185280148),(1499,1139541563313414316),(1500,9335097462319832473764),(1501,7932928714642595979412),(1502,217903744076384856869003640854),(1503,1126035162746331319),(1504,128658364178609),(1505,58337681405931764137058449),(1506,626468390451434468412533047456),(1507,139104731644094),(1508,11437512780696078565398),(1509,8560320698775009263749),(1510,103367511405016790554009622),(1511,1126030763625996447),(1512,84628054238689389224984581),(1513,9076653869361651695667),(1514,16712007895),(1515,4990042272347147856988088550359193),(1516,1108007568553975958),(1517,828755250907390100),(1518,1053948428361834670),(1519,623979815286658158755778363540),(1520,828762947488784519),(1521,15975348768584749072420),(1522,118211795779732),(1523,107598678076773038303895588),(1524,117112082432069),(1525,1121531562716307609),(1526,130857454641328),(1527,113260906135695),(1528,70729281746453355025399953),(1529,113643491678314068152082473),(1530,123708347064456),(1531,62870636662092569238446216),(1532,3166850110876437549465608523531967169692860433),(1533,72241914774010535626440844),(1534,963857191877664901),(1535,1076488969305669804),(1536,9076811512392852299974),(1537,118210789040275),(1538,9150553435095270719608),(1539,9076843046387410083975),(1540,7121271974300736553108),(1541,1126023616330735799),(1542,869298644079460476),(1543,954849988259815447),(1544,564557484216872361450959863940),(1545,8412562077158187901096),(1546,8301904131263823216797),(1547,9076694401758298259591),(1548,59489889687644719326815724927050891286),(1549,9076870068535266418854),(1550,6789217068524942598277),(1551,869299194036609184),(1552,70729281719431207169818781),(1553,1044961021591658672),(1554,8633945524590595014815),(1555,123709957988512),(1556,1013428127618302111),(1557,123709488226464),(1558,3189150858733221330172583010611119795462086660),(1559,828750302635278469),(1560,16711999672),(1561,7121298997547902492832),(1562,8634089642527450112145),(1563,8633945524590595203232),(1564,8523251547150365376687),(1565,76473192180267822750294161),(1566,75564874335441879278280861),(1567,869295895434641574),(1568,68009752068147399820951688),(1569,139103321653272),(1570,74355727132375417971966087),(1571,138552693170293),(1572,819750800968704151),(1573,13171520269062503202904),(1574,139105000005820),(1575,1126029664986824828),(1576,846777897163456533),(1577,131404995559591),(1578,139104731513022),(1579,959382182505652377),(1580,8560320698771720708229),(1581,9076870068535266099366),(1582,1022420481855627428),(1583,1022418282630906004),(1584,968391031027835033),(1585,1126035159524974767),(1586,130857253478576),(1587,1013430327111630998),(1588,8707800057628622971040),(1589,123709488152726),(1590,8633945522391504822432),(1591,74356059178275094828277920),(1592,869295895300382880),(1593,129204764221589),(1594,950343643813716100),(1595,75564874317425281745617030),(1596,9298023808193663434908),(1597,8449437547608159715461),(1598,137455463809135),(1599,9076874545743393079471),(1600,56826302738956095549653027),(1601,1139511873076871343),(1602,9076626847213997645974),(1603,108203214782563847118823462),(1604,8523251547150365401238),(1605,123709488251030),(1606,963870386419851397),(1607,7121271975400382398614),(1608,824242854582845475),(1609,6789122482486937452679),(1610,9335106447526036168885),(1611,8633945524590595186848),(1612,959375034069352613),(1613,828750302635262087),(1614,108505372423467962206814244),(1615,127008694124680),(1616,954848893111279751),(1617,127558718603469),(1618,1139539361538744494),(1619,1135011022027219100),(1620,125358553636981),(1621,135255903682739),(1622,959382179284066437),(1623,9113650940298956841093),(1624,127008693616775),(1625,135254829940908),(1626,9297978755151536250903),(1627,9076852048635373125791),(1628,7896021713497137275014),(1629,32519705015408352836630375904680141983094006906914),(1630,129757943226544),(1631,129757875667113),(1632,76473634888614243275817118),(1633,8560113493055814828164),(1634,7859141737249454235781),(1635,138553766912117),(1636,125356406153333),(1637,74357719601440902302064809),(1638,869295894964854944),(1639,7121271975400449630368),(1640,7047444454062500708488),(1641,70126147029240945290018964),(1642,84628054144112147782762501),(1643,564556275180358766082617671812),(1644,1333122667527872547),(1645,68915560935102388437680260),(1646,1044961022799421613),(1647,124825944730198607066185750),(1648,139103120842942),(1649,1108003720128938134),(1650,201218077605927),(1651,106115690315806),(1652,869298094457921700),(1653,1116998823278739486),(1654,9150589481488167305336),(1655,37222603058978762911321896711393214600),(1656,11437512796089845473302),(1657,9335160515461180227765),(1658,139102650900639),(1659,130857722839121),(1660,1035923583082487959),(1661,855785096552300583),(1662,1139539361538703543),(1663,886400735277397602011667947561),(1664,999917329071923350),(1665,936862535100989575),(1666,139104932839614),(1667,14430126287),(1668,9335169511116435325048),(1669,1002751380351690879196421210116),(1670,74357571982426474942972076),(1671,93696104699460626541625351),(1672,869298093987987615),(1673,1035925232349929606),(1674,129757943177392),(1675,15101313184),(1676,13135149258944998604835),(1677,93696104730988573316341785),(1678,262462633466178950501803245598),(1679,1396180759832092707),(1680,846786653429897554816791928857),(1681,16980082861),(1682,1139539361538760892),(1683,16980418748),(1684,3088695),(1685,9224480049372071608498),(1686,84628054238688839737745430),(1687,14899724463),(1688,139103590424749),(1689,869298093987979421),(1690,1139548160517480621),(1691,2924853),(1692,15101255840),(1693,869295895434543254),(1694,1108013067185963215),(1695,262462633281657466569179283472),(1696,127558852821199),(1697,6936800029964349284500),(1698,16779108574),(1699,1639378441399271473),(1700,22972136520616394549673988),(1701,2804215866271247515654),(1702,869298094457921684),(1703,1044962120297414791),(1704,1108003719927685270),(1705,936857587298738309),(1706,1139545960554619039),(1707,13893091487),(1708,869298644079050780),(1709,15101190334),(1710,1121518367436062870),(1711,9187325324955051303060),(1712,8744801651410431770822),(1713,76473782534647519821734081),(1714,1139516820879220884),(1715,6937351642940008283642415102083094),(1716,119860996194508),(1717,249),(1718,9298127387684947132540),(1719,959374484917608601),(1720,64382236699012565851865222),(1721,9335106461820291367096),(1722,93696104699460627078701094),(1723,1333122667058061320),(1724,869298093987979409),(1725,7121271962204766388372),(1726,108203214755541699464142895),(1727,93696104730988573517668377),(1728,828750302635262085),(1729,36573991008493446672089124),(1730,15975272215088604815391),(1731,1040449725517054102),(1732,125908377288852),(1733,8449455565305607004329),(1734,1121514518809796758),(1735,16711688345),(1736,8560329682881969725576),(1737,1108007568553951367),(1738,1062977070778040533),(1739,11363757332347545362452),(1740,70124818773587398310961287),(1741,11363716799950899027988),(1742,14899863742),(1743,138003609215111),(1744,8523251547150365376678),(1745,968373436022988947),(1746,8818588628804915822788),(1747,13872496542763149099063),(1748,127008023158934),(1749,1071984270166999238),(1750,127558852591782),(1751,887308094182588581),(1752,1013416031648350367),(1753,981897982155882520),(1754,959366236768223379),(1755,1053966022494265479),(1756,13872496543862660726837),(1757,6937351642940008283642415571984406),(1758,124825059259460919809728537),(1759,105561237233699),(1760,1468229559052197894),(1761,2454463750953809558968432324689940),(1762,16711606453),(1763,12618469214426132832278),(1764,16980385827),(1765,74355690229875123294478371),(1766,815233455163998243),(1767,99516071190563),(1768,815233455969320995),(1769,9076766473646994022553),(1770,689131016531509283),(1771,15100510243),(1772,55617266225361277097656355),(1773,57732960210173972209377315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728368,get4 s2728368 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728368 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37626eec7ed13c5 0x3546ed83c900b6 0x1e7c1ea83791b96 0x277c5c58ddc9b97) (w 0x5926eccdc513c2 0xe8206ec28b01ba 0x372c1ea83791bb2 0xf541bc879f1586)) (q (w 0x277c5ee83a09587 0x27446e583d506f2 0xa1461f4dcb9586 0xf5456189d11b96) (w 0x2b644ea4ac386f2 0x25ac3cf8c851922 0x32443b687e09923 0x1e7c1bc8c7f090e))) (q (q (w 0x56443988dc9923 0x17c44eb89d502c2 0x278a6e5cdc513c2 0x376e3f68dd99906) (w 0x360c37d85a50e79 0xf24149832913ba 0x8e46ed89d108ea 0x1b146e58c7f04c2)) (q (w 0x31ec47889d913b6 0x275c0b0815911ba 0x272c1bc879f190a 0x32446e289e11586) (w 0x306e1498c1a9bb7 0x27841bc87791bb1 0x71422d4dd99b8a 0x16a40d880c70192)))) (q (q (q (w 0x336419f82e905c6 0xaac034895300c2 0x37643d5893910ba 0x1e243cf8c851b96) (w 0x8ec6e289e11bb6 0x2b0c4e58c910472 0x10fa0e2c3790742 0x35944f189df186a)) (q (w 0xaac0348953038a 0x1eac11c893910ba 0x372c56189cb1bb2 0x8ec3cf8c851922) (w 0x37144f08ddb0f12 0x1e7c1bc8a5d0666 0x277460d89da838b 0x31fc0e286c30d8a))) (q (q (w 0x37144f083790f3e 0x71656189cb04c2 0x121c1e482911ba1 0x71464280d506f2) (w 0x41c46e41c58f3e 0x2eda52ec9d5022a 0x277c3f689e30e46 0x27441718dc513c2)) (q (w 0xbba0e2c1c507a6 0x1c14025869704c6 0x71413089df1716 0x277436289db0cf6) (w 0x272c6e289e10d86 0x1c6c6324c359586 0x2744642c9d91782 0x30d44f187ed0fd6))))) (q (q (q (q (w 0x276c36189dd13be 0x278456189cb0d8a 0x1c144ed4c359b8a 0x374634389da9923) (w 0x1de43bd8c9113c5 0x376633d82829923 0x27726edc641008d 0x8ec27284f7054a)) (q (w 0x14742668c9d1bbf 0x1dec11f82390a3e 0xf5c0a98b30993b 0x17cc598c96b13aa) (w 0x278464e85a713b2 0x378661a82611b8a 0x300c6ef89011aed 0x184037807911ba))) (q (q (w 0x272c6e289e11bc2 0x21a6efcc351586 0x275443985b503aa 0x2e1c14c4de19586) (w 0x1f403983cd11ba 0xde46f083d702a6 0x2e1e3d281c51586 0x4440868c171121)) (q (w 0xf5c0a9818f01fe 0x3fe3d2826106f2 0x21cc5ec8ddb0a35 0x27644ea84cd0b3a) (w 0x17cc6e580691006 0x2e1c64e80ff12d6 0x276c3bd8ddf12a6 0x9846e289e113be)))) (q (q (q (w 0x1e9461a8ac31396 0x1364337851e81ff 0x372c4ec89d517b2 0x9846e289e10be6) (w 0x3fe59880ff0f4a 0x300c28488a313a9 0x1bc03c88dd0b7a 0x3207fc0ff170e)) (q (w 0x311446e807d14b2 0x185c62b87670b72 0x2b4c5da8c990c16 0x27644ea83d70222) (w 0x275c2f885ed12d6 0x27841bc89df01fe 0x3fe56182611b8a 0x2f745c58ddd13a1))) (q (q (w 0x7146e289e113be 0xf5c6e783a0838b 0x6c2130c1c506f2 0x1a40bd41b19586) (w 0x254c03482aa8cdf 0x24e461b823110ba 0x1fac3d589d113b2 0x6c44f187790fda)) (q (w 0x30d411c89df0476 0x25ac3c481c501fe 0x278456189cb04c2 0x3446e40ff9b8a) (w 0x7163258a6b0026 0x1e7c296861d0c1a 0x1fc43f689d913c6 0x9866e289e113be)))))) (q (q (q (q (q (w 0x1fac4ec864708d5 0x3fc4eb8dc513c2 0x3fe13089d107a6 0x278a52ccb670321) (w 0x27441e980ff0362 0x1e8444b40ff84c2 0x1e743238c548363 0x221c48286a684c3)) (q (w 0x2cc669483b49587 0x2d9e11e823b0f56 0x34008801311b9 0x30d609983b4970f) (w 0x362261bc2190965 0x23c44e54dc58b6a 0x274422483e7189a 0x27846e489d90fe2))) (q (q (w 0x372e4b587bd1ad6 0x272c6488bf313b5 0x11241f38b1b189a 0x17cc3de87f113a2) (w 0x2b044968dc913b2 0x25ac6e58133076a 0x273c6b589e10f16 0x324611e823b01fe)) (q (w 0x372e38d879b178d 0x276464883e91b7d 0x32466b589e11b92 0x12c462683631081) (w 0x20cc64889df0892 0x27646df87bd13be 0x21066b589e11b92 0x21cc0a8814711b9)))) (q (q (q (w 0x2d9a648c9d51b52 0x1b0c4ee4dbf8266 0x377e1f88b349bb7 0x1f92366c0ff0d99) (w 0x378e38b8de18c62 0x276442087ef13c5 0x194c32c8b869bcb 0xe746c4465993be)) (q (w 0x379e36089db1706 0x35dc27280611641 0x1e544ee8de70d56 0x27543d687650ece) (w 0x1fe41f789cb047e 0x4cc1da8887120a 0x23244eb83f112d6 0x3fc4e786cd15e6))) (q (q (w 0xfbe370823d0476 0x1b3611e823b1869 0x27421f7c3ef1bc9 0x37721f7c3ef07d6) (w 0x2c861f789e11082 0x1c5c3b688590d5d 0x8fc11d87e50fc6 0x16140084ddd8f3a)) (q (w 0x2f746c582ee9bcb 0xd8c38482c90512 0x2c844e883e713be 0x1b2c33d825d0d2e) (w 0x68e14481a29bcf 0x32046f4cda913a9 0x2f7438d86b30ee6 0x277c1b18b6d0346))))) (q (q (q (q (w 0x27441f384f70f42 0x37a20d1c6d51642 0x1e8435b889700b6 0x1b3c0d184f701fe) (w 0x133403088029903 0x27642d28515193e 0x19ec4ed80210d8a 0x68c4e586cf1902)) (q (w 0x171c648896b09ee 0x278c1f789e10ef2 0x17c46df40219082 0x1de407f89cf0f16) (w 0x21044f183ef13c2 0x8bc0888bda8347 0x55c2d28ba09007 0x277c3f589d90e36))) (q (q (w 0xfbc4f0884113c6 0x1b4459089d106c6 0x373c0c641579bce 0x26b44b5821907d2) (w 0xed4090813b0266 0x8f411d89391116 0x273c1f789e10f16 0x275c59089d101fe)) (q (w 0x32144ed4c818042 0x277c5f987eb190b 0x27843bc80ff139e 0x274442089e307de) (w 0x32040ab89cb1642 0x6f62dc81bc9903 0xfa41178bad11ba 0x27644ea896b1332)))) (q (q (q (w 0x55c64085ed0be2 0x2c844e883ef13c2 0x2ea2010c02113ae 0x10e46c541578e36) (w 0x8140bd499987ce 0x317c62c88dc9903 0xb241688051169a 0x277c4cc8b250db6)) (q (w 0x97459089d107ce 0x31640168dcc98b3 0x1b6c16882c900a2 0xf9c12e8999164a) (w 0x266659089d113be 0x1a4257821d12a5 0x217466c8d77067e 0x1eac0958939135a))) (q (q (w 0x278c3bc878b16ce 0x273c59089d11082 0x844ee86c301fe 0x275262cc3ef13c2) (w 0x277c2f989d9116e 0x178c2d08658916f 0x139426c89530a2e 0x35dc355806100d2)) (q (w 0x26b442e89330232 0x4ac49c892d088e 0x2d9c3d58c590242 0x29740078009116e) (w 0x1de43c5823f0476 0x2c844e8884113c6 0x273c0d189d702da 0x26644e586c301fe))))))) (q (q (q (q (q (q (w 0xfbc4f0802113ba 0x19666e289d48b43 0x1b0c0d189d70b42 0x844ee89991396) (w 0x19622d0c3ef13c2 0x2eb46ea46599b9e 0x6f4088822f0326 0x275c2f689d513b2)) (q (w 0x27441f789e10cb2 0x63a32cc9991642 0x1b0c42e8d7700c2 0xfbc4f0802113ba) (w 0x1eac09089391b9e 0x1de43c5865916ce 0x3fc4e7884113c6 0x27744cc89cb0d86))) (q (q (w 0x19661f789e10042 0x1c5c2f98c6513b1 0x336435387ab067e 0x2b043fc8905125a) (w 0x168422f8d1f110e 0x8fc11d865912d6 0x21044f187790f16 0x272c36180ff139e)) (q (w 0x278401089dd1332 0xd6c2f045a187de 0x1e746838c8b0c8e 0x27644ea85b509b2) (w 0x1e2c4ef87ab0be6 0x275c42089e30ef2 0x16841f4896b0346 0x3fc4e78b2113a2)))) (q (q (q (w 0x27744cc89cb0d86 0x19661f789e10042 0x13b445d88750695 0x1a9c35580690ae2) (w 0x21744998cd91aee 0x8ec32c8939125a 0xb6c16a823f0006 0xfa44b581a30f16)) (q (w 0x273c59089d10b42 0x26644e586c301fe 0xfbc4f0802113ba 0x48432d8ddc8007) (w 0x347c1da89ad08be 0x24b444589330ea2 0x1e2c11e823b1272 0x276c35f81a313ae))) (q (q (w 0xfbc4f0802113ba 0xb5600180ff139e 0x341c64e850906b5 0x16d45ec88b50bc2) (w 0x27644ea85a50c8e 0x1e7416a87ab0be6 0x1e2c4ef81a313ae 0x278c3bc80ff139e)) (q (w 0xc4ed86bf1082 0xfbc4f0802113ba 0x2f7455a8c1e8007 0x8bc010cc9718e2) (w 0x278c4ef87eb13b2 0xfa41f789e11082 0x2c844e8800312d6 0xe4c21a898c8007))))) (q (q (q (q (w 0x8e411e80e90216 0x3fe00189cd0f02 0x1a1c34286fd09a1 0x1e0411f82390002) (w 0x2faa0d1c003139a 0x1b144ee89e10f2a 0x2f6a16ac6bd0d82 0x68c16a89cb07e6)) (q (w 0xe4407c8827115e 0x10d44e8898d0446 0x14000823d0856 0xc4e687810472) (w 0x2d4c07f816d11f6 0x36244ed838d13aa 0x27343c08239047a 0x27545a980ff0006))) (q (q (w 0x27343c088bd0b5a 0x611e823f0006 0x1600186071399 0x3e63628d8913b5) (w 0x17146c484cd1ba1 0x27343c0823f0472 0x2dec4ee40ff8006 0x27846c489db0d82)) (q (w 0x1eca07cc6bd01f2 0x186c4ec41a387ea 0x272c0d189e10fd6 0x263407f86bd01f2) (w 0x27441c880e901e6 0x16b4000896b000a 0x8fc11c823d117a 0x275400189cd0f02)))) (q (q (q (w 0x130a000c8fb16a6 0x1f341c640058e42 0x27343c08239047a 0x65a980010006) (w 0x277207cc25705a1 0x1b0c36287eb190a 0x272c4f085f11b72 0x27344ef83db07be)) (q (w 0x1e6445c40ff8006 0x27443f689e10347 0x3fe000892f01fe 0x8ec07f8c35139d) (w 0x3fe0008885047a 0x193c5ad87310fc9 0x1fb44ec89e116d6 0x3fc4b589d10fde))) (q (q (w 0x4ec4d68d1f08be 0x444289cf076a 0x2daa16dc23d0476 0x1fac4ec834b8b4a) (w 0x26b416d83f713c2 0x8ec4e783b50276 0x25ac0008885047a 0x2cdc4f042db81fe)) (q (w 0x25ac16d83e507ba 0x13644ed40ff81fe 0x1c6c4ee8da50d7e 0x376c4e542db8d7a) (w 0xb6c3a083631782 0x171c4ef87ed13a2 0x27642d286bd13aa 0x182c0e242db8fd6)))))) (q (q (q (q (q (w 0x8bc2d286750c2e 0x1fb42f889d112d6 0xb6c3f587ab13b2 0xc4e6878113be) (w 0x6000892f13aa 0x44f080ff15e5 0x3fe1bf83c88003 0x7163f88b0713a1)) (q (w 0xb6e49c880d0719 0x26321c9c0011bad 0xe4407983ef8c4e 0xe345c08cd887ef) (w 0x168630c89d88987 0x24d4303c7ab0bda 0x275400089e30ff2 0x27346b589e10efa))) (q (q (w 0x24bc30346598006 0x107c1c6860796a6 0x8e411e8219096a 0x1df44ea800113c6) (w 0xc4e68d6b13c2 0x124c4e8473188be 0x2752398c33f0e62 0x1df400089e30c0e)) (q (w 0xc4e68d6b13c2 0x1e561f98c368c0f 0x1e544e8842907dd 0x272c303838d083e) (w 0x8e432c873119b2 0x1df400089e313aa 0xc4e68d6b13c2 0x4ec4d68d1f08be)))) (q (q (q (w 0xfbe11e823b076a 0x44f187f10b41 0x181e6b589e113aa 0x313432cc7231949) (w 0x1cc64ef87bd1ac6 0x181c4e883ef0d7a 0x33621f7c00113c6 0x12d44e5833f05aa)) (q (w 0x20341c6841f0f2a 0x273411c823d10ba 0x277216ac2190006 0x1eac35f87cd9b96) (w 0xfbc4ed82d51272 0x274430c89d90bda 0x275400089e30c0e 0x27346b589e10efa))) (q (q (w 0x26b468f845f0006 0x8f411d83b50276 0x2ad43e642d592d6 0x2c6c4ed870d0d7e) (w 0x1eac4e886bd0e62 0x18644ec85ed0fe2 0x2d4c496838d083e 0x8f416a88851582)) (q (w 0x278c4ea823913be 0x35ac4f0877d0002 0x33f216ac003139a 0x277c3f889d107ba) (w 0x25ac00089e307df 0x35ac4f082d5139e 0x275400089e30b42 0x16863d18c1a85ab))))) (q (q (q (q (w 0x1c6c4ed86bf13b9 0x1e7c23c8bc70e62 0x1eac4e789d10d7a 0x2b0449786cd0fe2) (w 0x44f1887716a6 0x17c400189cd0efa 0x27646b589e105aa 0x8f416a83f70726)) (q (w 0x44f189d50472 0x27346b589e10efa 0x1b4c4ee40018006 0x43c489e10f1a) (w 0x446489d68003 0xe4e0748be885ab 0x146a1fbc9df170d 0x265a303c4dd00fa))) (q (q (w 0x16ec6f246cd828e 0x301c0e085e30aa6 0x181c36688dd02a2 0x1e8433d84f70d66) (w 0x181e00089d713be 0x54c4e7878b0769 0x275c11e823b0242 0x1f3616a89e10002)) (q (w 0x2784362860713b5 0xfbc4ec460785aa 0x277c1ee893b045e 0x372a413c2d513c2) (w 0x184155484188be 0x3a4443818f0ff2 0x8ec4208b031722 0x1e2c00189cd0472)))) (q (q (q (w 0x372a43ac2d513c2 0xaac030818b0946 0x8e411d88870ff2 0x22bc4208d1e915f) (w 0x21d416a89e10f16 0x3a44208b0290eb 0x8e411d860710ea 0x209c4e78003139a)) (q (w 0x4a303c2d513c2 0x237447185e70afe 0x1ec2da819b0c22 0x3a40c789d500e2) (w 0x272c1f988411606 0x277c11d87a10c0e 0x275c00189cd0472 0x273c16a89e10002))) (q (q (w 0x3a40844607904e 0x117c6b9484187e6 0x8ec1f988411606 0xc4e6823913be) (w 0xb544f0800113ae 0xfda420c827139e 0x1c843288ca5033e 0x277c5e38ce10e46)) (q (w 0x1e7443ac00113ae 0x22be00089d708be 0x1c5c3988d190e75 0x241466c86a7067e) (w 0x221444388fb0ff2 0x272c36188af1722 0x1e2c30389dd1082 0x8fc11d8827139e)))))))) (q (q (q (q (q (q (q (w 0x273416a89e10efa 0x189c4ea46078006 0xe34214898d104f 0x1e2c5c8888516a6) (w 0x1df411c823d0476 0xc4e682d513c2 0x22be6e489d89083 0x278442089cf07de)) (q (w 0xfbe30389d105aa 0x275c3f8826113b1 0x117c16a89e10002 0x98630389d107de) (w 0x275c4ea85b515ad 0x2d4c1c880e90002 0x8f416a89e10efa 0xfbe11c8003139a))) (q (q (w 0x27443ce8d2510e9 0x44eb89df0fe2 0x2212303c2d513c2 0x51c3e688dd07de) (w 0x44eb826102a2 0x273c0e289dc84c3 0x272a0e2c78b0f0e 0x44eb86c50e9e)) (q (w 0x34521f7c2d513c2 0x81c43d833f0e1a 0x302c24189d10852 0x315422f8b03139e) (w 0x3cc4ef823b0c8e 0x9844b58827131a 0xc4e682d513c2 0x44eb879d0472)))) (q (q (q (w 0x7146dc474f8f7a 0x27842f98003139a 0xfbc4e741c585aa 0x376422f89db1606) (w 0x44eb823b1b96 0x24bc3a789d9038a 0x2634079839116a6 0xb544f0877d104e)) (q (w 0x8e400189cd047a 0x27421f7c26112d6 0x1afc4ed87f10e62 0x24bc0e283ef13ba) (w 0x2634079839116a6 0x273411e877d104e 0x1d3c4ec82390006 0xb544f0826112d6))) (q (q (w 0xb543f889e084c3 0x15ac226860687df 0xfbc4e8879d13be 0xfbe4ec800113ae) (w 0x254c21483490985 0x89411689d1131a 0x1b9468b89cb045e 0x27843be8239047a)) (q (w 0x1af400189cd05aa 0x19d21f7c3ef04c2 0x1cc611684c38b56 0x372420f860713b1) (w 0x1df411c823d071a 0xc4e682d513c2 0x24bc0e288ae8e9f 0xfbc4b5874f16a6))))) (q (q (q (q (w 0x27520e2c2610d7a 0x191432083f70c46 0x2ad43918bc684c3 0x1e744ef844d194a) (w 0x2744303800113ae 0x278c16a89e10fe2 0xfbc13089d887df 0x44eb89e3038a)) (q (w 0xb543f689e0838b 0x8bc68b4261838a 0x2764303c64707df 0x71416a89e10fd6) (w 0x44eb826113a2 0x469c89d68e9f 0xb544f081c5087e 0x1f8c323843e8f9b))) (q (q (w 0x44eb879d038a 0x10fa413c2d513c2 0x2c0c079898d0452 0x8ec22f8479139e) (w 0x273416a89e10472 0x24cc58748418006 0x168c38788770e86 0x27741fb838d0f0e)) (q (w 0x1c5c38d8721086a 0x8a42b587e5131a 0x8e411e823b0c8e 0x275c3ce877d047e) (w 0x273416a89e10002 0x1f1441287c30006 0x25ac3e68841104e 0x27444ef81c50e9e)))) (q (q (q (w 0xb544f0843f04c2 0x203c43b4001838a 0x71651989748007 0x357201cc55b0071) (w 0x1afc15242398b6a 0x8f635f858c8477 0x2fca11fc3671af1 0x16d46c642618ef6)) (q (w 0xb563688d90854b 0x255a1fbc79114ad 0x1ef4591443f83ee 0x168e35f8d828b1b) (w 0x23923a7c7911a41 0xf4c63647cd8a7e 0x14b63cf852c904f 0x2e222f4c79b0bd1))) (q (q (w 0x1e0c49f48418f1a 0x18fe360863e90eb 0x359a457c79f1a19 0x2c08f48b58f22) (w 0x1b04294411b8236 0x14a629c85e8823f 0x2a5a067c79d019d 0x299a2f4c6c30d8a)) (q (w 0x15da45bc9fd00ea 0x1e0c34348dd84aa 0x342a471c6790492 0x18d2472c00101e2) (w 0x312c47146358026 0x36e249fc7870d7e 0x22024a9c77d1696 0xc6c20280cd05b2)))))) (q (q (q (q (q (w 0xed41548391071a 0x222c42e880d1722 0x413c878f06da 0xaa417a838c9103) (w 0xdb442e880d1102 0x1ffc15442f584f2 0x1e3c3608d7d064a 0x20123ffc11f04f2)) (q (w 0xed401482d9019a 0x23ec56083910d0e 0x1e0c42b885516a6 0x19e41d4809906da) (w 0x9e436082490f1e 0x6c1c842d98002 0x2641b6880d05ea 0x153c26842f58752))) (q (q (w 0x1a1c3428857803e 0xb6415582f511fe 0x1b043c188671162 0xdb43ff867904f2) (w 0x408f86ed0492 0x1ee42d988be85b3 0x230445684d08b67 0x16cc6a447b98a9e)) (q (w 0x153c17c82d90f72 0xbd447f86870d0a 0x18ec1d480990f06 0x104154811f0dda) (w 0x9e436086ab0556 0x16ce00086790f1e 0xaaa3dcc24f0721 0x1d0a440c27b00ca)))) (q (q (q (w 0x2b4a456c70d06be 0x1d9c3b48c570d22 0x1a461f881110f5e 0x22c656088cd1169) (w 0x1e0c1c88d370d0d 0x22fe3cf8d54916b 0x23063c4878d1549 0x10da4abc13302ed)) (q (w 0x1e7c3bb44379536 0x352a4bac7bd12d7 0x40bd8179019a 0x263609385d4819b) (w 0x4ac3d58d290765 0x3c004811c932f 0x21c608a8870823b 0x26663ce85bb0bd5))) (q (q (w 0x26b609b83750769 0x9844e5c8b11259 0x2b4a4e6c5f10266 0x64a4e7c11119ae) (w 0x1dd456c49d1845e 0x12da4eac3e9198a 0x150431649d786c6 0x1e2c51149d98a6a)) (q (w 0x1e4454349db8f12 0xb1a4eec9db145e 0xaec0c949df850e 0x21416749e18956) (w 0x278608883e913c2 0x278e17783351751 0x1c459289df05dd 0xdf40dc89d90a86))))) (q (q (q (q (w 0x112421c84470eea 0x4441d383a3088a 0x278a4efc9d507d2 0x27642dc81b90a86) (w 0x9744ea84490872 0x2cb415a82b104aa 0x277c159818f00b6 0x32e215ac3e90222)) (q (w 0xad41d082e118c2 0x64c0c7821900b6 0x277c1f481110566 0x13140388b78856b) (w 0xe843ba837d0b8a 0xad44ea83e90222 0x27841618b7893ab 0xfa44ef82b513aa))) (q (q (w 0x2544106898a856b 0x7e4100894e8587 0x1bd45ff42018586 0x24aa161c79b0d76) (w 0x2584008800d0026 0x21d647d887493ab 0x178a4ecc3791a85 0xeba4efc04f00a6)) (q (w 0x136c6a949e18276 0x4b431e85d493c7 0x13be45d84ee8c7b 0x2fe2519c0011859) (w 0x44a14a578002 0x27b600089ec9287 0x32ea13ac00104e9 0x43fb4a5d8002)))) (q (q (q (w 0x1e00080068fef 0x115a3fdc0010ff5 0x43fe44578002 0x201600088048ffb) (w 0x21a2433c00110cd 0x443148698002 0x2006000880090c7 0x20f2408c0011021)) (q (w 0x40d0483d8002 0x2b4e0008d3e8343 0x2ea56bc0011a95 0x468e40bb8002) (w 0xbf600082fc960f 0x197a000c0011099 0x162c3a1484d8bfa 0x20144298280961f))) (q (q (w 0x289c35f8a2890a7 0x29fc12489f09643 0x1a142a787029647 0x9243c1867911c6) (w 0xc3c182873c8e07 0x204e3fb88128e7b 0x44493406d80da 0x2c965488013001a)) (q (w 0x2cde385859f0e71 0x30525a5c4570a61 0x2b9459e4b678876 0x25f25bdc48f12da) (w 0x19b25c0c5ed1886 0x19c4454897d0836 0x13ac3f287f70c62 0x26b408f86ab0e2e))))))) (q (q (q (q (q (q (w 0x24dc445893311e6 0x2e043d58939125a 0x1b040e2879d12f6 0x1e1c3bd81f10cf2) (w 0x16146d94b8784f2 0x15842b58bc70bfa 0x261441984491636 0x1cdc28a4b8982de)) (q (w 0x2e1c27284b50e6a 0x24cc01c86830d56 0x24bc49683a511f6 0x168c3d582410496) (w 0x25ec3bd82791702 0x1e7c3ce898712e2 0x2e243b487850f26 0x2dec4c086c10cf2))) (q (q (w 0x1bec4c288331b96 0x31344bf84491636 0x12d239ac4490f7a 0x1d743534b7b844e) (w 0x222c5c0c933076a 0x47a5c3c939125a 0x34a43d54b89812a 0x1e940ac85e497d7)) (q (w 0x9241c845e58b7a 0x196632c8bc697e7 0x2fe6167802f0591 0x2ffe0fd82051315) (w 0xf2a603c0f31335 0x1dd43b3815307ba 0x306e0a98d00982b 0x2e5a132c2650d39)))) (q (q (q (w 0x2e5e1e38baf050a 0x307e006879d1055 0xeca616c3d51989 0x30d61b687910266) (w 0x27ea618c4a11861 0x169439c4c3786c6 0x1f52621c6f30dea 0x28b2625c6f30df2)) (q (w 0x1b246ca4c5988f2 0x2c92636c6f70de6 0x150c29f85390fd6 0x312c5578c311556) (w 0x1b3c6214c31893a 0x31b454d4c319862 0x32163d18cca98db 0x35c2648c6c70d69))) (q (q (w 0x1aca64bc1111936 0x24e264ec6b500be 0x29da5f1c26117c6 0x127425284a1192e) (w 0x269c0858a76992f 0xe3c6258aaf086a 0x9e41d8888516a6 0x3a43be878706da)) (q (w 0x2f845164c9f9936 0x128461b845f193e 0x30c4551849d094a 0x29da64fcc97142a) (w 0x32e60a2818d0202 0x32ee0c880d50325 0x221c3fc82ad00c2 0x32e451682791722))))) (q (q (q (q (w 0x22741b189fb0d86 0x117c19f8787193e 0x30c455184a50942 0x2aaa64bcc97142a) (w 0x325e2508c9715e6 0x360259ccb391459 0x129464b8a77021e 0x9e45c84c978942)) (q (w 0x32e63618c36993f 0xeba665c6e11555 0xe7a66bc2790256 0x28541b589fb057a) (w 0x117c6bf8d1b19ae 0x2a8c3c3849d0942 0x271423c8a2d1862 0x150c64b8db308fe))) (q (q (w 0x149215ec5390a7e 0x17cc2f88a911a72 0xaf4560892d0f56 0x150c64b8db3094a) (w 0x2a8c3c385390a7e 0x313c3bc86bd1862 0xaf624e86f30df2 0x30da627c49d1895)) (q (w 0x1eac49c888b19ae 0x11fc23c89c5145a 0x150c64b8db308be 0x2a8c3c385390a7e) (w 0x313c55787791862 0x1bdc3798d94989f 0x33f66218a9099b3 0xaf465c8c4f0be6)))) (q (q (q (w 0x325c6d98c311546 0xaf629c853f0a86 0x3042627c78f18b1 0x327c1b58a1511d6) (w 0xab442a8ac10762 0x2ce44fd82e704f2 0x1a433f8c4f08be 0xd9c1b189d513f6)) (q (w 0x325c6d984a1067e 0x2a8c29c853f0a86 0x127415e8aab1862 0x12743608c36893b) (w 0x1eca24ecc311546 0x2aac24e8a9b0dae 0x29da15ec4a1057a 0x11243ea449d99b2))) (q (q (w 0x1de43be8aaf142a 0x5e2250c6f30df2 0x1b6424e48eb83f6 0x1e4c3f0449d9536) (w 0xfa463983a29673 0x2f8c1208249142a 0x10d44a14be3867e 0x8ec62b8909142a)) (q (w 0x297c37484e50a0e 0x304613c877b0f0e 0x1cc618c1011139 0x145c2e2807d186f) (w 0x238c4a188fe989f 0x64c1f48a15086a 0x313c26680390a26 0x269c30c8aaf1822)))))) (q (q (q (q (q (w 0x310c2d2861b045e 0x29dc548864f138a 0x27344c28be30bda 0x18c45428a2d04f2) (w 0x1d9c3b4879d0f3e 0x297c37487e10fca 0x1e1c4fd86c10cfe 0xaf459c8aab0ef6)) (q (w 0x127624e86f90dea 0x2b5a289c2791399 0x186453b46e981da 0x33e41e54943955e) (w 0x79c34249a78792 0xb7467c83c883cf 0x2b644e742dd86f2 0x297e08789d0939f))) (q (q (w 0x2ce643f88351a59 0xbac5578c0d1895 0x2f8e36f8cd885d7 0x1272401c8030569) (w 0x1e6c3f0449d86c6 0xaf424e8aa31823 0x22c215ec6f90dea 0x23c450a449d8266)) (q (w 0x13be22b84ee9887 0x313e1da875f0e9d 0x316634b8daf0d29 0x632639c1370ba9) (w 0xf745dd4c978202 0x51c080818e9777 0x33e63f88a909973 0x321637b86f51909)))) (q (q (q (w 0x1d3a680c7f11555 0x222c0998cf199e2 0x342e49688cd1272 0xe92618c10f1861) (w 0xbfc3424d0d8572 0x336454d42fb85f6 0x1fc467e42ff8d7e 0x2aaa66cc2bd1486)) (q (w 0x9d266cccd916b6 0x1aa67ec36f06e2 0x4f460c406b9026 0x1fc4521481389d6) (w 0x290c3708d009833 0x2aba68cccd9057a 0xaf452186190fda 0x332c68c8a9114ee))) (q (q (w 0x54c1e342bd99b2 0x33663b4839e9997 0xe3412486d91535 0x3476434891e9a33) (w 0x24065ca8901190d 0xaf437986f50e75 0x42c0c64d1f8dc2 0x3496580838c9a43)) (q (w 0x34fe12487830719 0x349612487831a49 0x1bcc37a86cf0e75 0x1e7c5df4d43857a) (w 0x1cea5dfc6f50df2 0x1bcc37a8d498dca 0x4cc6214d4b857a 0x84c15581790492))))) (q (q (q (q (w 0x16a454d896100d2 0x2aac2f986bd0db2 0x24e441b885d1a3e 0x128439f85f30f56) (w 0x1bd415e873b0d7a 0x347c55587870de6 0x28b46a589fb04f2 0x12866a18aa3177e)) (q (w 0x1cfc25085a51521 0x290c15e86f30dea 0x94434144a1930a 0xdbc1c642518d0e) (w 0x9ec275823a92c3 0x347c3f68aaa84f7 0x128467c89430942 0x21a2250cd1f1556))) (q (q (w 0x9dc3fe49438646 0x4c422b498590c6 0x1e743f04a9b824e 0x197a5dfc6f50df2) (w 0x1be43f0882b0912 0x1e7c2a1853f0dea 0x10401f8c4e9057 0x2044428403f8266)) (q (w 0x169439f42818502 0x214615e86f30dea 0x310e28685090d39 0x117c23f8acd1389) (w 0x21464288a90989f 0x2a464288d1f1a01 0x21442e386611055 0xeb46e382c29057)))) (q (q (q (w 0x1bdc17682e704e2 0x347c55588510bda 0xeb604080c88587 0x18e409d8ac907ed) (w 0x2aac60c885099f3 0xb0c5514c199a3e 0x22c456483b304f2 0x17b43c486390276)) (q (w 0x222c68f8aab10a2 0xb0e49688cd1272 0x3064175c7eb05d5 0x214468f8aab142a) (w 0x340622f8de0942b 0x34626a1c13d0ff9 0x864688873b083e 0x128415e86f30dea))) (q (q (w 0x271449c880d06da 0x1df46d389fb0586 0x2aac42885ed142a 0x30644158a2d1a3e) (w 0x2d1432f87e48587 0xaf42a1853f0dea 0xfcc42886610942 0x12845488a43189e)) (q (w 0x369c49c888b0b8e 0x28543be882b145a 0x347c55588510bda 0x9fc40942c38586) (w 0xc8419286a68de7 0x20ae087818e9027 0x214468f82eb1555 0x30dc53b42eb9832))))))))) (q (q (q (q (q (q (q (q (w 0x126c0c68c2f0322 0x2efc5578c4b093e 0x2a1442884a10fd6 0x347c5558c190586) (w 0x1f6c2ee8776938b 0x22741c28bbf183e 0x27140a98151028e 0x14fc29c82ed0df2)) (q (w 0x2a1425086f70a86 0xaaa161c2eb0586 0xbae124867905ea 0x3482176cc310941) (w 0x1640f542f58446 0x2a8c3628c6c8a73 0x347c5558a7705fe 0x5aa29fc2c30d7a))) (q (q (w 0x2c5ed818f0432 0x2db4168826f05da 0xaf4173808517c6 0x2aac17f8aa3190a) (w 0xfcc16186bd1a3e 0x19845488a43056a 0x29dc29f89fb10a2 0xbfc55181d90942)) (q (w 0x2aac16186bd14ee 0x5ae37a86f71a3e 0x140a0ecc64f117d 0x146406485830156) (w 0x15dc01b8118857b 0x1a415741199aca 0xb9e44a846c8587 0xbb610b8229137d)))) (q (q (q (w 0xbfe12484290715 0x73e0e7844b1965 0x2452250c5a50a29 0x1b643a1453f80e6) (w 0xf7469d45438e0a 0x25bc39a89888b07 0xf7423c83ca8deb 0x1be61e78a308def)) (q (w 0xbba39ac2950d6d 0x5ac1e5846f08ea 0xc7600d831c8fb7 0x218a428c6cf1b59) (w 0x19ec6d543438686 0x1bda44ec6c70e36 0x1e7c1e846f78f3e 0x27ee1ee818c938b))) (q (q (w 0x120a50ac16b176d 0xd1c1a1448382d6 0x1c1436c869c8687 0x25862128960945b) (w 0x1262521c7d30d35 0x10244914a778366 0xfa41d344098762 0x2e1420688c2950b)) (q (w 0x1a5418587651966 0x313438286d9145a 0x2722461c16b0f7a 0x11e462a4a918c72) (w 0x10c41c54aa38f3e 0x1c6c6084aab8486 0x19ec38d8c90955f 0x11e43f14bb78f36))))) (q (q (q (q (w 0x9e43564bbf8f3e 0x30660a7891497c7 0x14b60b5852d1455 0xaaa60fc6c70d29) (w 0x26b422b802b003e 0x8bc5d884b28057 0x9a2259c16b07d2 0x19ec60f47118e22)) (q (w 0x2ad60b58ab4983f 0x2dc2177c16b05dd 0x5ac5734b7182d6 0x24f60b5893c95cf) (w 0x2e922a2c16b0a89 0x5ac5d44ba582d6 0x110e0b584429753 0x10ea5eec16b17b9))) (q (q (w 0x5ac5d0443b82d6 0x30860b58c209743 0x209a612c16b1849 0x5ac5a8482782d6) (w 0x5a60b5816896a3 0x2e2a618c16b1949 0x5ac65b4b8b82d6 0x312e0b58c94986f)) (q (w 0x2eba5f8c16b17e1 0x5ac0064baf82d6 0x2f160b58bc4801b 0x421a8c16b06a1) (w 0x5ac009401182d6 0x29ae0b58a6a8027 0x15d2067c16b019d 0x5ac274457582d6)))) (q (q (q (w 0x15ae0b5856a89d3 0x33ca5d8c16b1761 0x5ac3974c4f82d6 0x20960b588248e5f) (w 0x821adc16b06b5 0x5ac419402182d6 0x2f060b58bc09067 0x2e6a49dc16b1275)) (q (w 0x5ac0234b9b82d6 0x22be0b588ae808f 0x36da61dc16b1875 0x5ac31a4c6d82d6) (w 0x55e0b581568c6b 0x2eca5b3c16b16cd 0x5ac32c4bb382d6 0x5ae0b58b968cb3))) (q (q (w 0x2ab2204c3730811 0xfa44b84b978fd6 0x1ca46064c8587a6 0x32560a189149923) (w 0x3296120833f0551 0x1e7c23c8c6f134d 0x344944c6f86f2 0x34009891c996f)) (q (w 0x3466009891499e7 0x16742c98c6d001a 0x4c00889209a3f 0x1c8c5ee4d21801a) (w 0x1b9452a4d3b8962 0x8844c54d4b810a 0x32da6a9c2ed133e 0x1a726aac0130022)))))) (q (q (q (q (q (w 0x357636d82590e12 0x1f8a6b1cd851271 0x52c2448b0d0ede 0xd8c2574b0d8f3e) (w 0xd8c49e4d6595ce 0x2cf249ec449074e 0x4c4704b3d9066 0x2ad44eb48e1801a)) (q (w 0x2cf26b3cb29089a 0xd8c6674b3d8892 0x34ba667cb291862 0x19e43424d718916) (w 0x276662589d89ae7 0x312e3b4837b1981 0x312c12a8667186d 0x27641d083a70ed2))) (q (q (w 0xf240ee80dc8ccf 0x5ac177837f083a 0x1b7c66940dd8f3e 0x340088d1883bb) (w 0x33060428bf493b3 0x1a1a669c7231715 0x122c0f64d198cf2 0x35de38b87e483db)) (q (w 0xb3a6bcc6e51a29 0xbba1b2c3650dca 0x34b26c0c34f06b2 0x35145464d83825a) (w 0x36361f98d669b17 0x370a6c8c2211365 0x1e246cac12d03e6 0x36be37a89729b5b)))) (q (q (q (w 0x12c41a6835701b9 0x1be450c40dd88f2 0x36fe2c087de9b6f 0x31545e385850cbd) (w 0x5ae241816a9b8f 0x140a6e4c6e50a35 0x2e2a358c05f0d62 0x2cdc3ea8743065e)) (q (w 0x2b26e6c70b0b3e 0x526e7c6550cba 0x374600680130022 0x2c920eec25d03b9) (w 0x1d026eac6550cba 0x37662d28dd78dca 0x12c260ccc191461 0x1b940024ddb9862))) (q (q (w 0x109c126838c9bbb 0x238600888e0884f 0xbba679c01119e5 0xa346d0446f88de) (w 0x36466c88a249b43 0xd8c3728da51bb1 0x97436f8b609bc3 0x12e41ab8ae696c3)) (q (w 0x11d423747958f2a 0xa1c03882c688df 0x2fe413782c89bcb 0x14b62968aac97f3) (w 0x2ca4610834d0875 0x167426b85169843 0xde457e8bdc8b3b 0x379e281851895fb))))) (q (q (q (q (w 0xd925dcc2591771 0x52453343658106 0x2d046b241438286 0x187c51a4b41888e) (w 0x1d3a6b2c64b0c86 0x4cc0ba4aff95fe 0xd8c69d87e49bd3 0xac6158839e9a77)) (q (w 0xd3c6f5c7250e7d 0x28d26f6cb8b0fa6 0x18742714def8caa 0x17c14e4df19a96) (w 0xdec12a82ee9be7 0x13126fac3a1074e 0x12e20eec1dd169a 0x37de11081690616))) (q (q (w 0x1d1229cc05d0a71 0x1d8461b4df99582 0x30861148c208ec3 0x2e12018cc8d0061) (w 0x1a7261bc7270f36 0x28d2646c70709aa 0x37ba6fdc6430c96 0x12146c04def8cba)) (q (w 0x37fe2fe862a9bfb 0x112c700c7231751 0x52464a4e038876 0x147c2bc85028293) (w 0x1d9434c4c958a36 0x381e43c81749c0b 0xa7260bcc17098d 0x56c48a4e098652)))) (q (q (q (w 0xc845834e0b82aa 0x38360028502960f 0x16946608b711a95 0x38462cc8a349c1f) (w 0x3082709c59f0e85 0xfe45854c2187b6 0x7f60fe817487f3 0x3856111843b0971)) (q (w 0x2d2a587c6fb161d 0x28d25a5c4eb09ce 0x28ba70bc60d0c3a 0x37ba70cc9c70276) (w 0x351438d8e1b966e 0x122c5e34e1d8f7a 0x275a70fc79b0e52 0x8643ca844d15ce))) (q (q (w 0x333c3de80dc8f2b 0x4b40fe49d787b6 0x388649985b283fb 0x38825c9cb930ba9) (w 0x1a1447f88f910ba 0x38861b686790492 0x15d2711cd311569 0x2b042044e258e66)) (q (w 0x1f842c28c548813 0x84c5d54c558f7a 0x19be109866e9757 0x2cae1e48b2b134d) (w 0xe2a4f6caab13d9 0x1c7435c4aab901a 0x138e27185189c4f 0x26ba714c87902ed))))))) (q (q (q (q (q (q (w 0x1c743a04e2b8442 0x38be2fe8a349c5b 0x1c4634a87110d31 0x1c6c6e585f70e75) (w 0x1cc5334e319782 0x137413386989c67 0x1ade02d86b689bb 0x18d471ac5950e85)) (q (w 0x1a543df882509aa 0x1b1454546358d2e 0x1dac31a4e3793e6 0x18d63828c4d0096) (w 0x2d0a71cc7290d69 0x313421e8c31104a 0x1ef435e85e90e0a 0x151271dc9f71687))) (q (q (w 0x313a2a2c46f028a 0x18d44e04e3d85ee 0x8640a58c8e9c7f 0x6fc0478a56991f) (w 0x295e3678e30811f 0xed231ac6d90c69 0x2b0e3a587471586 0x1e7c23c8c8305b9)) (q (w 0x150a16ec3d306f2 0x18d451345438b4a 0x38c631a8a8a9907 0x3646099812d1b21) (w 0x2fe24ebc9d71905 0x2fe651383db050a 0x2092641c8790715 0x1c74056404b8096)))) (q (q (q (w 0x156c626873b0f7e 0x316434a830b060a 0x28fc382867b0d2e 0xa7c36286c3147a) (w 0x13cc713471d8d7a 0xbbc5d98e388f7f 0x16547164bb38f36 0x1c34183873a9c4f)) (q (w 0x2fde1aa8bf69c5b 0x35ca719c07d1c65 0x38bc3f14d738d82 0x1c2c50a84830e42) (w 0x1e7c3de8b1b0e1a 0x38e66f788be9c5f 0x1d32720cac11599 0x22fa108c0690422))) (q (q (w 0x1940bc474d9baa 0x11662068458917f 0xe32721c7290b41 0x18242e04e458486) (w 0xdfc404841d01ca 0xd601a855e81cb 0x30b22afc6511331 0x1b6464645c186f2)) (q (w 0x1efe36787be8c13 0x26b2404c6c111c5 0xfa440148e38f22 0x26663be8da69007) (w 0x2cf249ec3e71279 0x1df46cd49ad87ce 0x7463d181d0967b 0x33a616c6cf1a79))))) (q (q (q (q (w 0xbe405d40cf8cb6 0x24fe3bd893e8177 0x1ee231ec5af0c79 0x17c44ab47b98f06) (w 0x32363c78c9e92af 0x13ba035c1c500d5 0x1e3c5f144ef897e 0x109e3c1842697c7)) (q (w 0x2d8257ec3e715f9 0xf6c5944b6187ce 0x327e1148b9a9653 0x333a3cac3f30f29) (w 0x7643a64ccf87b6 0x1d363c88d0a83b3 0x34ea379c7910de5 0xde46254d0b87ce))) (q (q (w 0x31be1e98c6e9897 0x2d2a5a0c3e71681 0x1e3c56144bf897e 0x1c0e36087029587) (w 0xfa480c6c11201 0x11fc0e7403f8f22 0x2d2e0798dac839f 0x2e4a69dc6c11c41)) (q (w 0xb8c5fc4b938f22 0x16ce12485b297f3 0x199a06ec0dd1651 0x1e44000466787da) (w 0x2ca61ee893a8003 0x2d022a2c3dd0a89 0x17c45a54b41842e 0x34ee3c18d3a9697)))) (q (q (q (w 0x380a5fcc34d17f1 0xf6c06e4d3d889e 0x199e49e866681bb 0x24f632e86551b65) (w 0x1d026cdc48509d1 0x3232392c5950e4a 0x1fe42d94da79602 0xf7c3d74dad9266)) (q (w 0x172c5f147998f32 0x9e44428903076a 0xebc2e586aa8f5f 0x380e3c688851206) (w 0x38861d7868b17c5 0xf424a2c94516e5 0x1f92723c7630ede 0x37f639080051bfa))) (q (q (w 0x1472588c6d91621 0x1a2c3554e4980e6 0x38bc6698a149c97 0x1b3c70e4cd382de) (w 0x387c6cd8dca9c3b 0x81c0ba4d9b8f7a 0x3936407882e9c3f 0xa5a727c2470721)) (q (w 0x1b3c3df8e270652 0x394e01c85169ca3 0x385c613c64b184d 0xc46f84e179526) (w 0x394400640319a96 0x1d745de4df18012 0x2bfe099879115fe 0x304a72ac717023d)))))) (q (q (q (q (q (w 0xcc45db44418882 0x17f43f24e579b96 0x373439d862b0656 0x1c8c22a87050db2) (w 0x11563de8c4d1716 0x211444f8a7703ad 0x18ae0fb88891582 0x29de11783e91789)) (q (w 0x190c5358013196d 0x37bc6fe4cb78c96 0x122c70d87e49cb3 0x2e2c6fa4e1b8e46) (w 0x27d435f89f69cb7 0x1b0c5464e5d8bd2 0x38b43ea4e5f93e6 0x372c38d84830e1a))) (q (q (w 0x1dcc1e54e618f7a 0x1afc5084e638eca 0x2c7c5464a0f941e 0xc410d8e0e963f) (w 0x34265403187da 0xe42707c0110026 0x49e1b881271c0e 0x238243acb5310e9)) (q (w 0x3152732c6110c46 0xdac1e84e6788f2 0x21d636288749cd3 0x39ae306861d1ad1) (w 0x39b633d86c91705 0x28d2020c04109dd 0xbba737c6110c46 0x188c6e84e718656)))) (q (q (q (w 0x18844cd4e738c22 0x10b44334e758c32 0x10c443344218842 0x189c5374e778846) (w 0x4cc70f8215133e 0x2fce3c18bf2842b 0x2fca70fc5fd1ad1 0x1245ba4e79901a)) (q (w 0x39ee3c8813d076a 0x137c00880130989 0x13344bb44e189c2 0x22fe09888be9cfb) (w 0x102000c2430001 0x1062ea85d70c6e 0x197a121c133076d 0x35521dbc5330a6e))) (q (q (w 0x31ca31bc6110c46 0x43c4934c738b62 0x4f46874e7f8202 0x3bc07b8804827b) (w 0xdb469f4d0f9cee 0x34966928acc9cef 0x39247284e81953a 0x184473780a909e6)) (q (w 0x3a0e0028e6e9c93 0x117c742c499067e 0x3a1e52b8a451b96 0x3a1c744c4291565) (w 0xdb41d98ac1113e 0x29144ee8a2f0276 0x295c22f8e61138e 0x171c6e586cf1c3a))))) (q (q (q (q (w 0x1b4c33585ed1c3b 0x2b0444f8e849cc3 0x28bc3728465159a 0x188c72c8e6e9d0b) (w 0x3a144e34e598dca 0x1b947414e599cb2 0x39667448e589d07 0x1b0433c824903cd)) (q (w 0x1bec3828a9d0f06 0x1c840028739067e 0x380c24982a89d0b 0x34fc43e8b530ff2) (w 0x1b6454e86790492 0x39bc0548e850d7a 0x39644fe82790c22 0x3a1e7448a2f06da))) (q (q (w 0x1c8439f83071429 0x184473787d30152 0x19ac7438e8b9c5e 0x3a1e73085ed154a) (w 0x27f4741c3631d05 0x1ffc38c4e8d948a 0x2d4c49987af0fff 0x2a741248d3f10ee)) (q (w 0x159c74286bd0db2 0xdb43088e6f0152 0xb623d7ca2f04f2 0x18d454e870316ca) (w 0x1ebc20f84310846 0x189c4d487c9145e 0x1ebe23c872e8e07 0x1c0c5b2c79f07ba)))) (q (q (q (w 0x251c46c88c51d1a 0x261c3e487f31292 0x1c947374703948a 0x23660c7805b053a) (w 0x30c43e984ab1bd5 0x1d0c386846e9d0b 0x3a1c3814e8d8962 0x23042f68aa50bde)) (q (w 0x1e7c73347039cc2 0x299c0398d029cc3 0x31543b38d89021e 0x39bc58b84d901ae) (w 0x124c5ca4e879c46 0x21f45a987f91c06 0x1c0a249c67904f2 0xb8c13547039ad6))) (q (q (w 0x1dbc3ba84e915b2 0x18d41d383a10882 0x110615a844907d2 0xd3c16a88d9059d) (w 0x27f472d86e5010a 0x236650b8cd315f2 0x273e3b38769139d 0x136436c84c11b11)) (q (w 0x20ec04744c18e0a 0x11945b9862b1c06 0x258c32e89c70276 0xcfc19683550b12) (w 0x143c28385670e7e 0x2aa462b8e6f0fa6 0x334c51786271352 0x23e5c58723062e)))))))) (q (q (q (q (q (q (q (w 0x2a419587d30e7d 0x23c3b385b7178e 0x11045228b8b0e46 0x1b046698a2f04f2) (w 0x23e2608a9d0cf2 0x2b64315c26b0749 0x3472747c7670ed2 0x3a4638c8197068a)) (q (w 0x47c0eb8499063e 0x2b044828845113e 0x4ec5b988871112 0x2e1422f865d138e) (w 0x159c3908e8f178e 0x26a4554808f1a12 0x291414f816f0c4e 0x9e42608a9d0882))) (q (q (w 0x1aa047ccd3145e 0x92c27581951466 0xaa415686ab03ae 0x22243fc8905108a) (w 0x271c09d8b73110e 0x3a3c3908b850cba 0x124424a842d1a12 0x26a455481c5083e)) (q (w 0x171c4ee816f0c4e 0x334c5178279053e 0x1ae54e86790d82 0x18ec0eb8e910931) (w 0x2414422889f023e 0x2dcc44388891582 0x386c4e3813b08ca 0xab613c8aa9062e)))) (q (q (q (w 0xda42bf89e304d5 0x1c840028b85074a 0x39bc747837b0152 0xab45c584e90c22) (w 0x26a40e2806b011e 0x261c2208a450c4e 0x334c517816f0f7a 0x1ae2608a9d053e)) (q (w 0x1ac55286cf1c91 0xe5466988d9053e 0x17bc3308987142e 0x1c0c331866b0bda) (w 0x23e34887b280d7 0x1ee2035cd6b00d5 0x18446e342ad81ee 0x11063cf8479063f))) (q (q (w 0x12461c5837115ad 0x153c58d841f071a 0x9242d1827b0df6 0x24cc49c880d127e) (w 0x1e2436187ab125a 0x197473744958efa 0x19ae13c88b08cc7 0xdb413c8e4d02e9)) (q (w 0x10c458346918266 0x2b0459e8c35076a 0x5d4418882f16a6 0x3cc3c4813306da) (w 0x9243ff811e8e07 0x3a1c2e98a9d09ce 0x221c444890511a6 0x3a0c4fe8279076a))))) (q (q (q (q (w 0x2304552836d0276 0x16ca3ffc9c70c72 0x1fe44828bf301ee 0xdb4442888716a6) (w 0x21f43fc802a91b3 0x1fec07b87b9116a 0x19e446c813d11c6 0x9e41b682490d82)) (q (w 0x198c6ce8e6e93c7 0x2d9451787ff08fe 0x21a4218838e8cc7 0x175423484670e92) (w 0x20bc5a988cd1b7a 0x3cc1b68d831062 0x11e432c47ff825a 0x1ffa434c79f1c5e))) (q (q (w 0x8c12947ff8c72 0xe3c1c581b70f06 0x11b416b8405080e 0x30d41da83210ffe) (w 0x20bc41d8b531582 0xdb434881751062 0x8244348a2f0266 0x2314331898701e6)) (q (w 0x251c4a6884b1126 0x189c3f989a91292 0x2aa403587c9091e 0x8e52b88c1154a) (w 0x27f426085b31539 0xe3472c80e9004e 0x234c2ea8749071e 0x22245a987f9120a)))) (q (q (q (w 0x4ec1fb8885110e 0xea474486390406 0xea472c402786da 0x6de0118a45041e) (w 0xd2439f859b12c5 0x227c58d8499060e 0x32341778ac10e1a 0x1f9422f848b090a)) (q (w 0x6dc4fe8e6f0e42 0x271c6f78e89041e 0x291455288c1004e 0x2acc311806b0046) (w 0x6de2bd873e804f 0x38e4107c79f063d 0x6dc5c242538c46 0x1c341838e6f0e42))) (q (q (w 0x94c717879f0906 0x19842e38027145e 0x271c1018e1c804f 0x188c3de8d451bde) (w 0x8e0118a45004e 0x107c3508ab71c7d 0x2b044668b3d076a 0x20bc35e86bf16a6)) (q (w 0x8240ba8dc31062 0xdb43be878901e6 0x370a013c3a90486 0x1bec35f85a30712) (w 0x107c6268b1b1342 0x2cf2101c77d0f7a 0x39ca129c17510f2 0xb5e38286db1c6a)))))) (q (q (q (q (q (w 0x204c233824d05f9 0x20344998dbd071a 0x36e449c892d1116 0xb5c4d086bf0cf2) (w 0x80c12980f501da 0x26944c5863903fe 0xdb43be8789004e 0xea412186270132)) (q (w 0x11a4140440786c6 0x22c421884231cf6 0x94c56088cd1b7a 0x7e46c180f3105e) (w 0x2a844e189a30c72 0xa061d4824306da 0xa040138407131d 0x34a43a842818c4e))) (q (q (w 0x1b0c13c898b1b72 0x9e1b68789004e 0x2d0c4e18b4b1345 0x189c3be8281004e) (w 0x1c8406b8dd6804f 0x18443868db3156a 0xa061b186231636 0x24bc2e986a11331)) (q (w 0x21dc5a988cd1162 0x1f4c4db8db2880f 0x30c455a87230c22 0x188c1b18281089a) (w 0x9e44e587aa8503 0xa044b6848b8d86 0x26044b486390276 0x9e3be8789004e)))) (q (q (q (w 0x2a8462686bf1531 0x370c1298703083e 0x1df43c480f30412 0x1b9416542818266) (w 0x5e41c680610482 0x203441b877d0406 0x24e444583b504e2 0xb5c4d086bf1b72)) (q (w 0x4cc3c4862706c6 0x2bc57a420386da 0x84c25a894f1862 0xed4138820303e2) (w 0x1afc6dc89391116 0x1e241b182d71342 0x4cc23f862706da 0x9e45988db8815f))) (q (q (w 0x263a101c36d0d86 0xa044d18203015e 0x189c3c487bd0266 0x18446d940af8396) (w 0x24f43f242818e42 0x9c23f80af0502 0x379405940278c46 0xcf412087e50b0e)) (q (w 0x107c618838d0e46 0x2b34138845f0962 0x24e4496888b1162 0x8ac1b1813b06da) (w 0x12c2057c3f31ace 0xb42140cb1b0bee 0x1d043b385c50a22 0x1c8c39780e90482))))) (q (q (q (q (w 0x30c424f8b3d071a 0x266435e8281083e 0xfcc1b18d67015e 0x20f216bc36d0efa) (w 0x16bc4fc89f50a92 0x9f433684e70d46 0x23cc2e985d504f2 0x24dc47d88cd1162)) (q (w 0x1bec3d5892f125a 0x108c6268b1b1cba 0x1e243de841f0862 0x14461d480990efa) (w 0x219c12684c113e9 0x9f4233880513f2 0x22c456686f304f2 0x24b444588cd1266))) (q (q (w 0x1df43c487ab1272 0x152609d83a90132 0x3dc2a484c11cb9 0x2cf41c680e901de) (w 0x4ec20382d70a22 0xdb43be863903f2 0x1c8c3e98d488a23 0xfcc1b182811862)) (q (w 0x313416c89c08a93 0x17de20f84310846 0x2cf44e080e90981 0x203449985f71a7e) (w 0x1b0c3d58939125a 0x1ef42888549135e 0x14461b6877d0f12 0x1af42c38d990165)))) (q (q (q (w 0x9c44cc87e5067a 0x127c458892f0e46 0x21dc5a9822b1862 0xd8c16b8d670502) (w 0x2fcc54b42d787e6 0x2a8420f8d0f189a 0xe3407b80008a93 0x119c2a48d3f167a)) (q (w 0x2b3409e8c7304e6 0x222c40688cd1162 0x38ec3d58939125a 0x270c31c82d713ee) (w 0x1ef42888aa10fce 0x2641b6877d0f12 0x122c4c740018752 0x262c31c813b05ae))) (q (q (w 0x1df43c480011346 0x355c73240018c4e 0x184421b40f788fe 0x4f631187bd189a) (w 0x3a432a84c1086d 0x107c6188b3d03da 0x355c3118495027a 0xed4090880d08fe)) (q (w 0x1b0c3d589391116 0xdb413c87890efa 0x7b43088d2083db 0x864311879501ee) (w 0x9c000847f1aae 0x1df45a5884e8003 0x107c0748252804f 0x1afc51e8c4d0982))))))) (q (q (w 0x9e09d81ff004e 0x14740fc858b0cd9 0x189c04286e5132a 0x233447985d309ca) (w 0x1e243d5892d126e 0x2cf20f6c13b0c72 0x3134260841f01d2 0x27a216bc6bf147a)) (w 0x1eac0f6892d0cd6 0x101c013897305ae 0x1df43c486390276 0x4f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,344403974949499668362836152318240523477045),(1,11400619292548458135574),(2,15570952368),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(16,106115221594272),(17,76473708635018553075621941),(19,23112782523397199264953474243498217289143562969119),(21,4560924392418323822031692019704357676793511942),(24,5132014198391760265313636050083993),(26,108313439338637),(28,15302434965),(31,846844681869239042170750574599),(32,465525886129827612066691675434680695463940),(35,981902929958592644),(37,1139536612759666865),(43,113260906021007),(53,1139527810223382615),(54,19948751844240868136501252),(71,9187437916595204456601),(74,3088743),(76,1491011),(82,127008023117960),(84,136354073288824),(86,981897982156210240),(87,282133028771985818449056684499758806220496791818117151),(92,139104731537615),(93,4575283464424686755886),(94,13909241365938074451976),(97,53198824209243672341971077),(102,693273021172060340957357342726),(103,139102650802335),(104,125908376780947),(107,14027448510),(110,75565759801675965565051032),(113,1044962121103302852),(114,5071174397523272421231499501068471),(123,9335011874131810705448),(124,70124486732196270763475077),(125,2454463750953809558968432324689928),(127,9076653871010986516646),(129,138551350992993),(132,828755250437603476),(140,626461740068109465145184551058),(141,954862087519273109),(142,954862087519248519),(143,13208364209366676987945),(147,2352977417766600089743441606639635),(158,1139527817539059812),(160,139102650892352),(161,9150301217023463555192),(164,9297875169613139968124),(171,9298203975272059240620),(179,963870386419859607),(180,8301904129064263057567),(181,828762948294221974),(183,16980025517),(205,117112082899092),(206,15503966398),(207,16980222140),(208,14905446628855839596585),(209,2039991),(211,75564874335441879278280851),(216,574474002033395896488501248134),(218,7859258812695676240004),(219,1071986468653228208),(220,76170591758968490734878868),(222,959367887847751827),(224,127008023134358),(226,548888),(231,1108007567077138589),(232,1044962122311065775),(234,118211594346631),(236,1139522868192993376),(238,69217792390001096586739844),(243,2353026940507877404979661744947236),(254,84628054391829918900232212),(256,711654512695975969),(257,299617156619166284277745000470),(263,76472823195857748177117342),(264,2109588495873503591855074194915345),(266,5679701154385439038349441381900308),(271,123709018071185),(284,1121518367436087446),(285,13208413748962578186278),(286,13208413752811003355174),(287,106115489849489),(289,819741999438700567),(296,59156568563266547544185103954687098884),(297,2454389457624683023001919437324308),(304,13872496534515737878569),(306,8707908163811694452869),(314,2150190453584585897409895756611588),(317,108203325431501441642864647),(320,1139516821214789808),(321,15503999191),(336,1044943978355630216),(338,1121514519011123350),(339,139104999669933),(342,11363649242107862032389),(344,56826302738956097294770343),(346,8265100717857529208985),(350,38552277361872608387087029389998825608),(353,89464347790445215033270289),(361,13134604256868827963428),(362,1040432680737775752),(364,886396201694690895436865437737),(365,13909367482122682908708),(366,9335088435326482817192),(367,881448370804924729784841445381),(368,7268863942938726662278),(371,14462535618802949144606),(373,4828598669015099560052797649971023293461110822),(374,869283249305419806),(375,12483674284),(378,7859182271293958594710),(379,76473671809121789301661864),(381,107598678058756990325727277),(382,3456759802610970293228846808983953707041439748),(383,93091014645392451370721300),(385,126034501461787381667758092),(390,76171551115762211568451614),(396,84628054247701536751951879),(398,10920940888539839766533),(399,76473634897633538970468510),(417,14610298719827592028177),(421,15100797081),(424,106115355779217),(429,68009936612167476147945623),(434,101166412513425),(453,1387141674136010772),(457,117112081784853),(458,1116976830227611700),(470,7674638256168789745806),(471,1396149973036613654),(475,1008928926440464542),(483,855785096552431766),(487,106115154485398),(501,16711688373),(503,123709957873817),(507,11437373174605322534943),(508,16711491737),(516,1022574140041488761575365337126),(517,1135029716073283614),(524,1108009767241474203),(525,178126320082948),(528,14905446628856040898589),(531,11363649248705133297709),(541,106115557081245),(543,26296534901074886576562205),(544,76472823195857748378443934),(545,139100905914525),(552,75867068878839691840135316),(553,959381083598143624),(554,1139536614840238261),(555,1842008532686258180),(556,7084410015749225414812),(565,122058744193205),(567,106115691372716),(577,12819292332),(584,762594036336287854582221275142),(585,51343540962837332118279538259043721257),(586,626434233684929952762374299689),(590,124825059259460919339827225),(592,127558449938628),(598,959366237774938265),(601,8301904131263621701780),(605,1108007568822427798),(607,262474421489161483201370275844),(608,139103590588564),(609,123709957603473),(610,108311694327940),(611,109411205955716),(612,116008275722372),(613,124804368744580),(615,869298094525046960),(616,178125984538628),(622,1044961022799421573),(624,1031444175731146949),(625,574473094822490829554969542788),(628,1139548157161939118),(630,1468220762757849094),(631,3763487110841554223108),(639,999917328669024391),(641,1035945575865442438),(649,299612623073582792313586130969),(657,89464348029139843910148101),(658,981902380337037398),(659,1116998269093740641),(660,15503827137),(661,224305472905220),(662,999898631400939574),(663,9076798001594171441302),(664,15053020595190753755202),(666,112709740839044),(668,8191250673024489439367),(669,113809252466820),(671,9297848144166145523836),(672,120406322233476),(673,139103590686896),(674,8523265057398753271955),(677,130857723076784),(678,129660762420795607546511374),(681,127557107761288),(687,120410953269398),(693,135254829965484),(694,53498768002128574111096840),(695,139104060186805),(698,135255903707313),(699,1139516820879220900),(702,1044949476048183449),(705,869295344537772182),(710,9261130317297867784340),(715,7637744768020833730696),(718,1013422629388877957),(720,8781695141208258961583),(721,4464598511229095051300),(729,7261835529744121302002566739337220),(736,959367338091946117),(744,125908511531215),(745,12617996333166656798742),(748,3579060201952221798408),(749,1108007568822427783),(753,122060220711062),(754,122060220588179),(756,1035953266741813289),(764,130856783454367),(765,7932969250889076744342),(771,123709488111769),(772,15369609380),(789,564557484106178382911016960132),(794,139103590424764),(795,1139527817538994228),(797,13208332683068297371689),(798,103367511418528140332621849),(799,287233222680611878381157646344),(806,1071986467646464175),(812,1139545958608519357),(818,959372835784401053),(819,76472749291770269431701652),(821,1022569605757963434224976732182),(823,84628386437713650757304337),(830,15436906723),(832,139101174489276),(837,2941239),(852,76170185763930494244798588),(856,1076477972511776935),(859,74357498236005667501695111),(860,1071984270166769830),(870,127008022667411),(873,2040039),(884,2804215876716876439558),(888,1769982831532654650),(889,886468435123296014099766763527),(890,869278299288141848),(891,869295345343078550),(892,9298028307393566179382),(904,626467786025566774630070681732),(905,8449626711987856973988),(906,1135037413527748780),(908,201218077605934),(910,76471642451064060195110953),(914,127557241798831),(920,123709957546129),(922,74357498236005667501957255),(926,1071984268623061157),(930,1396180210076278806),(934,113944505517487427246546969),(935,103366404595866019574505497),(936,93696104699460626340372505),(938,13245293703768039637030),(940,114361021358189),(944,135254829793439),(970,1139516819939516569),(972,16711688375),(983,1139545958608470199),(984,136905708314808),(987,217896187293743957622208512008),(988,11363649242107861958661),(989,1008923978503233625),(991,15503843494),(998,1135034664748851407),(1005,74356059178275094828253334),(1010,15973728446),(1011,8486322015906839584791),(1019,1751936540138848260),(1020,3481897),(1021,1769950938648330244),(1022,1787965337157812228),(1024,1751958533056086060),(1025,959372835650085017),(1026,1823994134176776196),(1027,7748447747163028619411),(1028,13134545706772720951337),(1029,3514653),(1030,3547445),(1031,15237542059880044871702),(1032,1769972931565568044),(1033,108203214755541699262930991),(1036,15827450544176243048456),(1037,11474018942780788867080),(1038,123709487759495),(1039,3318031),(1040,127558852673712),(1041,3481873),(1042,12953534641),(1043,106115154485408),(1044,107598678076773038438522948),(1045,7859141721854412128389),(1049,139101174489269),(1050,3514649),(1051,3547417),(1052,1130504673687797908),(1054,262470492037476332793191841836),(1055,3547421),(1056,1022571721747150195846537592854),(1058,3514655),(1059,3547423),(1062,1008928926440472734),(1064,15503769766),(1065,252559716987521837668862312452),(1067,178128199131145),(1068,9076798001593969721415),(1070,3547433),(1071,124826092160020613624643610),(1072,15348127970173154623520),(1073,1783483730447679532),(1074,14499618272979467206722),(1075,1819512527466643500),(1077,1062977069301235887),(1078,869298094524858513),(1079,108202698242201285109932073),(1080,959376134184804486),(1081,118211795656837),(1082,126034981293335217824931860),(1084,2531609),(1085,160950945671151468505186172948),(1088,89464348038143194538647559),(1089,10367592619970448998420),(1093,3547447),(1094,1044949476517675141),(1095,1044949476047986823),(1096,8560316187477793636484),(1099,609136625549358428175966994566),(1100,127557309087877),(1102,15504023750),(1105,959382182505652371),(1106,3547457),(1107,3187015),(1109,846777897163571333),(1110,1139538263033618577),(1111,999900284628385964),(1112,124825059259460919339827222),(1114,257522057164172478927826354196),(1115,9150242661430939549736),(1116,2040054),(1118,126035018231867610875183154),(1119,84628054391816724827807751),(1120,136354877857879),(1121,139103590662340),(1123,139104999022653),(1124,2040023),(1126,3383639),(1127,720660063086346375),(1129,3514711),(1132,93997782959210404992327709),(1133,122060220588167),(1134,9334921796642577686697),(1135,80273342496875),(1136,981897982156013608),(1137,1396163716931960851),(1138,14942159953224739758086),(1139,137455463809199),(1140,1026900988382969956),(1141,84628054139606348930883592),(1143,950362887616233620),(1144,8412530502476195242009),(1145,3514721),(1146,116558031536260),(1149,3416421),(1150,3481957),(1152,292187098531873319065309487142),(1154,3481959),(1155,136904768495797),(1158,864771401797632064),(1159,7895918079571503816727),(1160,881451091183166767883663024196),(1162,1134987379439861884),(1165,963850593599782998),(1166,819735405523927094),(1168,1035908187637710950),(1169,124826092412252981700476978),(1170,684627416702812184),(1171,1008886589873487968),(1172,810728206269186100),(1173,657604719426961424),(1176,93696104744499372198453273),(1177,3383655),(1181,1139516820946346144),(1183,36573806527533662142373929),(1184,3416445),(1185,15089936610131060293671),(1186,1764730586463366487359115437015071),(1193,299617156656059775173943246868),(1195,84629271876933285769805832),(1200,11363757363134139375652),(1205,1126024165750923442),(1210,1139534964633034930),(1211,126034354072493372836585513),(1218,17613609726801645310645872814238875652),(1222,846786653651262990050518048787),(1227,20106967047813607907204522087234658329),(1228,13872496536165005320245),(1235,609136019573626447386241253544),(1238,139101174407337),(1243,1071986467579347120),(1244,711649014467035166),(1250,855784546461073558),(1254,299612018352387025176547868697),(1255,74659582035868850941395097),(1256,8301904129062719357064),(1257,1134992872366907445),(1258,981897982155816976),(1259,626462344531041783860570128438),(1260,1135026966690889852),(1261,117659958976631),(1262,136353804632183),(1263,122060220211335),(1264,11437373172956054994975),(1265,556767253001527639625914131648641593843741),(1269,15503966419),(1270,419247152002633912475140212972383449022470),(1277,7121267459154894831764),(1282,14430150863),(1283,125909182619784),(1287,8486529193585601749044),(1290,139104194322604),(1294,70126147164355531113824388),(1295,68915560935102388437680265),(1302,139103590449316),(1306,1117012568181407864),(1313,9335083949869669785764),(1317,125909181988997),(1318,70126147096801536703266948),(1319,887309742174822532),(1321,9150409303414520447096),(1322,127558449922184),(1323,16980435137),(1324,64986552030352146263359623),(1325,8560329705973257527462),(1326,3969690553638714945877731433676775144420655140),(1327,68009936535594184767242373),(1328,623990997887383082222459519124),(1329,1071984270032773325),(1331,1116972980930379896),(1333,123710025072775),(1339,76472970819338938034225305),(1346,7121289988698641997972),(1352,9297870650066969813079),(1357,15089828501747556081668),(1361,139103120662711),(1365,1950091627557322772),(1367,16779108542),(1370,12953575596),(1371,12618009843414641926169),(1372,7121289988699581522068),(1373,11363739315200122454036),(1374,118211594543302),(1375,7261870196598804012851693875413014),(1376,3383607),(1377,35365138975855109248172054),(1378,2393542229418190921537392270819348),(1379,15973728467),(1380,12617996333166656643094),(1381,11437512784544503603222),(1382,11437373172956055117855),(1383,122060220809366),(1384,118211795476633),(1385,32038895664264827462058000),(1386,123709488226454),(1387,342311506240749574),(1388,117112082702469),(1389,1013428126947401881),(1390,93091568025196665124397081),(1391,833250051756654632),(1392,1067452076055625780),(1393,130306355986532),(1394,833265441161150488),(1395,106115691282591),(1396,7121271962204766388360),(1397,108203214782563847118823494),(1398,9150310206077084893214),(1399,1112492474403037332),(1400,7121159369465303056526),(1401,2039992),(1403,1108016365116547231),(1404,833250051756556328),(1405,1135030266366623900),(1406,9076667382909313130665),(1407,2109625641027444646751466701504537),(1408,2548021),(1409,36572293687334791633207316),(1410,14698602694),(1412,123708950970527),(1413,16711614633),(1414,999900284628230297),(1415,127555160875089),(1416,139103590695108),(1417,1062975421309026473),(1418,833201119059836952),(1419,125908376821907),(1420,833231906056503320),(1421,16980476092),(1422,123709487833223),(1423,8486529217774857560160),(1424,8486529194685113376822),(1425,8412679160296561352741),(1426,1008926177124515936),(1427,116561186119852),(1428,1139516820879048857),(1429,4990042273254063605149242020479144),(1430,869294244422164616),(1431,139104060145843),(1433,9335178530961818656944),(1434,16711868600),(1435,139104194724045),(1436,93392766430894901254365206),(1437,959370087072440467),(1438,11363739317949035880468),(1439,118210855846020),(1440,7121258456903845126292),(1442,869295894964723865),(1443,3088693),(1444,855785096552530070),(1445,299616552193145460409961259033),(1446,8449437547607555735699),(1447,1035950524204638342),(1448,105015844151461),(1449,3416373),(1450,833250050884157480),(1451,10367606130769331109908),(1452,7010591510958125162646),(1453,2040040),(1454,6641553030194527731764),(1455,7895931627206777421888),(1456,1031430429688012936),(1457,725165861937872960),(1458,139101174423705),(1459,8301904129064263073949),(1460,1139541563179573424),(1461,123709018071193),(1462,1040432680804884615),(1463,1071984268623323333),(1464,1013424278723928224),(1465,11437373174605322436639),(1466,103367622126017478889357334),(1467,8560158546095726968968),(1468,869295894495019144),(1469,7121298999746992775313),(1470,1108009767845642418),(1471,1121512867863363608),(1472,8377402724799867251619418779992086),(1473,1044961022799683748),(1474,139104731644126),(1475,933442456991607486040481513494),(1476,13909340484167639949353),(1477,139100905971886),(1478,11363716799950899028004),(1479,1031424932129874068),(1480,11437512784544503603238),(1481,232759326963785807757710770198),(1482,89464348029142593159110694),(1483,138546586148961),(1484,9335160511064878760114),(1485,869295895434494109),(1486,8781695134059420057773),(1487,130857454665901),(1488,9298230997419579539660),(1489,16845750444),(1490,869295894964723869),(1491,869298093920936096),(1492,9298230997419579277484),(1493,84628386437713650757320721),(1494,828761847977156741),(1495,828762948696899734),(1496,7121303501147932459156),(1497,8560329705972452130985),(1498,828761849185280148),(1499,15504023718),(1500,9335097462319832473769),(1501,7932969247039242313876),(1502,217903744076384856869003640854),(1503,137453853221047),(1504,15503728817),(1505,58337681405931764137058449),(1506,76472970675218802156044448),(1507,139104731644094),(1508,11437512780696078565398),(1509,8560320698775009263749),(1510,103367511405016790554009622),(1511,1126030763625996447),(1512,84628054238689389224984581),(1513,9076653869361651695667),(1514,16712007895),(1515,4990042272347147856988088550359193),(1516,1108007568553975958),(1517,828755250907390100),(1518,106115557138606),(1519,623979815286658158755778363540),(1520,828762947488784519),(1521,108202919607636518030991401),(1522,118211795779732),(1523,107598678076773038303895588),(1524,117112082432069),(1525,11474419814281224454232),(1526,130857454641328),(1527,113260906135695),(1528,7121298997548305088657),(1529,11363649242107862130708),(1530,123708347064456),(1531,7674633752569565028488),(1532,574473094121388438019575152694),(1533,72241914774010535626440844),(1534,963857191877664901),(1535,711654505246302225),(1536,9076811512392852299974),(1537,118210789040275),(1538,9150553435095270719608),(1539,954848886466486293),(1540,7121271974300736553108),(1541,1126023616330735799),(1542,869298644079460476),(1543,954849988259815447),(1544,137454927274174),(1545,8412562077158187901096),(1546,7933050317332106633369),(1547,74356280539203979342659716),(1548,76167972019532010070442038),(1549,999917329071923353),(1550,6789217068524942598277),(1551,129757876101316),(1552,1013416031312748701),(1553,1044961021591658672),(1554,869298094524858527),(1555,15101190304),(1556,1013428127618302111),(1557,123709488226464),(1558,135255434215631),(1559,828750302635278469),(1560,139101174472878),(1561,7121298997547902492832),(1562,11437373172956055117849),(1563,139103724880079),(1564,8523251547150365376687),(1565,9335065917328413089937),(1566,75564874335441879278280861),(1567,869295895434641574),(1568,68009752068147399820951688),(1569,1062975419496824969),(1570,74355727132375417971966087),(1571,138552693170293),(1572,819750800968704151),(1573,9335052405979573805214),(1574,139105000005820),(1575,1139545958608470197),(1576,846777897163456533),(1577,131404995559591),(1578,139104731390142),(1579,959382182505652377),(1580,71335183677961894102401192),(1581,9076870068535266099366),(1582,1022420481855627428),(1583,1022418282630906004),(1584,968391031027835033),(1585,1126035159524974767),(1586,130857253478576),(1587,1013430327111630998),(1588,8707800057628622971040),(1589,123709488152726),(1590,123709689569415),(1591,8486371569251938271392),(1592,869295895300382880),(1593,103367511432038939214929939),(1594,950343643813716100),(1595,75564874317425281745617030),(1596,9298023808193663434908),(1597,8449437547608159715461),(1598,137455463809135),(1599,9076874545743393079471),(1600,84628054130599149541924872),(1601,1265544484197007380),(1602,869296445055221784),(1603,108203214782563847118823462),(1604,8523251547150365401238),(1605,123709488251030),(1606,11437445230550093045801),(1607,7121271975400382390425),(1608,8818584104862645395580),(1609,6789122482486937452679),(1610,8560325195776425787526),(1611,7859141725702904266899),(1612,959375034069352613),(1613,828750302635262087),(1614,9076870068535266394247),(1615,1013416031379972253),(1616,954848893111279751),(1617,127558718603469),(1618,10921269719486788083750),(1619,1135011022027219100),(1620,125358553636981),(1621,135255903682739),(1622,959382179284066437),(1623,9113650940298956841093),(1624,127008693616775),(1625,135254829940908),(1626,9297978755151536250903),(1627,1013432525396541492),(1628,7933059319581075726472),(1629,828750302635253896),(1630,129757943226544),(1631,129757875667113),(1632,123708347064473),(1633,8560113493055814828164),(1634,7859141737249454235781),(1635,138553766912117),(1636,125356406153333),(1637,7932955736791659626649),(1638,869295894964854944),(1639,1139516820879122592),(1640,7047444454062500708488),(1641,1139547057448984696),(1642,84628054144112147782762501),(1643,93695551328666361425813529),(1644,1112492474403037348),(1645,68915560935102388437680260),(1646,1044961022799421613),(1647,124825944730198607066185750),(1648,139103120842942),(1649,1108003720128938134),(1650,201218077605927),(1651,106115690315806),(1652,869298094457921700),(1653,1116998823278739486),(1654,9150589481488167305336),(1655,37222603058978762911321896711393214600),(1656,56830784658962734433899197080849817622),(1657,981897982156128310),(1658,139102650900639),(1659,130857722839121),(1660,846844682201284956692020650015),(1661,855785096552300583),(1662,2150190453584401461496005454520324),(1663,886400735277397602011667947561),(1664,15972687935),(1665,936862535100989575),(1666,139104932839614),(1667,14430126287),(1668,9335169511116435325048),(1669,999905232900497577),(1670,56826339632444244713873556),(1671,262463237855265752723526688774),(1672,869298093987987615),(1673,1035925232349929606),(1674,129757943177392),(1675,15101313184),(1676,107598678058758090038738980),(1677,93696104730988573316341785),(1678,1652879341253935148),(1679,1135030815786934396),(1680,1035947774888738918),(1681,16980082861),(1682,2048738790276218430029222100934687),(1683,16980418748),(1684,3088695),(1685,9224480049372071608498),(1686,84628054238688839737745430),(1687,14899724463),(1688,139103590424749),(1689,869298093987979421),(1690,1139548160517480621),(1691,2924853),(1692,15101255840),(1693,32644797613767974375989252),(1694,8560316177031829520541),(1695,11363649245956354228265),(1696,127558852821199),(1697,119989097627488584571437060),(1698,16779108574),(1699,1639378441399271473),(1701,123708212846745),(1702,869298094457921684),(1703,1044962120297414791),(1704,1108003719927685270),(1705,869283245211238428),(1706,981897982156111924),(1707,13893091487),(1708,869298644079050780),(1709,15101190334),(1710,125907236135081),(1711,9187325324955051303060),(1712,8744801651410431770822),(1713,13909236878833135034399),(1714,1117016417612570744),(1715,1139516820946231456),(1716,119860996194508),(1717,249),(1718,9298127387684947132540),(1719,959374484917608601),(1720,14899601567),(1721,107598678076772488547999780),(1722,93696104699460627078701094),(1723,14899724399),(1724,129757473013929),(1725,7121271962204766388372),(1726,108203214755541699464142895),(1727,93696104730988573517668377),(1728,12483698857),(1729,84628054391823321830498329),(1730,15975272215088604815391),(1731,1040449725517054102),(1732,125908377288852),(1733,1126023067043938400),(1734,1139516819939524761),(1735,16711688345),(1736,58337386136381010359820311),(1737,1108007568553951367),(1738,20106967047813607907317098882370052116),(1739,11363757332347545362452),(1741,139103724544159),(1743,138003609215111),(1744,8523251547150365376681),(1745,968373436022988947),(1746,8818588628804915822788),(1747,11400551742402673942569),(1748,127008023158934),(1749,1071984270166999238),(1750,8621046651157975999391358970568708),(1751,684615317376630808),(1752,1013416031648350367),(1753,981897982155882520),(1754,959366236768223379),(1755,9298028290349390544948),(1756,13872496543862660726837),(1757,6937351642940008283642415571984406),(1758,124825059259460919809728537),(1759,1126035161672704199),(1760,1468229559052197894),(1761,2454463750953809558968432324689940),(1762,125908511531156),(1763,76473634897635738060832926),(1764,108864805871752),(1765,16980435134),(1766,1139548160249143477),(1767,1004414879975858240),(1768,981897982155915292),(1769,9076766473646994022553),(1770,1008928925768999008),(1771,130855843791017),(1772,130856984641705),(1773,9334921800491069735086),(1774,13892976809),(1775,136903627546777),(1776,69521536626559029465325737),(1777,12751593567),(1779,574473699359187614263772512390),(1780,84628054391824421409202196),(1781,1062963875161702575),(1782,9334989363831664713897),(1783,1117015316825890936),(1784,8523377658934980837509),(1785,1035937327917416615),(1786,6936804533563708219540),(1787,8301904129064263000223),(1788,1860050971695439894),(1789,1117016417612955768),(1790,1044957173233557663),(1791,1008928926306238620),(1792,9298203973619302129836),(1793,8437739917780722073242583626604582),(1794,1112516666678870180),(1795,11400484171913575448596),(1796,1035927981732978822),(1797,9297983259302731743356),(1798,8560325195776627441798),(1799,124809201172684),(1800,9150598490336890814584),(1801,129757943013552),(1802,7121271971552024567961),(1803,1139547055904981088),(1804,9150404802561591402519),(1807,122609775263948),(1808,2231322579062277784231813463719958),(1809,139103590424767),(1810,135255568162993),(1811,127558852665520),(1812,11400484168065083408392),(1813,8301904120267162320926),(1814,1139541563179245741),(1816,9335061413729053474912),(1817,1116976830026424440),(1819,8412724196295184293984),(1822,76472970675221001380733096),(1824,15237402452140222750751),(1825,1044962122512392367),(1826,93091568025196665124528169),(1827,1130507972356915350),(1829,93998336375069806460190758),(1831,93091567993669817861308421),(1832,1040445325591249030),(1833,1026935077538537608),(1834,13208945173718607781929),(1835,139103724937391),(1837,9334881263145949929620),(1838,1035953269896061033),(1839,8486511172590022500448),(1840,139102114029751),(1841,1022421581367271574),(1842,1139527817538895912),(1843,1139545959548068023),(1844,9076653868810755031091),(1845,139103322144974),(1846,127008962683044),(1847,1139547059462455416),(1848,105015844151468),(1849,1139527817538797596),(1850,16980385820),(1851,11363649245956488470569),(1852,15975335260535250034708),(1854,126037785180420023637155881),(1855,8265100695865148883040),(1856,337597993417555398603645537157751930953759),(1858,9334989363831933214881),(1861,1139547059462267000),(1862,626467785250654900348788334768),(1863,611611296037855641310686675092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728368 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c6ab86110159 0xc1c2ca873e83db 0x2b438687211636 0x7b4242861105de) (w 0x9c4da8dcf1ae2 0x188c3de8001147e 0x25c407989928003 0x107c32c838f0f3e)) (q (w 0xb5e5a58992804f 0x171c14080dd162a 0xd8c14f877d0f7a 0x2b24096897081bb) (w 0x2ad43918027142a 0x233406e844d1862 0x1eac49c892d101a 0x2fe206ec77d0f12))) (q (q (w 0x275c618872316d2 0x3741b186bd0d7e 0x25c206ec3870b8e 0x9c50a8ac90486) (w 0x11346188ab50e46 0x24b44668939101a 0x1e7c16b8970804f 0x18443868ab51b8e)) (q (w 0x171c3d580271636 0x9e313877d0f12 0x279c3cf8e671cc9 0x18e406e80270d86) (w 0x26ca013c6270cc2 0x171c0138ce7041e 0x33dc33640278cc2 0x133441440dd8fa6)))) (q (q (q (w 0x23cc06e420f8df6 0x197a16bc7ab126e 0x1f9430887d3136e 0x30c421bc723080f) (w 0xfcc6b38281093e 0x1c8c16b448b86c6 0xb5e21e8c31104a 0x1bec288c2490b45)) (q (w 0x313458d8a270a93 0x122c4f386c305ae 0x26cc4c9863903f2 0x19842e3802716ca) (w 0x189c3be87890f7a 0x9c2208a28804f 0x9e00086610b8e 0x2d9426481170369))) (q (q (w 0x33cc008800d0026 0x355c31386230c22 0x41c3802708fe 0x1f4c18381b6804f) (w 0x1c8424181b5970a 0x6de3cf80ad1b8e 0x371c241870d1636 0x188c33085c70c22)) (q (w 0x40138a1b0f3e 0xb5c24481ec85af 0x600080271436 0x19b44b9858b0af9) (w 0x189c4ca81f91b06 0x139435e871d13d2 0x23cc49685d31332 0x2224560883511a6))))) (q (q (q (q (w 0x117c1c38acd0276 0x373c4da86311b96 0x1ef46a28a570c46 0x18440db40278002) (w 0x286c241870d1636 0x351452b8dcf004e 0x8c3f880011b96 0x19842e387bd0c46)) (q (w 0x2145bc400180d6 0xfcc258402387e6 0x1d241c7402786c6 0x2d4c46685d51592) (w 0x6de0ba8831105e 0x7b63b387750791 0x19aa16bcd631331 0xd8c14044418276))) (q (q (w 0x17de09982028afb 0x2c6c38689ad0c55 0xe9412085a28c57 0x1da45008a29144e) (w 0xbbc55a84368cbf 0x10de226843d104a 0x198e13084411259 0x31c07480350b89)) (q (w 0x1d0411a82c51b86 0xd8c2be8daf096a 0x161c33189e50916 0x7e439080d70fca) (w 0x33245078d550276 0x1f244d8899115c2 0x313452b86230c4e 0x2ad46e387670f7a)))) (q (q (q (w 0x10dc3088b1b0e1a 0xd62e386610f12 0xe940ff80e91b85 0x168c2898241135e) (w 0xea412187890ef6 0x5d4074862a858b 0x7fc220882f15b2 0x90c16289c113ea)) (q (w 0xbdc72e83e91b5e 0x1d9c3b48035135a 0x295c3e48ab51b8e 0x1bec30887bd189a) (w 0x198421b8b1b0e1a 0x13ba01ac3a90b8e 0x5d42e98c7305be 0x23ec46689810632))) (q (q (w 0x24bc49683e9106e 0x371c13082f71272 0x1dec2b389f71cba 0x34844d6883303f2) (w 0x270c4d187e7152e 0x188c31380351422 0x18443de8c4d14ae 0x1e2421b8b1b0df6)) (q (w 0xd61d485c70cc2 0x1f9413087171711 0x27044d68833135e 0x18c431c89b11386) (w 0x10dc6268a57006a 0xd63de85c70cc2 0x1dec64282431b85 0x26b417b80e903f2)))))) (q (q (q (q (q (w 0x26cc4c98b21144e 0x1e243cf8a010cbe 0x1bec3de8c4d14ae 0x2ad46e342c59636) (w 0x18443868035058a 0x19842e384371636 0x1fc4000806b0c4e 0xd8c1f384b0806b)) (q (w 0x1c8c2e38406858b 0x26d433189e9069e 0x23346dd42df9716 0x1eac49c892d1116) (w 0x122e22f84378f12 0x19843bd86bf05be 0x280c4da813b0c72 0x35c36c873885bf))) (q (q (w 0x184405687050e46 0x1b6439d457d8c46 0x28f4382857d0656 0x280c5c5872305be) (w 0x1dec362843685bf 0x27a43e98cbe8afb 0x117c1958a3d0afa 0xb7c51f8dcb1cae)) (q (w 0x4ec50186391716 0x370c57242df936a 0x9041d28cd901d2 0x1da435f877b0b46) (w 0x18ac2458bc68c57 0x4ec3c486bf0cc6 0x28f43bd8b1b0df6 0x2b439087bd189a)))) (q (q (q (w 0x122e3118a030c22 0x1d043b982b70561 0x27a43688dab0d72 0x117c2bf857b0afa) (w 0x122c51f8dcb1a8a 0x184451e80ad0e42 0x1ef409d82df189a 0x26540fc86390c46)) (q (w 0xac64da8a030c4e 0x1e7c16fc483063d 0x280c0b782b11436 0x1ac33085c7006a) (w 0x35c201ac7f10002 0x10f46aa82ef0caa 0x11fc6ab8449089a 0x106c318866c8563))) (q (q (w 0xac38b88b30fca 0x23cc34186f3023e 0x217447d88cd1266 0x24b449b824b1116) (w 0x9842d18939125e 0x1e241d4809904f2 0xae33c86bf0ef6 0x3dc01582dd1239)) (q (w 0x4c006820d135a 0x27540088d211aaa 0x4f43088e730df6 0x355c1588b1b047e) (w 0x11fc313862314ae 0x2b0c5c387aa8057 0x4f60998baa81ef 0x8361f38255073d))))) (q (q (q (q (w 0xd4000806b0055 0xac62428d568057 0x35c430884e9015a 0x280c3de86231b9e) (w 0x43f880350056 0xc6447281748057 0xfa42208987105e 0x2a944a58c5505ee)) (q (w 0x1fcc4fe8d09189a 0x20cc4d6844914ae 0x26a453287c9091e 0x28bc09d87bd0c4e) (w 0x207c0d0403599a6 0x65c2b98043014e 0xd240eb81db0ba6 0x222424c884511a6))) (q (q (w 0x9e42208b73113e 0x33e2021c4650276 0x372053cac1119a 0x10c5528dcb0656) (w 0x107c5c583170e46 0x26a40fc86391552 0x27f405388ed0c4e 0x271c6698a2f148a)) (q (w 0x1c642168d1c81bb 0x76c0cb83270086 0x2414422811f03ae 0x9e45b988871112) (w 0x1232021c4650276 0x1dcc1bd86bb0662 0xe946f8826a8343 0xe5410a8986863f)))) (q (q (q (w 0x15fc0d0831f01d2 0x2a943cd8dcb1a8a 0x159c3908a9d0086 0x3746848c4d0a7a) (w 0x19844fe80a7105e 0x271c0fc86391552 0x188c3de86271352 0x285c6698a2f02de)) (q (w 0x16546f64043948a 0x15ec6eb40a79cde 0x285c053804281bb 0x199c1a780dc814f) (w 0xa7c57c81111bea 0x37650b8d090e42 0x36046fa837b1a19 0x162c3728741069e))) (q (q (w 0x23b40fe866d01d2 0x3744c38dbd105e 0x189c4d481f90c72 0x1c846698a2f08ca) (w 0x10c0538a171a12 0x18e40358035148a 0x189c4d489c703f2 0xd60158001142e)) (q (w 0x35c473782b105dd 0x285c311816f1bde 0x601a80010056 0xae2268ab50cb1) (w 0x25d201ac7930d02 0x35ac000404386fe 0x1ae36e8b5a8003 0x29e09d813312d1))))))) (q (q (q (q (q (q (w 0x37617182e50919 0x6dc0ba875316ad 0x203418e8bf28343 0x34ec6b988ff10ba) (w 0xdb43c186c10492 0x233456441b784f2 0x381c5f94215905e 0x34fa18fc0f30412)) (q (w 0x231c69f444d901a 0x5ea242c36d036e 0xfd4585448b9906 0xed43ad8e4a891b) (w 0xfc40474573977a 0x2bfc3af8572811f 0x278c7308a248ae7 0x2a2c546899f164a))) (q (q (w 0x18445068a5113e6 0x295c31388c10c32 0x18ae4a689490c46 0x2c943908d57080d) (w 0x1864308849b094e 0x171c38286231636 0x35c7428c68880f 0x10f459282ef1c46)) (q (w 0x34c458d86190c22 0x18ac20387050c46 0x123c00087c90fea 0x126e69b838a880f) (w 0x37aa315c5850e7d 0x197e21e8c31104a 0x76416f46638b32 0x26fa0ecc6230f3e)))) (q (q (q (w 0x6d450a42df87ee 0x362a0dac7210f3e 0x1eac4df84930cba 0x2d4c560892f07ee) (w 0x28941b6838d10ee 0x107c3088b25036a 0x188c3de877d0f12 0x450682491476)) (q (w 0x2b0432e82de8927 0xe3454688771a8a 0x2894214836d036e 0x18440ec899f164a) (w 0x2c6c37d870d0c4e 0x2a2c71b82490926 0x28343be89f30b8e 0x451d86230f7a))) (q (q (w 0x26fc19f843e85bf 0x1c8406b8d570e7e 0x116436c8e2c8927 0x1c840da8a250926) (w 0x189c308899f164a 0x188c16f8705189a 0x28345498a3b0f7a 0x351216fc4070002)) (q (w 0x186416f44078c86 0xfa4289897c85bf 0x31543f282f70c62 0x2a345928a250e42) (w 0x20cc52b861105ba 0x188c54589f30892 0x124e09d857c88b3 0x26fc13c84651289))))) (q (q (q (q (w 0x25746ab8a8d0416 0xcfc1aa832b0d9e 0x2c942ca873f0e72 0x285451286110fa6) (w 0x267c20f8b8b0e46 0x82e0b786230c4e 0x133412088ef18ad 0x380c47d86830d0a)) (q (w 0xd56088867904f2 0x1b3c72880510a39 0x10dc1aa8a8d10a2 0x19742bf89bf0276) (w 0x2f1c5c2845f0c62 0x1bec3bd81111d1e 0x285451285951636 0x2a2c71b816f0e42))) (q (q (w 0x188c3088b2513e6 0x117c3188dbc86ab 0x1eac5e38b85125a 0x25f41ff85f105ee) (w 0x1c8450a8a2506aa 0x28ec1058611164a 0x27cc311816f08b2 0x2a2c3bd8e370f12)) (q (w 0x82e00082df1526 0x38c217bc1111571 0x35c21aac67f0892 0x166c4ae44598cba) (w 0x126419f83490e7e 0x11945b98ac1113e 0x9e422c89bf03ee 0x395c0da8a8d144a)))) (q (q (q (w 0x107c5c58b250e46 0x28ec3118b1b0c22 0x267c105870506aa 0xb7c313800113e6) (w 0xb7e2f88d948417 0xd565608cd71549 0x1c92105c6190415 0x184459283630dca)) (q (w 0x389c58f465d8c46 0x165474646678d7a 0xa02335c3630dca 0xd8c1f9865d1862) (w 0x197623f8d568503 0xa044be8b4b137e 0x267c545877b141a 0x184459286670c4e))) (q (q (w 0x26b400083630c46 0xa060008a930416 0x6d60ec81b51a45 0x15fc21f8dfd137d) (w 0x1654002851d067e 0x6d451286e5010a 0x76651d85c7141a 0xfb472d834f1bb9)) (q (w 0x267c59281d90222 0x76631186270c22 0x3cc512813304a5 0x171c50681b50852) (w 0x6d651d82070be2 0xdcc52e82f310cd 0x24c431e84990eba 0x116421089bf08ca)))))) (q (q (q (q (q (w 0x81c5478a51062e 0x15ec6a244218ace 0xae42d18741151a 0x1bec1d282410582) (w 0x396c2748b1b06f6 0xfc47284211716 0x20dc47d88cd02f2 0x24b407488a51116)) (q (w 0x1eac6e18939125e 0x1ef43bd878914a2 0x289409982070be2 0xae6390816f142a) (w 0xadc6da88ab124d 0x10543b98b8b051e 0xd3c6c087bf02ce 0x199c6cd8dcb1a82))) (q (q (w 0x285415c86bd163e 0x2c9439081b502de 0x25f43138611133e 0xa0451d862303b2) (w 0x2a4c10585c71516 0x188c59241678002 0xbba0ecc611036b 0x1f045dc8d8110d6)) (q (w 0xa0636d87050ed6 0x1cec06b840d1b01 0xa0462687210e72 0x59c38286db03b2) (w 0x2cf2000c20b0002 0xfc402416781e6 0x118443380ed01ea 0x109c6e1817908c6)))) (q (q (q (w 0x222c1b68133186a 0x233449c880d106e 0xfe3c487ab125a 0x15ca000c6190001) (w 0xa0613c820b8266 0x35da15bc5f10bed 0x24b43a6884108be 0x35408b42b98266)) (q (w 0xa063c682808583 0x2d6a000cd6b0001 0xf6c267434f8dce 0x31540cf8e1e882b) (w 0x1e4c01a802b1a0a 0x8bc594403594f2 0x2e605c8e6a8843 0x192c61b44278f3e))) (q (q (w 0xd8c015841488b3 0xdb469244158f3e 0x23342728cf088c7 0x9c441786b91582) (w 0x4cc3c887b702f2 0x2e63c980b88ae7 0xd8c3de86db1665 0x1f243f88a3715c6)) (q (w 0x190c6b4457f8cfe 0x233431885d28bef 0xae6099892d0572 0xbae42e827905d5) (w 0x25e2333c4491c79 0x1f941f486310a26 0xbac50488330cce 0x24b4499811f0e2e))))) (q (q (q (q (w 0x32a453a82611272 0x29cc4f78a710d8a 0x2822333c00114ae 0x199c51082dd092a) (w 0x29bc2f68a5714e6 0xd40008a7113de 0x1d9432c42dd8002 0x1b6422a863518b2)) (q (w 0x1f245718d311c46 0xb7600082dd0cfe 0x1fc422acd6b14f1 0x29bc16e8495946e) (w 0x18e405742dd8002 0x282453787951376 0xb7420a8a21135a 0x2be49c880d0002))) (q (q (w 0x107c2278c0712a5 0x372401d88908cb3 0x7c40bc80610596 0x117c1388659096a) (w 0xae461a83b509ca 0x20dc05789790266 0x1afc4cc89391116 0x28245108a7306da)) (q (w 0x1054372836314ae 0x1e242f68ca9135a 0x29c416e8a6f14f2 0x2be16e848d0002) (w 0x2bc2bf848d14f1 0x125416e800114de 0x2822057c00114de 0x188453b899b13c6)))) (q (q (q (w 0x292433385f112f2 0xd43c48a7113de 0x25240008a5714e6 0x1f2424787f5129a) (w 0x39aa01ac0af0cc2 0x401a8a211cc2 0xd4c6184035815e 0x2bc01a86350a86)) (q (w 0x10a42328462806b 0x18845b5899b1376 0xd451b85a513de 0x24e216ec0af0002) (w 0xfc1308497089a 0xdb416e89790be2 0xd451b8a751492 0xfe00089ef0d8a))) (q (q (w 0x10b41a287010605 0x1fec40880910496 0xc9c38c891710ca 0x76c0cc8195032e) (w 0x8ec3d585c903ae 0x24b413d811f0c76 0x22245608905108a 0x9e45b98885110e)) (q (w 0x4ec0fb86c50f22 0x37342fb409188ca 0x1ef436784591a8a 0x39ac15884e88333) (w 0x2444dd864f1ae2 0x18844cd819914e6 0x32a43de803f1412 0x2bc4f78a751492)))))))) (q (q (q (q (q (q (q (w 0x45388035146e 0x405c80ae806b 0x2466d38484807f 0x401a803f14f1) (w 0xfe2138a20806b 0xd600080af006a 0x1b6439c87211cd5 0x19fc3e48ae30b4a)) (q (w 0x2bc00080350173 0xd8c0028e6a806b 0x10fc4dd41998dca 0x192c0028dfd067e) (w 0x28dc3728e6b1cea 0x405780350332 0xfe0578001007e 0x1c6c3218b371ad1))) (q (q (w 0x7de3de84591a8a 0x18428c84cd04a1 0x13ac3fb81791092 0x3ac41b88fb09ca) (w 0x24e449782b901e2 0x4cc10387ab1b86 0x288401889790be2 0x282431084271336)) (q (w 0x29cc33c86bf007e 0x1b940cc8a3703ee 0x2bc52485c70b4a 0x1e245388035053e) (w 0x29e2018c0011952 0xd40008031069e 0x600080af0172 0xbaa018c45f1bc5)))) (q (q (q (w 0x35ca01ac24905a6 0x1b3c713403f8df6 0x2e62698b24815f 0x12d2078c2091bd1) (w 0x323a0ccc47f0432 0x20428b41f787ba 0x9466b782f68497 0x92469f849112ed)) (q (w 0xb760338a9a8563 0x2f4217bc06719a9 0x153c2d1430380ce 0x105656b8bf2864f) (w 0x115a09bc1371a85 0x2d02213c0f501da 0x136428c442d8226 0x1b7c5c1444d8dbe))) (q (q (w 0x22c435085d288b3 0x1afc51e4463919a 0x342644485947e 0x124671589e8891b) (w 0x145224ac0f313d9 0x37a224bc51f00a6 0x3cc6e144e98be2 0x16542cf800c8a87)) (q (w 0x4c427585d28aff 0x17de2d8898c8263 0x18d609681f302f1 0x17821b0c3611785) (w 0x2e7417746598c8e 0x1f0c3e281d10d66 0x1c6c5e08c110ed6 0x1fac547466788f2))))) (q (q (q (q (w 0x1a0e55687e50c8e 0xa0a348c7f11481 0x2a84141cd450ed6 0x2a0c3488a8f0c8e) (w 0x1b9e3f88a8e8d43 0x11e438d8dcb0d05 0x28ac5418aa10d42 0x1a8600984c68d07)) (q (w 0x19442f3800d0022 0x8e415285b50336 0x29d211cc0e914ea 0x1a0c55442a597b2) (w 0x29d2341caa10da6 0x22e455447018b6a 0x1c0e54187a50be6 0x20aa38ec3e51669))) (q (q (w 0xe0446f872580fa 0xf74348472f8796 0x11e434847399456 0x16d40ea87390e5e) (w 0x54c38e8aa914ea 0x2a0c3d287031306 0x306c53a46919456 0x136c1ad47038c8e)) (q (w 0x196446d84f111be 0xd6e53a85b517b2 0xd6a397c7ed1481 0x1a4454786470bca) (w 0xd6e5158a830f4a 0x19f41858c431495 0xf0c38689750faa 0x1fb43f18aad0906)))) (q (q (q (w 0x178434f8c0b1482 0x17943d28d9311be 0x3e21e1cc8b0c8e 0x314c1ab807f0dca) (w 0x11e461f87e5115e 0x1dbc3de8aad0e5e 0x364c46f85e10786 0x1c0432385e50f4a)) (q (w 0x45463d43579456 0x1fc43d78a408787 0x2a3c3d28b970d23 0x1a0c5418a2b06ae) (w 0xd5c59a8aa886af 0x8e473c43579506 0xb4c1b583bb11fe 0x19f43c1824912ea))) (q (q (w 0xf8c4fc87a51532 0x2ab211cc3d91426 0x1af436e82390fde 0x290453a85b517aa) (w 0x2e5c554423987be 0x2a0c34f83570472 0x2a62169c6831456 0x284c4fc8c4d0a22)) (q (w 0x29041e983db0056 0x2aa416987bd0fe2 0x2a0c3d286eb0472 0xd6c341869f1456) (w 0x139432c423986ae 0x36e449689330d4a 0x27e43b687870d86 0xf6c6058aa91426)))))) (q (q (q (q (q (w 0x1bbc37683df07a6 0x14b420042d38f4a 0xeee52087a70fda 0xf66008800d11bd) (w 0xa7c1dd8d6b1551 0x18741ec43bb8c8e 0x191c3d285e50976 0x33841df82a487b3)) (q (w 0xf8c55487ed155a 0x191c3d283bb13f2 0xa9651582d31482 0x1e945c2858107b1) (w 0x1782169cc6b0c8e 0xa9454743bb8b6a 0x1a0c54183570472 0x2b6c373423986b6))) (q (q (w 0x24b449986a509ca 0x1b0c3c3877d0f56 0x2d545548a131482 0x1bb41f283d707ba) (w 0x1a42152ca2b0dde 0x2bcc5548a2b0f4a 0xb4c54742a5854a 0xa965158153054a)) (q (w 0xb4e3818b97151d 0xa94169871d1551 0x28ac341835b0472 0x2f43d542399506) (w 0xa961398984817b 0x2a7a049c5510125 0xb4e54a8a7b140e 0xd5e3b187691879)))) (q (q (q (w 0x30940b484391049 0xcc4619416998e2 0xefe0958dc286b7 0x2f21ecc3db16b1) (w 0x2efa05ec069040a 0x1df45a543e38c86 0x333c1e98bc48803 0x313438286628a23)) (q (w 0x11bc02584b08a5b 0xf4c2bb844904c6 0x29b42f281188aa3 0x144431086190ce2) (w 0xa62288c0010aa2 0x1f6c1e682e30382 0x3c3d285bd02b2 0x186453645518702))) (q (q (w 0x154600085510aef 0x5c40798c9f1335 0x1782310c85b106a 0x1efc539466389e2) (w 0x2d4c5f98e6b19fa 0x266c07981711062 0x18841578347193e 0x30ec4ac80691492)) (q (w 0xaac13886c50492 0x23d40fd80170c42 0x4840af81611376 0x92461d895900d2) (w 0x2b5473540178d8a 0x282459a8a79002e 0x29b44bc89ef14e2 0x14441d480010472))))) (q (q (q (q (w 0x20c200bc6190aa2 0x1a437d817110ea 0x12a43b689590faa 0x4842f081f10462) (w 0x164c56a84f10cea 0x39d473580f30c8a 0x29c45048a790f4a 0x1864536897913de)) (q (w 0x4288801707be 0x17843b6852c802f 0x1e94735864509e2 0x186400b800114da) (w 0x156c3358d68802f 0x14ea11cc3db0c1a 0x13c428b88db00fe 0x39ac32285e50b26))) (q (q (w 0x1845bc42398472 0xe3c43f883502e2 0x2d641e4812106d6 0x107c24f8c31050a) (w 0x28243be80f30472 0x7c4610899b0f4a 0xf6c59a8a79199e 0x4640ac87da8473)) (q (w 0x308411c837911ba 0x186453689790f4a 0x5e000801707b6 0x29fa08cc5810e7d) (w 0x191433142398e0a 0xf7e03488ea868f 0x29fa00bc421002d 0x10864f88a870d8a)))) (q (q (q (w 0x2e42288c7a51ba5 0x1e745c2452d9a52 0x17965f583ae8aa3 0x2822310c79d0cb1) (w 0x1b7c34e46598efa 0x13f46d5466389b2 0x10d40b3466b8e4e 0x5e400d817482cf)) (q (w 0x9fc275820a8d07 0xd7c065420b8f22 0x17cc53c44eb8b52 0x1a9611880c88d23) (w 0x1b762e285ff0c59 0x69e3e0843d034d 0x10f644e805f176d 0x66a373c4331c89))) (q (q (w 0x317c5e546eb8eea 0x13242f046ed84ce 0xdfc41246ef898e 0xf9c5ee8df48e03) (w 0x195c3288d548e07 0x1cbe0008a0a8e3b 0x243239cc6d71439 0x1b0c3d547538fda)) (q (w 0x1e4e28685e68ec7 0x2d4c47d8be70f71 0x21f2127c24f0f06 0x1e561b688771b5a) (w 0x58a3d7c2211851 0xd823dbccf51546 0xde44b5436188fe 0x1efe3228d928f73))))))) (q (q (q (q (q (q (w 0x116a3e0c6411b25 0x1f9e20682e308fa 0xf561ea828b058d 0x17123fac12b1755) (w 0x16c61f47ff821e 0x207e1bc83d3079e 0x1fea414c1110741 0x19e40f3482b81da)) (q (w 0x9e45e441e784f2 0x210626c8a4c9077 0x4cc5c6887902f1 0x21064208d889093) (w 0x22e2329c6530975 0x3c2425c5c50ece 0xdfc17740f18bde 0x4ac59c47db8fb6))) (q (q (w 0x225a427c0f31576 0xdc2e246b78d6e 0x1894309800c90cb 0x1e8427e8c0090d3) (w 0x21d601d8be490d7 0x35e2448c3ed0211 0x19e445a48938e2a 0x22961ed8b78912f)) (q (w 0x22d607984350715 0x2b5a0d7c603035d 0x16e445148b98a9e 0x13ec03785189147) (w 0x231e26c88a2918b 0x1712462c5a91189 0xddc3fb48db8b72 0xdde26888a91002)))) (q (q (q (w 0xdb413c88d90769 0x22a61ee8a589003 0x12ea44bc249112d 0xd8c16446418c82) (w 0x1ffa46fc3e711bb 0x36426347ff89b6 0x119456648eb806e 0x23fe3878e1291df)) (q (w 0x24c638386db0e85 0x24f6299853d0c59 0x11e02384f10019 0x24a24a2c60b1aa9) (w 0xbba494c151028e 0x2408b49478672 0x21b6113886c9293 0x117c23f8cd71361))) (q (q (w 0x1d041888946929b 0x25124a3c40d0e86 0xdcc15249458c2e 0x25a606b8674929f) (w 0x12c24b5c65b039d 0x333470a49758e02 0x35ac50b49838446 0x112c38f8ba8930b)) (q (w 0xd4c21d498b8876 0x26365d28217184a 0x12a4c7c59f1845 0x307a025c3531862) (w 0x1fac50c49a18e0e 0x1c7638e8ace934b 0x165431bc6371411 0x182c2c98d54935f))))) (q (q (q (q (w 0x26922c9ca090aaa 0x164e2c98a0d135e 0x26124d2c79f0ad5 0x1c2460f45938b26) (w 0x87e2d3821e935f 0x2dea4dbc07d18e9 0x1c842a849c186ce 0x1cbc32b872f0c6e)) (q (w 0x195c2a846378c6e 0x18dc50c45518e42 0x272e2c986749387 0x361a4eac79d0ad5) (w 0x13d422645018a02 0x43c656444d80ea 0x16d43ff892893af 0x24a46458a0c9253))) (q (q (w 0x188c38e49e38b6a 0x16d44f187eb1432 0x252238ec9851252 0x1fb450c4929801e) (w 0x283231bca170c6e 0x1c744b785f3128a 0x285a38ec5b51a0e 0x18ba38ec71d1192)) (q (w 0x14cc29e87cd140e 0x25262d2851d0a06 0x453685511cd5 0x1fb43f88a7b14de) (w 0x265e2f9899693c7 0x3602415c0f51055 0x27b63a087df0f8a 0xc1e20683071ce1)))) (q (q (q (w 0x178463585bd02c5 0x1a924fac79d0c8e 0x15c0f4435186a2 0x15e1bf81a507a2) (w 0x282c4bd80f31339 0x7a600f84d0834b 0x48e09181290ff9 0x1cd63d184fb0e69)) (q (w 0x201a4fbc5bf16f9 0xf061bc83a10782 0xa4c2d0833907a1 0x328c00943398f46) (w 0x19ec52d85a18b02 0xef41d048078b7e 0x4a1dec379081a 0x1a6434b855d185a))) (q (q (w 0x394644839b081b 0x16e43b6867b0f46 0x3862df80e10b7a 0x3841de88070d69) (w 0x38633d87a301b6 0x1f1c52d85a10d69 0x19ec1bc80e10eee 0xe7420640e58f46)) (q (w 0x3941e080d51912 0x106420987c7082e 0x19ec3d180e10eee 0x1c2434b40e186f2) (w 0xa4c66e82ee81cb 0x392149c0e10cf6 0xce41e682ef073a 0xa4c070837901aa)))))) (q (q (q (q (q (w 0xe92072c7a30cf6 0xa4e13186970622 0x3941498e4305dd 0x3861bc867b01c2) (w 0x38426e873511e9 0x137426340e58cf6 0x1e8c35a86b3052a 0x1452149c0e10cf6)) (q (w 0x136426386950e5a 0x394149873509ba 0x2e62070c0e10cf6 0x1b2407040e58b76) (w 0xa4e131871281c3 0xa561bc8bb5175d 0x24a219cc4e10d29 0xe6e2db85c50c26))) (q (q (w 0xef6305861711c1 0x26ba1e0c37f16a1 0x167c28f440d89b2 0x3cc640441389a6) (w 0xbdc45f87fc882f 0x1dac3e28bb285ef 0x8ec6728aea8833 0x185c51a455d8f0e)) (q (w 0x18640ec45a18c16 0x16fe3278dd483b3 0xf62049c3010125 0x1114106430188ea) (w 0xf663c88c72841b 0xf8a34bc1150dd9 0x11c40d343e38f86 0x11c62dd87c0834f)))) (q (q (q (w 0x2312376c6d9131d 0x1e4415b47138d9e 0x1cd63c38762856f 0x1b9a333c79f0ccd) (w 0xc1c4a346e78f02 0x1f060a788a88ec7 0x16ca09ec5ef0279 0x1e3c10145b386da)) (q (w 0x1ff636088968407 0xb7a108c3490421 0x3b409342df8f12 0x3de3c780f6824f) (w 0x79a2a1c77d0a85 0x1b0401a41e78d82 0xbae36082ea806b 0xac21bbc4bd06ed))) (q (q (w 0xcb405b42b196a6 0x2a7a062c0cb018a 0x208225ecaa70d7e 0xf6c6d048078b4a) (w 0x13544d0489788de 0x101e3e184069153 0x32ca462c5fd07dd 0x120c07f49478906)) (q (w 0x263e0028db281ff 0x27fa4a3c79f128d 0x2e824d0ca9f0d8a 0x2f0441049af96de) (w 0x2e8c19486b493f3 0x162235ac79b0ed6 0x1b0c4f74a0f8b32 0xb8c63c4a1394e6))))) (q (q (q (q (w 0x1324288891c942b 0xbcc3424511898e 0xf4c23783c885e7 0xaa66ba82a8943b) (w 0x289e3c0843515b9 0x28a60a38151124d 0x28ae3ce86471b25 0x28ce3e188a913b1)) (q (w 0x276240cc81910fd 0x192c3218a498c2e 0x29663058a7a9497 0x185c53d4a5b9a3e) (w 0x3d42d94a5d93b2 0x1fe44428b5317e6 0x29de1da8887120a 0x24b44458933157d))) (q (q (w 0x2b6453d4a839272 0x331c6e28a7a952f 0x9e454187349533 0x1372541c7870d86) (w 0x3cc48a8a190db2 0x1dc44ec89ab09ea 0x3446c4860b0c36 0x34653d80e90c2e)) (q (w 0x99c3b886d91705 0x1364451891515b2 0x2a865038a7a9537 0x2864565845f0fc9) (w 0x2d3c4178ac11536 0x143402989571b4a 0x182c68f8aa100c2 0x1e3434f84d901a2)))) (q (q (q (w 0x35ac5588a7b0266 0xae43d540d19512 0x344663850d897a 0x17c43c6869f09ca) (w 0x3465448d6b1562 0x331c2f8869f0a19 0x14366b58ab10f1a 0xebc204832510cd)) (q (w 0x9e408f82450b9a 0x13344ff86870a26 0x2394030851717ea 0x7c44d58dc301f6) (w 0x29a455686750c36 0x2a7c33c8a7b0266 0x23ec49c888b0416 0x1eac4968933125e))) (q (q (w 0x331c2f8869f097a 0x14346b58ab10f1a 0x16144ec440994b6 0x1b9428a84d3135e) (w 0x1024318851313fe 0x29ec54f8a5b14b2 0x1452204cd6b1562 0x13643058d1f0db2)) (q (w 0x2a2453d80d10812 0x27242fc810281a3 0x2e4c38b86310c72 0x10263a4874b01ee) (w 0x97436f88df0205 0x1024138827913fe 0x14363be8cc71432 0x97446e4585952a))))))))) (q (q (q (q (q (q (q (q (w 0x84c4b245f987ce 0x184041817911bb 0x28644158aba91bf 0x1a0c10489ab085a) (w 0x11b444a8a690ff6 0x22f2415c48f1392 0x22542eb86f10d46 0xeac415846d0b62)) (q (w 0x9f42f781330f1a 0x342c50c43ab891e 0x24e4318888b1596 0x4cc3c587ab086e) (w 0x331c12e8a188b63 0x11fc2d845d78efa 0x18cc31c83aa8b63 0x18ce2c7866c8757))) (q (q (w 0x3ec341806d097e 0x2dd441585af03fe 0x2ab41d583d90baa 0x82c0998a7b14d2) (w 0x24e4406827d13fe 0x23cc49688cd125e 0xeae3c587ab126e 0x3462286c1330a19)) (q (w 0x2a7c33c86851172 0x3ec03082c704ba 0x26ac10480f101d6 0x2e3450c83e7085a) (w 0x203447d83631392 0x24e44978467080a 0x9c428687ab0756 0x82c0998a7b0f16)))) (q (q (q (w 0xdcc41543ab93fe 0x12741da88e30c72 0x24e4496888b101a 0x3dc20483250f56) (w 0x4cc53d878b0756 0x17921d5c9ff0416 0x1016099878b0812 0x14342d88a91086d)) (q (w 0xeae4ff81330756 0x64a204c2090a85 0x1e3c480450d8436 0x1fc07c45af84f2) (w 0x13ae04b84ea81f3 0x16c609081331b6d 0x259212fc25f05a1 0x9140f345e5827a))) (q (q (w 0x1a8e03e853e83cf 0x1bc63e186550fc5 0x337a415c3ed1615 0x1c6c4a448958e92) (w 0x169466089af00ba 0x2a5404286e51a96 0xfb45238a610fe2 0x20ae2e3882b1562)) (q (w 0xfb415a808513a1 0x20ae4488a7b1056 0xf0c0398b171229 0x22460c78a7b143e) (w 0x1dd41be89d70a7d 0x20ac53d818f1122 0x23e0478ab08a7f 0x17f42be845f0fc5))))) (q (q (q (q (w 0x28c426c81b9153e 0x2bbc128876f0eea 0x4844ff88291a9a 0x272431c808f0bda) (w 0x29ec415853f0432 0x1f8a448c22f152a 0x36242fe8601139e 0x22f653d882b0372)) (q (w 0x174471c6cf0a05 0x14cc2aa85170a3e 0x1dd41d18c990dba 0x2244222849f117a) (w 0x20ac29f81810b8e 0x307229fc22f14f6 0x5260a489d70eea 0x6f45d68c9b1229))) (q (q (w 0x20ac53d853f0dbb 0x2e346878aba8a7f 0x231c13448918efa 0x10347368079122a) (w 0x2a9c4d084d90e26 0x34aa389c9ff0d86 0x18041be88bd8f36 0x16dc33d84dd122a)) (q (w 0x1364389851e918f 0x29ec2d489a10d7a 0x16dc01b8d888e27 0x165427d89d9122a) (w 0x2c5c351851f0a36 0x252645484d91cda 0x16dc26c88651cd9 0x29ec454859513b2)))) (q (q (q (w 0x1e6c51987e090cb 0x384518857308be 0x2a54109886504d2 0x39b42d285950e5a) (w 0x1a426c8c1f081a 0x26242f8871312ca 0x1b0c5538a7b1292 0x38635e89a113fe)) (q (w 0x195457b8bcf0709 0x9a469589c90016 0x139446385b70bb2 0x227438d8a3313b2) (w 0x19ec6a0879b087a 0x1a4454840d1cda 0x25244c4871312ca 0x27fc3618aa714f6))) (q (q (w 0x34aa1c2c6bd1342 0x27641bf87c70b6e 0x1e8c0e88c2d05de 0x746454840d0cf6) (w 0x2a5430580e313b1 0x136445480e1070a 0x2a9c4d086bd14f6 0x1ada070c9ff0d86)) (q (w 0x13dc33d8da903a2 0x3845448a7b0f42 0x1af44d086c3154e 0x184c4d540e193fe) (w 0x2a544638a190812 0x27642f881330c16 0x74445489891462 0x2a243c48a7b1292)))))) (q (q (q (q (q (w 0x227427b84f309f6 0x303467440e381c2 0x5440a3891483a3 0xcae1958368870b) (w 0x1cfc3a0868d0e29 0x2b1c06e85c50656 0x192c39087310fca 0xfb41a5832b8b32)) (q (w 0x276408883d707d2 0xfb654a860b0c2e 0x276408883a90655 0xcae0e5860b0c2e) (w 0xde40a78bdf18ed 0x16341958a31052a 0xfb454a861b0222 0x14340a4818c852b))) (q (q (w 0xfb454a81110436 0x8bc5d889688293 0x2764088864b052a 0xfb454a860b0c2e) (w 0x1b720a4c1491392 0x36fc55e418d8222 0x8bc50a84510f3a 0x2f6c4158a890c8a)) (q (w 0x16d432284ff05c2 0x5244158a8918c2 0x185c4ec861b07da 0x5260888a950c16) (w 0x2ac20c6c4ad0319 0xfa41f88a470fe2 0x6360a4818d0437 0x63c08481bd0d45)))) (q (q (q (w 0x4260a4821b0222 0x23e0a48103011d 0x2a2463084db0709 0x4440478b2d0a7e) (w 0x63408481810306 0x23c15a8102811f 0x2ac20a4c1490cc2 0x60c04781491616)) (q (w 0x23e53d818d0212 0xc0448a804f07a9 0x52626f82928213 0x9c413c8bb7154d) (w 0x175c5c18a7a8307 0x86e1468b76831b 0xa4e0ba82dd02f5 0xa5618985650e29))) (q (q (w 0x261215ac943123d 0x272a16ec9c30fd6 0x223a180c617196e 0x22cc0f4432b89f6) (w 0x22fc56b80cd0526 0x23345e683b2819b 0x269a149c7911582 0x1e9c4c243d598fe)) (q (w 0x103603f888c87db 0x114629987211741 0x1dc4526802f1705 0xb7616e8a0c895b) (w 0x2f6226fc3ed0c6d 0x13fe3cf815f0cb6 0x12fa286c71d1415 0x2adc09685f70d06))))) (q (q (q (q (w 0x97a25fc63903fe 0x4b42e9425f80fe 0x15961808a088a7f 0x1f9439089451411) (w 0x280c23c85650ce2 0x20822b2c2dd09be 0xb722ebc3630da2 0x280a180ca090602)) (q (w 0x186450c44df89be 0xfb450b87790cb2 0x143450445d985ba 0x14361f68a170be2) (w 0x1e742da83471289 0x6cc0e9434785ba 0x250450787d1013e 0x24e449784e5108e))) (q (q (w 0x7cc3d582df0e9a 0x1af43da845f0df6 0x1f7c3f2873f1362 0x192c4c885750e82) (w 0x251430d87210cba 0xb7426f878b0b26 0x14342ec83ed142e 0x282c2b28a010266)) (q (w 0x6ce1a3872f1432 0x222c6ec894d13c9 0x2e7c35e87ab1272 0x192c3f28ab506ba) (w 0x28442c989450e42 0x137c3c581b30f36 0x28041f68a1705ba 0x282428685d90aca)))) (q (q (q (w 0x123c5ae83008367 0x25bc16e866109be 0x156404e41b38366 0xc1c19b8cd10192) (w 0x209204ecbdd088a 0xd8c224804b1826 0x74c41984b083a7 0xaa216ec3e90892)) (q (w 0x9ce139888b10ba 0x231430b8c270a49 0xc0632f87d48553 0x1bec38281b714fd) (w 0x184429285950602 0x295c51189f11502 0x2ca46c686230366 0x1fac54487bd05ba))) (q (q (w 0x82154c2a914fa 0x1ccc6d2433787d2 0x1e7c1ee84b70aea 0xaa4536434788f2) (w 0x345c3258d688553 0x29f430c860d0c3a 0x28e43f687f11512 0x192c29242a98552)) (q (w 0x169430b86750c16 0x29b42f98a7d07db 0x26f2154c2a912f6 0x137e22f847f1a36) (w 0x6ca286c7210a49 0xfb45364337866e 0x1f94239882487db 0x11ce3258721000a))))))) (q (q (q (q (q (q (w 0x15663048ca50dd9 0x117c23f8cd71379 0x12dc3808bd68acb 0x2f740d9459387ba) (w 0x2ad461882a68bb3 0x2662153c7bd08fa 0x3134478452d8a5a 0xb7616e844912f6)) (q (w 0x17f406b84e114d9 0x9043f2873f1486 0xac5c687230eca 0x12c626841f1862) (w 0x24cc01a8a7f0e0a 0x24bc496880d11f6 0x6cc3be89991272 0x2a0436187bd05ba))) (q (q (w 0x217416140359b96 0xcfc1b3893912b6 0x313425a8db91646 0xf4c4bd802b0366) (w 0x288c49d8b290f3e 0x1ef44f886c3006a 0xa9c6e58a810f0e 0x1afc11c873a806b)) (q (w 0x1c8c0d289530d7a 0xdb420f8c31089e 0xd8c0d98a23096a 0xd46c689ad199e) (w 0xa9c6e58a810f0e 0x1fc43f58a391512 0xd615483ed14fa 0x25ec2f9812b0a85)))) (q (q (q (w 0x7c44d680270366 0x189c4ce878b006a 0x1afc3e9865d137a 0x35c180870514fe) (w 0x188c30885250f7a 0x29f452b8a8114da 0xb740d9404b8aee 0x29fc02589f1036e)) (q (w 0x35c18086fb0e0a 0x29f452b8a810f7a 0x188c30885250aee 0x127c340404b94da) (w 0x29b2025c0350096 0x2a8c2fe85250c46 0x12e0258a231cc2 0x8e62d286cf13f1))) (q (q (w 0x288c034881b0ac9 0x182c29242a788f2 0x37646bc87210e1e 0x8e454082a713e2) (w 0x2ad4252823112b6 0x11e45118a6d0256 0x25ec53e8221137a 0x2a2424787eb16be)) (q (w 0xa9e01a81f10096 0x8e415582791501 0x108426f88870ff2 0x904131836b00d2) (w 0x1c0c1d383a113e2 0x276c15380e9034a 0x11f423c8ab51446 0x25ec3d3849f0946))))) (q (q (q (q (w 0x256c114848f16be 0x2a243f58a7d0462 0x14320d2c0350096 0x19c430b87e50c16) (w 0x1fac53e81a514da 0xd601a804b1512 0x29f20d2c5a51bc1 0x1fb454487f10aee)) (q (w 0x6ca01ac0351472 0x1fac53d42a78892 0x41c08442a98002 0xd8c5c785c103a2) (w 0x74636f85f88213 0x303408382871229 0xdac1cf83a3198a 0x222c0e88271076a))) (q (q (w 0x17c43c487ab1272 0x404789890266 0x2d32161c25d07ce 0xb440288915020e) (w 0xb0c35e86970bf2 0xf9c000825d06c6 0x1c0c59d86a88587 0x236a16ec3e717ba)) (q (w 0x1ae448a88710a12 0xb54144871f00fe 0x12f41b18b6d05ba 0x259216ac3e70d7a) (w 0x18404180fb040a 0xb1a180c6d516ee 0xeac46f824106c6 0x2a543d58939106e)))) (q (q (q (w 0x4cc16180d105aa 0x17c43c4829f0b8e 0xf9c000808f1312 0x8d430b88928757) (w 0x1b941b185f9096e 0x382c04783650cca 0xde4106846f078e 0xeac51885c107ce)) (q (w 0x331a1b2c001154e 0x746000836503a2 0x97416181091461 0x2a4454a41098002) (w 0x17e2161c231043a 0xb543d543658d96 0x317422c43ab998e 0x20d449b83ab04ba))) (q (q (w 0x3a44b2820509d2 0x1e245ee870306c2 0x23c4c483e70be2 0xd86000842d1356) (w 0xb721b2c36503a1 0x2722144c28f0512 0x26241b0c2df06c2 0x3a416a8cc7011e)) (q (w 0x438181131356 0xde4106889687db 0x44c1b089aa841b 0xb54663870301d2) (w 0x834518828906ca 0xd86000808f1312 0x7c425783011ab1 0x117c02488530d06)))))) (q (q (q (q (q (w 0x10dc2e9849d07b2 0xa7c2f88a690f12 0x2624099869f07ce 0x1062024c8cd011e) (w 0x11f439487e90daa 0xd3402486310f36 0x20dc1b082e3062e 0x28c41d58939125a)) (q (w 0xd9466382d5041a 0x26242f887890512 0x342a024c001011e 0xeac496849d0c62) (w 0x262413885f10f12 0x7441988001011e 0x41c265420d8092 0x1b7c0c6825f03ba))) (q (q (w 0xd34143820d0212 0x1240e883e70002 0xfb40288b608213 0x744000810905ba) (w 0xa2c16e41098092 0x7440848a31050a 0x145a024c0010092 0x2452084c60b1a3e)) (q (w 0x2f7459d88ab103e 0x636518837907a6 0x28c41bc83d3187d 0x2464273871883a3) (w 0x241417b86ab0d4e 0x175446a88d1106e 0x27240f988af0c62 0xf0c2d886f91c16)))) (q (q (q (w 0xe1c3a38749198e 0x9c42f8878914d2 0x23c4c480eb03a2 0xf4c1bc86651356) (w 0x87406141dd9462 0x592106ce0b0187 0x171c37c820d037a 0x1a44b280610666)) (q (w 0x1eac49c885d0556 0xc5c148832903ba 0x74413885f10f12 0xb8c23a8c39154e) (w 0xe8c12080e1031a 0x28c41e9837901d2 0x7764ff808f1312 0x20d40bd81f106b5))) (q (q (w 0x5ee13882ab10b6 0xf4c106c1bd1229 0xa2406189648513 0x9040bd806100d2) (w 0xf4c047898913fe 0xca4199829101c2 0x5ee08386a88187 0xa440bd80c30745)) (q (w 0xa22061c3d306f2 0x77406186f917fa 0x17c40c681d10522 0x171c518808f1312) (w 0x30c3cc8ab08187 0x21d41d140c39462 0xde40b08d6d02f6 0xf4c06183cf1512))))) (q (q (q (q (w 0x37e46e140c39462 0x1e2c0788209105e 0x1d143d5418d8266 0x20bc41a8ac1126e) (w 0x310457341d18f16 0x25944e480ab0b4e 0x255c10281f300c2 0x63454a81d109d2)) (q (w 0x63622f81330be2 0x7cc54a8b1d1391 0x2a520eec1750412 0xe7c13188f1163a) (w 0x262423d8ae717ba 0x5d2144ca89011e 0x272409581f303a2 0x26240c6845f0512))) (q (q (w 0x319c4ec4289811e 0x2a5427c8ad50c2e 0x63454482890be6 0x3a4089817b1356) (w 0x336a144c08f1312 0x16d454b8be509b2 0x3344019809c85ab 0xf7c0bc896500c2)) (q (w 0x3034223845f03a2 0x35640f9812b093e 0x2a22019c08f1312 0x272401985f105aa) (w 0xe841d18bb515ce 0x30c047898913fe 0x28ac54a403381c2 0x63454485b50be6)))) (q (q (q (w 0x262407481131356 0x384019817b011e 0x7440ee409d8186 0x484544809d05ab) (w 0x5ec14489ab031a 0x30c01980e90226 0x384047898913fe 0x524478403388be)) (q (w 0x19243298a950022 0x4ac6a889c915ce 0x3a46c982d50242 0x171c22f808f1312) (w 0x2a543248bd8813b 0x2f741d3826311e2 0x23c4c4847b15ce 0x2a643d541498b8e))) (q (q (w 0x1e2c68d8ac1125a 0x27240ae81488513 0x23c4c4809d0512 0x3714478409d88be) (w 0x186c0898a950293 0x26242e3809d1356 0x98c1d3409d811e 0xa2623d8ae717ba)) (q (w 0x2a544b282311811 0x272431c83df156a 0x2a2404789890512 0x44c0c689aa8513) (w 0x331c2ea828901d2 0x234c49687ab0e92 0xecc0e888891582 0x262404e8a890266)))))))) (q (q (q (q (q (q (w 0x27622f878b011e 0x11c43df86170021 0x17cc2f88a951512 0x2760478989013a) (w 0x2740c6ca971229 0xdac3b9877506fa 0x3844ff80330ed2 0xdf40c640338186)) (q (w 0x347c316409d8eea 0x1d3c27285170aaa 0x17c4130892d119a 0x16b42da85ff1512) (w 0x153c066418d9312 0x1712066c6870d0a 0xbc01d8a9f031a 0xe84223808f0786))) (q (q (w 0xee0bd809d0746 0x101423683730769 0x1754020863904f2 0x27603381330f16) (w 0x272071c6c901c5 0x233424e889b0b9a 0x1eaa04ec8e51116 0x2b0449a83b50e96)) (q (w 0x1e2c15588550ff2 0x30c01d820c831b 0x8c45f8403b93fe 0x1882106c06912ca) (w 0x2a5454484f90b6a 0x23c4c485f30be2 0x28ac01d42898076 0x60c1da42d58b6a)))) (q (q (q (w 0x20bc3a581839582 0x8243c581dd1b86 0xb763ce8bd883bb 0x48409583018816) (w 0x3a408989ab03ba 0x26242e38a9511e2 0x23c46e281dd811e 0x27fc2e382d5152a)) (q (w 0x30c070808f1312 0x27216ac2890076 0xc9449c892d01d6 0x3dc3d580fb1b86) (w 0x9e41408585080a 0x824099878b14d2 0xa8c066409d952a 0xdac066c75b076a))) (q (q (w 0x23ec4668cdb0082 0x3a4075888b106e 0x24e4497892d00ce 0x331c13080fb1b86) (w 0x27455380e3153e 0x27fc5348a950412 0x2624099878b01c2 0x8344c44329811e)) (q (w 0xdec1a8420d811e 0x336c05585a700de 0x81407489c912ca 0x8340bc89570c6a) (w 0x2a7c1308939106e 0x27fc0688aa701c6 0x23c4c481330066 0xa2416a8a890652))))) (q (q (q (q (w 0x30c01d8009007a 0x2094257403b891e 0x8360718aa68157 0x63407d8279198e) (w 0x7c4113896500d2 0xe9c1bd82410156 0x35644d581130742 0xb5454481330076)) (q (w 0x26244ff80330512 0x30c3c580e1011e 0x1d2c0c18cc68067 0x1a41ef80fb105e) (w 0x89c4e489650256 0x17cc3c581f1042e 0x2eac0c1882e8077 0x2a22055c5f30f16))) (q (q (w 0x26ac08981331b8a 0x2aa0c1c08f1312 0x1e2c0c180fb0e96 0x262410980690be6) (w 0x3ea055ca95011e 0x1e2c66388f10266 0x2ac10980690be6 0x23c4c48a9512ca)) (q (w 0x22cc29084d08157 0x1d6c22b84ef0d0e 0x17541ec85d30546 0x4cc3c589cd0a26) (w 0x12d20c1c06700ca 0xec6ac80ab06ce 0x30c07089ab152a 0x2ae4ff808f1312)))) (q (q (q (w 0x1fd403084eb12c9 0x4ac0ff81d102f2 0x17cc55a847f1392 0x23c4c489ab0076) (w 0x30c54a80ab08be 0x26ac30d80e113fe 0x9e42f880f68077 0x1e6c3ce8aa71512)) (q (w 0x1c5c1978ba30fc6 0x225441740ab8fca 0x6362f8817901f6 0x4ac525835d0155) (w 0x185c61589d88157 0x171c0a442898c16 0x185c43589d88293 0x23c2151c5b50c16))) (q (q (w 0x171c1518a9501c6 0xa8e4ff808f1312 0x24b447d88cd0305 0x2a7c6638261125e) (w 0x29a431c818d01c6 0x4ac3c580e113fe 0x32443f242d58be2 0x2a540558a4b096a)) (q (w 0x7cc1518a8905aa 0xec04789891392 0x2ae4ff80c301c2 0x17c410580d10139) (w 0x7740bd409d9512 0x34654a85f30292 0x2ac553809d0512 0xec0478989091e)))))) (q (q (q (w 0x2ae4ff80c301c2 0x7440ba80e90291 0x52604789890be6 0x4ac0a482891529) (w 0x52604789891392 0x2a544b28a4b0985 0x2a9c0e882d507be 0x524544809d0be2)) (q (w 0x4ac0f980ab08be 0x26244ff848f1392 0xec06180e1011e 0x2c243058a488157) (w 0x1d7c06641498156 0x20dc47d88cd0082 0x24b403380eb1116 0x3ec6e18939125e))) (q (q (w 0x38c54f8cc704c2 0x2a9c0a48a950412 0x2a2404e81330be2 0x26244ff8a69091e) (w 0x30c3c580e1011e 0x3444c440418076 0x192468b40cd811e 0x27fc0558041019a)) (w 0x20c0c301c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,11400619292548458135574),(2,15570952368),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,139103321989303),(16,106115221594272),(17,106114214838425),(19,869299194304995481),(21,139104731275453),(24,7449862207),(25,623986162220998111853112426617),(26,14362288214),(28,15302434965),(29,623986162220984593904451919900),(31,107603142224867123278454820),(32,623986162220984593906867863673),(33,1139534964633067703),(35,119861197504711),(36,64382421152935905049124951),(37,1139528366421909590),(43,40877939517238254298639882952757133456),(53,2040037),(54,19948751844240868136501252),(71,138550613057660),(72,626473221542612510257459929129),(73,1207024624592855044),(74,3088743),(76,1491011),(78,343040185220511621448867603246227787063321),(82,127008023117960),(83,711652309847171095),(84,136354073288824),(86,981897982156210240),(87,15503843504),(92,8265123246852460290144),(93,4575283464424686755886),(94,20106967047813607907109932199730905105),(97,76170185817991283435601974),(98,515045321926098099812703469702),(102,41875225659354666841532751357380321321),(103,139102650802335),(107,14027448510),(110,864796144030818462),(112,1134999473396588649),(114,9335160511064878801074),(120,84628386433217747979804692),(123,299614738804488115303301300246),(124,8560118009301302583429),(125,2454463750953809558968432324689928),(127,9076640358562769764518),(129,138551350992993),(132,76170628629930392740233340),(140,1062963875161890992),(141,954862087519273109),(142,954862087519248519),(143,13208364209366676987945),(145,14647012049144898576388),(147,287228688692211925017509961747),(152,103366958029716727928135687),(155,14647106643980540108804),(158,84628386433217748785111057),(160,139102650892352),(161,9150301217023463555192),(171,9298203975272059240620),(179,93091900341310668878880793),(180,8301904129064598503583),(181,828762948294221974),(183,16980025517),(189,9298118379386046562428),(193,266422067386429277568065362435321740597406112686481417),(198,2454463747326663160739470982168584),(204,869298093987979417),(205,117112082899092),(206,15503966398),(207,16980222140),(208,1906764406486521671394827677384724),(209,2039991),(210,8486515701483451195561),(211,9334921798841399500947),(215,102265185853586),(216,574474002033395896488501248134),(217,1474612),(218,9335061427474627412064),(219,3984960646211910934569),(220,76170591758968490734878868),(222,959367887847751827),(224,127008023134358),(226,548888),(231,1108007567077138589),(233,1139516820946329777),(234,118211594346631),(236,139102516789344),(243,287234733911821991750637297705),(244,178125984538633),(246,950363987329343654),(251,869295345141801113),(254,84628054391829918900232212),(256,711654512695975969),(257,36573806468968724037967894),(262,9298190429831581081702),(263,107603142589665840122880101),(264,257518126937652015980712460305),(266,10367493556174091345942),(269,70126220802706441380372616),(271,15100797073),(284,15503990977),(285,13208413748962578186278),(286,13208413752811003355174),(287,106115489849489),(289,819741999438700567),(293,936857587298803857),(295,126034501659974902866935813),(296,7859195787042723635353),(297,2454389457624683023001919437324308),(303,8560320675682782093445),(304,13872496534515737878569),(306,8707908163811694452869),(313,1072091741169988442425332670500),(314,2150190453584585897409895756611588),(317,108203325431501441642864647),(320,257522661258232982507327135769),(321,15503966423),(329,124824837894019089818902550),(330,138554371768461),(336,1044943978355630216),(338,2150098843603716459575852614696964),(339,139101174472756),(340,116556353511511),(342,11363649242107862032389),(344,1032473428561901739074327486470),(346,13540410107939457957927),(347,36573806464465124410597401),(348,933438225492912351417312141337),(350,38552277361872608387087029389998825608),(352,6641530511650326749316),(353,76169447804093352815353943),(354,869299194305093801),(361,1134981881210372192),(363,299612924825390811113144623135),(364,886396201694690895436865437737),(365,13909367482122682908708),(366,122060220833942),(367,299616552193145448315199102996),(368,7268863942938726662278),(371,14462535618802949144606),(373,8783169758512061568340150718996521),(374,869283249305419806),(375,12483674284),(377,881448370804924729788666880045),(378,7859182271293958594710),(379,65968618583419216146528560072083316754),(381,107598678058756990325727277),(382,3456759802610970293228846808983953707041439748),(383,93091014645392451370721300),(384,9298127404177554374686),(385,84628054238694337497210885),(387,12819341489),(390,76171551115762211568451614),(396,84628054247701536751951879),(398,10920940888539839766533),(399,2048763556934763688188181169250326),(403,36573806527533662746484772),(405,1044962121102794887),(411,106113610752052),(412,71335183677961896652873934),(417,14610298719827592028177),(419,569517103277352655419736326297),(421,15100797081),(423,2039977),(426,8377249254085287559378848803184665),(427,9113547359708362563741),(443,262466260464953687277568049156),(450,9298127371192272715900),(453,1387141674136010772),(457,117112081784853),(458,1116976830227611700),(461,8080633278769633886343),(470,7674638256168789745806),(471,1396149973036613654),(475,1008928926440464542),(477,1108007568553976006),(478,1013427027972522024),(479,20106967047813607907172984244184227860),(480,860288146155643045),(483,855785096552431766),(487,106115154485398),(490,609138741132487128346504085672),(495,84628054184645643940839441),(497,123709756547255),(501,16711688373),(503,123709957873817),(507,11437373174605322534943),(508,16711491737),(512,36573843357952170841579545),(515,15503991003),(516,2454463747326773845719058007400470),(517,1135029716073283614),(518,1044949476517945477),(521,127557644689544),(522,6247232244784786599469680049668102),(523,84628054238687739957616648),(525,178126320082948),(531,15089733919008555704326),(541,106115557081245),(542,15504023687),(543,26296534901074886576562205),(544,1022569605757963434224976732191),(545,139100905914525),(550,8449568166842706763911),(552,1135034664748712143),(553,959381083598143624),(554,1736824),(555,1842008532686258180),(561,1022570210552941657016003649558),(565,122058744193205),(567,106115691372716),(568,1108009218089869447),(569,127558450012353),(577,12819292332),(578,8486529200182671515712),(581,217895582757038166813528195080),(582,8043730788922128744582),(584,8301791526421677801502),(585,2454421654342791547861161648398367),(586,419247152002633912475140212972383449063430),(587,127557309071495),(589,1607818055877165076),(590,124825059259460919339827225),(592,127558449938628),(598,574473397090852727759310225545),(601,8301904131263621701780),(605,1108007568822427798),(606,9298194966416557285481),(607,3813808564807951136572150871303575201181327385),(608,139103590588564),(610,108311694327940),(611,109411205955716),(612,116008275722372),(613,124804368744580),(615,869298094525046960),(622,1044961022799421573),(624,1031444175731146949),(625,574473094822490829554969542788),(628,84629271876933286239608852),(630,1468220762757849094),(639,118211795673247),(640,1040449725516660871),(641,1035945575865442438),(648,7932789082711437377590),(649,299612623073582792313586130969),(657,89464348029139843910148101),(659,1116998269093740641),(660,15503827137),(661,224305472905220),(662,299617156656059776273589116966),(663,9076798001594171441302),(664,15053020595190753755202),(666,112709740839044),(668,8191250673024489439367),(669,113809252466820),(671,103366625961301252495368217),(672,120406322233476),(673,2454463747326441646688199405412374),(674,8523265057398753271955),(676,71633319388158909175210025),(677,130857723076784),(678,129660762420795607546511374),(680,16980304079),(681,127557107761288),(684,10921503928657643905062),(686,906280312082334367367880622150),(687,120410953269398),(693,135254829965484),(694,53498768002128574111096840),(695,139104060186805),(697,39549238965584192134316546891953938440),(698,135255903707313),(702,2454421654342791547861161648398358),(703,14631444613),(705,869295344537772182),(710,9261130317297867784340),(713,609136019684333933425591582873),(715,7637744768020833730696),(718,1013422629388877957),(720,1117016416941883512),(721,4464598511229095051300),(727,33249260523575288963399721),(729,886454532439467932373360123908),(735,122609238007904),(744,125908511531215),(747,127007553233065),(748,106115557081140),(749,1108007568822427783),(753,122060220711062),(754,5679698654328172285917706078986265),(756,1035953266741813289),(763,103367511432038939214684179),(765,7932969250889076744342),(771,123709488111769),(772,15369609380),(784,123709488251078),(789,1062972121566273712),(793,106389051217824415679250449),(797,13208332683068297371689),(798,103367511418528140332621849),(799,287233222680611878381157646344),(800,1108009218089869462),(806,1071986467646464175),(814,13893116063),(815,9335115465172194959549),(817,1062975420436390052),(819,127558852550839),(821,1044962122311327951),(823,84628386437713650757304337),(830,15436906723),(833,10330573015638421454853),(837,2941239),(840,1117009262330716185),(848,8043708269824144621700),(850,68009752068149049088393352),(856,1076477972511776935),(858,9261337509272361509036),(860,1071984270166769830),(870,127008022667411),(873,2040039),(883,11363757328498919055401),(884,2804215876716876439558),(885,117111747141780),(886,15369609392),(887,9076798001589674623108),(888,135254628614303),(889,886468435123296014099766763527),(890,869278299288141848),(891,869295345343078550),(904,626467786025566774630070681732),(906,1135037413527748780),(908,201218077605934),(914,959367885968556165),(920,123709957546129),(922,13872496542763081990185),(924,75264081897717705106325636),(926,1071984268623061157),(936,93696104699460626340372505),(937,7084207323526202368121),(938,13245293703768039637030),(940,114361021358189),(944,135254829793439),(945,127557309030589),(969,9076847541189870796937),(970,93393320049403090404974596),(983,1013428127618572447),(984,136905708314808),(987,626464763194360261014361096326),(988,1126024165750923445),(989,1008923978503233625),(992,7932969247039242313863),(998,1135034664748851407),(1005,74356059178275094559817878),(1010,15973728446),(1011,1135012122142826652),(1019,1751936540138848260),(1020,3481897),(1021,1769950938648330244),(1022,31133566403653505653219348),(1023,117112082473093),(1024,292184982837694851586086641686),(1025,959372835650085017),(1026,1823994134176776196),(1027,127558852812976),(1028,13134545706772720951337),(1029,3514653),(1030,3547445),(1031,15237542059880044871702),(1032,1769972931565568044),(1033,108203214755541699262930991),(1036,11400231966485950660616),(1038,123709487759495),(1039,106115154485383),(1040,127558852673712),(1041,3481873),(1042,12953534641),(1043,106115154485408),(1044,7859159753297432559769),(1049,139101174489269),(1050,3514649),(1051,3547417),(1052,1130504673687797908),(1053,93696104915636158239940630),(1054,262470492037476332793191841836),(1055,3547421),(1056,70126147105799939059515524),(1058,3514655),(1060,19275591006346104256433455683904675848),(1061,136903493451924),(1062,1008928926440472734),(1063,299608087904474107049022824473),(1064,15503769766),(1067,178128199131145),(1068,9076798001593969721415),(1070,3547433),(1071,124826092160020613624643610),(1072,15348127970173154623520),(1073,1783483730447679532),(1075,1819512527466643500),(1076,117111814070405),(1078,869298094524833937),(1079,108202698242201285109932073),(1080,959376134184804486),(1081,118211795656837),(1084,2531609),(1085,160950945671151468505186172948),(1088,89464348038143194538647559),(1089,10367592619970448998420),(1093,3547447),(1094,1044949476517675141),(1096,51177732271744540592822693277680771078),(1100,127557309087877),(1105,117111143178387),(1106,869295344739205256),(1107,3187015),(1108,15504023757),(1110,1139538263033618577),(1112,124825059259460919339827222),(1114,11363757328497979400217),(1115,9150242661430939549736),(1116,490930293943975942),(1118,1126026915805282482),(1119,84628054391816724827807751),(1120,136354877857879),(1121,139103590662340),(1122,123709756547225),(1124,2040023),(1126,3383639),(1127,720660063086346375),(1129,3514711),(1132,93997782959210404992327709),(1134,9297807599672186118169),(1136,981897982156013608),(1137,1049456374747553926),(1138,14942159953224739758086),(1139,137455463809199),(1140,1026900988382969956),(1141,896314743211597958),(1143,11437373174605322559519),(1144,8412530502476195242009),(1145,3514721),(1146,116558031536260),(1149,3416421),(1150,3481957),(1151,127557107581101),(1152,292187098531873319065309487142),(1154,3481959),(1155,136904768495797),(1158,864771401797632064),(1159,7895918079571503816727),(1160,881451091183166767883663024196),(1162,1134987379439861884),(1165,963850593599782998),(1166,819735405523927094),(1168,1035908187637710950),(1169,124826092412252981700476978),(1170,684627416702812184),(1171,1008886589873487968),(1172,810733705035423879),(1173,657604719426961424),(1176,1031438677635891369),(1177,3383655),(1181,1139516820946346144),(1182,138553499181212),(1183,36573806527533662142373929),(1184,3416445),(1187,14899667116),(1191,2150098842696874520912291057254404),(1193,299617156656059775173943246868),(1200,11363757363134139375652),(1205,1108003718786441373),(1210,7121298999747529859251),(1211,126034354072493372836585513),(1217,869295894964707481),(1221,623991906020791995925701984413),(1222,106115221414045),(1223,8560271147081997156376),(1227,20106967047813608239245915414006587417),(1228,13872496536165005320245),(1234,122058744193196),(1239,9298230997419579539653),(1243,116008745582729),(1244,711649014467035166),(1248,869299194304897169),(1250,855784546461073558),(1255,74659582035868850941395097),(1257,1134992872366907445),(1258,122060220670124),(1260,1135026966690889852),(1262,136353804632183),(1263,122060220211335),(1264,11437373172956054994975),(1265,14228070465),(1269,15503966419),(1270,9076870068534662267049),(1274,68010010345087378566348934),(1275,1108009767845380243),(1277,7121267459154894831764),(1282,14430150863),(1283,125909182619784),(1287,8781663611061588770958),(1289,1035944473803038825),(1290,1135012671898640540),(1294,74356059173770395689255078),(1299,11363757328498918924313),(1300,8265109703064537825376),(1301,123709488251015),(1302,139103590449316),(1306,1117012568181407864),(1317,1135030816122511484),(1318,70126147096801536703266948),(1319,887309742174822532),(1321,9150409303414520447096),(1322,127558449922184),(1323,16980435137),(1326,1135030815786909820),(1327,68009936535594184767242373),(1329,1071984270032773325),(1331,1116972980930379896),(1333,123710025072775),(1339,19608202276097197868631411723912552470),(1345,299616552156256485209629073430),(1346,7121289988698641997972),(1365,1950091627557322772),(1367,16779108542),(1370,12953575596),(1371,12618009843414641926169),(1373,11363739315200122454036),(1374,118211594543302),(1376,3383607),(1378,2393542229418190921537392270819348),(1379,15973728467),(1380,12617996333166656643094),(1381,11437512784544503603222),(1382,11437373172956055117855),(1383,122060220809366),(1384,118211795476633),(1385,32038895664264827462058000),(1386,123709488226454),(1387,342311506240749574),(1388,117112082702469),(1391,833250051756654632),(1396,7121271962204766388360),(1397,108203214782563847118823494),(1398,9150310206077084893214),(1399,1112492474403037332),(1400,7121159369465303056526),(1401,2039992),(1405,1135030266366623900),(1406,9076667382909313130665),(1408,2548021),(1409,36572293687334791633207316),(1410,14698602694),(1412,123708950970527),(1413,16711614633),(1414,999900284628230297),(1415,127555160875089),(1416,139103590695108),(1417,1062975421309026473),(1419,125908376821907),(1420,833231906056503320),(1421,16980476092),(1423,8486529217774857560160),(1426,1008926177124515936),(1427,116561186119852),(1429,4990042273254063605149242020479144),(1431,139104060145843),(1434,16711868600),(1435,139104194724045),(1437,959370087072440467),(1438,11363739317949035880468),(1439,118210855846020),(1442,869295894964723865),(1443,3088693),(1444,855785096552530070),(1447,1035950524204638342),(1449,3416373),(1453,2040040),(1457,725165861937872960),(1459,8301904129064263073949),(1461,123709018071193),(1464,1013424278723928224),(1471,1121512867863363608),(1472,8377402724799867251619418779992086),(1473,1044961022799683748),(1474,139104731644126),(1477,139100905971886),(1478,11363716799950899028004),(1480,11437512784544503603238),(1482,89464348029142593159110694),(1485,869295895434494109),(1487,130857454665901),(1488,9298230997419579539660),(1489,16845750444),(1491,869298093920936096),(1492,9298230997419579277484),(1495,828762948696899734),(1498,828761849185280148),(1499,15504023718),(1501,7932969247039242313876),(1503,137453853221047),(1504,15503728817),(1507,139104731644094),(1508,11437512780696078565398),(1513,9076653869361651695667),(1514,16712007895),(1516,1108007568553975958),(1518,106115557138606),(1519,623979815286658158755778363540),(1520,828762947488784519),(1521,108202919607636518030991401),(1522,118211795779732),(1524,117112082432069),(1526,130857454641328),(1527,113260906135695),(1529,11363649242107862130708),(1531,7674633752569565028488),(1533,72241914774010535626440844),(1534,963857191877664901),(1535,711654505246302225),(1537,118210789040275),(1538,9150553435095270719608),(1539,954848886466486293),(1541,1126023616330735799),(1543,954849988259815447),(1544,137454927274174),(1546,7933050317332106633369),(1547,74356280539203979342659716),(1548,76167972019532010070442038),(1554,869298094524858527),(1557,123709488226464),(1558,135255434215631),(1559,828750302635278469),(1560,139101174472878),(1562,11437373172956055117849),(1566,75564874335441879278280861),(1567,869295895434641574),(1569,1062975419496824969),(1570,74355727132375417971966087),(1571,138552693170293),(1572,819750800968704151),(1573,9335052405979573805214),(1574,139105000005820),(1575,1139545958608470197),(1576,846777897163456533),(1579,959382182505652377),(1581,9076870068535266099366),(1584,968391031027835033),(1585,1126035159524974767),(1586,130857253478576),(1590,123709689569415),(1591,8486371569251938271392),(1595,75564874317425281745617030),(1598,137455463809135),(1603,108203214782563847118823462),(1605,123709488251030),(1606,11437445230550093045801),(1609,6789122482486937452679),(1610,8560325195776425787526),(1611,7859141725702904266899),(1613,828750302635262087),(1614,9076870068535266394247),(1615,1013416031379972253),(1616,954848893111279751),(1619,1135011022027219100),(1621,135255903682739),(1623,9113650940298956841093),(1624,127008693616775),(1625,135254829940908),(1626,9297978755151536250903),(1628,7933059319581075726472),(1629,828750302635253896),(1630,129757943226544),(1631,129757875667113),(1633,8560113493055814828164),(1635,138553766912117),(1637,7932955736791659626649),(1643,93695551328666361425813529),(1644,1112492474403037348),(1646,1044961022799421613),(1648,139103120842942),(1649,1108003720128938134),(1653,1116998823278739486),(1654,9150589481488167305336),(1655,37222603058978762911321896711393214600),(1658,139102650900639),(1661,855785096552300583),(1663,886400735277397602011667947561),(1664,15972687935),(1665,936862535100989575),(1667,14430126287),(1668,9335169511116435325048),(1672,869298093987987615),(1673,1035925232349929606),(1674,129757943177392),(1675,15101313184),(1676,107598678058758090038738980),(1680,1035947774888738918),(1683,16980418748),(1686,84628054238688839737745430),(1687,14899724463),(1689,869298093987979421),(1690,1139548160517480621),(1692,15101255840),(1694,8560316177031829520541),(1695,11363649245956354228265),(1698,16779108574),(1699,1639378441399271473),(1703,1044962120297414791),(1704,1108003719927685270),(1705,869283245211238428),(1709,15101190334),(1710,125907236135081),(1711,9187325324955051303060),(1712,8744801651410431770822),(1714,1117016417612570744),(1716,119860996194508),(1717,249),(1721,107598678076772488547999780),(1723,14899724399),(1724,129757473013929),(1725,7121271962204766388372),(1726,108203214755541699464142895),(1727,93696104730988573517668377),(1729,84628054391823321830498329),(1730,15975272215088604815391),(1732,125908377288852),(1735,16711688345),(1736,58337386136381010359820311),(1737,1108007568553951367),(1739,11363757332347545362452),(1743,138003609215111),(1745,968373436022988947),(1746,8818588628804915822788),(1748,127008023158934),(1752,1013416031648350367),(1753,981897982155882520),(1754,959366236768223379),(1756,13872496543862660726837),(1760,1468229559052197894),(1761,2454463750953809558968432324689940),(1762,125908511531156),(1764,108864805871752),(1765,16980435134),(1768,981897982155915292),(1772,130856984641705),(1773,9334921800491069735086),(1775,136903627546777),(1779,574473699359187614263772512390),(1781,1062963875161702575),(1783,1117015316825890936),(1785,1035937327917416615),(1787,8301904129064263000223),(1789,1117016417612955768),(1791,1008928926306238620),(1792,9298203973619302129836),(1794,1112516666678870180),(1796,1035927981732978822),(1798,8560325195776627441798),(1799,124809201172684),(1800,9150598490336890814584),(1801,129757943013552),(1803,1139547055904981088),(1804,9150404802561591402519),(1808,2231322579062277784231813463719958),(1810,135255568162993),(1812,11400484168065083408392),(1817,1116976830026424440),(1824,15237402452140222750751),(1827,1130507972356915350),(1831,93091567993669817861308421),(1833,1026935077538537608),(1834,13208945173718607781929),(1838,1035953269896061033),(1839,8486511172590022500448),(1841,1022421581367271574),(1842,1139527817538895912),(1844,9076653868810755031091),(1846,127008962683044),(1847,1139547059462455416),(1851,11363649245956488470569),(1854,126037785180420023637155881),(1855,8265100695865148883040),(1856,337597993417555398603645537157751930953759),(1861,1139547059462267000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728368 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23344b282c30305 0x24bc496806911f6 0x4cc2f8826101f6 0x2a7c0f8878b14d2) (w 0x11c31040ab998e 0x3462da86170c16 0x2ac54488f1152a 0x422055c08f1312)) (q (w 0x5ec023867113be 0x371430584d90c2e 0x38402080ab019a 0x832066c9ff0186) (w 0x10405580cd013a 0x30c24780e10076 0xee047898913fe 0xee01d83eb1561))) (q (q (w 0x6ca020c65719d9 0xdd44a7409d8b1a 0x30e0398c928157 0x29da066c27914e5) (w 0x129c4c540e384f2 0x289c43c84168213 0x2d3c0298a548293 0x5c20c1c5a516e2)) (q (w 0xcc414e41d183f6 0x82e000898883bb 0x38e1b6878f01c5 0x8363ce86510975) (w 0x1452144c06901f5 0xb845f242a389ea 0x2ad45d1841c8587 0xf4c0d942d585de)))) (q (q (q (w 0xf6c36a821a8653 0x103407c87148437 0xd8c3728d1504be 0x3e62d2801707b6) (w 0x2caa12fc647128d 0x158438a432f92ea 0x1b3c27b8898869b 0x19141dd862e86a3)) (q (w 0x1f943b783d486b7 0x1e9423c86471816 0xd462d2835101f2 0x183c615861f0019) (w 0x13c41ad43618452 0x266a1adc5330a7a 0x301c0b84365916a 0x20c45a983648757))) (q (q (w 0x301c0d943658756 0x27bc03489588757 0x29ec4bc81b306ca 0x322c5fd81210482) (w 0x12a447f86170ac6 0x1db41ae81f10462 0x1f9412f8d17001a 0x11e432383e31816)) (q (w 0xf4c1ee836106b6 0x5c3d280f906a2 0x1e243c38a8081f3 0xd461ae88fe84bf) (w 0x169428c82390a05 0x135c004802f0a66 0x27bc3628a7086c3 0xd9635e83610c12))))) (q (q (q (q (w 0x24e421a82491555 0x1eac4cd89ef14e2 0xeac3bc87890be2 0xd8430443bb870e) (w 0xd9453683bb0db2 0x29ec1ed861f06c3 0x379a1b2c01701f2 0x24372807f0436)) (q (w 0xd8210dc4d70a66 0x169410d8365193e 0x86e00b80f914f6 0x1f452a88e30b39) (w 0xd8626b85330012 0x27bc4dd83df12b1 0x17c45364365981e 0x8845fe83ce8787))) (q (q (w 0x25e410d81b3104e 0x3e630b80f906c2 0x11e41f18d5b0019 0x356c6b440f981f2) (w 0x6ca10dc47907c6 0x31bc4dc88371b06 0x1cd4118821f1272 0x24840b685f1010e)) (q (w 0x36cc1178592843f 0x69428b88e1043e 0x8e43bc84c5098e 0x444ec80131ba2) (w 0x1e7c23c83e31ab6 0xf1a0d2c5a5002e 0x69210fc051009e 0x3e401a821b0c36)))) (q (q (q (w 0x300c3208046834b 0x4210dc7a502b2 0x1e940b0847115aa 0x86c32386ee86c3) (w 0x3e40d283610f4a 0x86e0b0881c834b 0x14d40ac85bd1915 0x56429a421b8436)) (q (w 0x185c11c8a7286c3 0xf6623581b287ab 0x26f44f883df12b5 0x1a921b2c3c306ca) (w 0x284c3d543e386ce 0x1a7c1b28835126e 0x22941b2c3c30f0e 0x154027897907c6))) (q (q (w 0x16940a7815b00b6 0x5c53d87790242 0xeee1dd8a6c80ab 0x209c37681b31cba) (w 0xd9411883670c3e 0x1a7c00b8a7b0ef2 0x24c46b08d7887d7 0x25e41f583630dca)) (q (w 0x14d4281814502aa 0x16941ea869f00aa 0x15630b81210a66 0xf6c372835102d5) (w 0x6cc30f83ba82ab 0x1bb400b8a7b079e 0x24020b5c6ed1cba 0x27144f88a7f04e2)))))) (q (q (q (q (q (w 0x1c5c1bf8c0f0c12 0x15d4412836504d2 0x5ac19f836706ba 0x29ec3bc825f14e6) (w 0x6cc23c879f002e 0x14a402a8155079e 0x156c294834686cb 0x16941b28979045e)) (q (w 0xd742a28298868f 0x7dc25b83c70a6a 0x11dc0aa83dd17c2 0xd5c02b43658442) (w 0x182472e83bb0876 0xd9c1ae882504d2 0x25e411c816b06a6 0x88441381b306ca))) (q (q (w 0x29ec0aa834708ee 0x185c02a8533002e 0x5e07c81a50436 0x2a2453d80490065) (w 0x12604789888067 0x12c41628bc11a25 0x1e40ac892680ab 0xa5438a80c7076e)) (q (w 0x16a43a0873f0db2 0x5560dc8a6e81f3 0x181407c823502fa 0x1c8c1998c770eda) (w 0x11145ee8afd0956 0x30fc0f18055088e 0x8423583cf103e 0xde41e9879f08f2)))) (q (q (q (w 0x5ae3f5808e81f3 0x31c1db807906c1 0x1cfc36c82950e2a 0x5ac11a85a90e82) (w 0x8423583cf03c6 0x2094222844707a6 0xcd419982910872 0xf4c61f80f917ba)) (q (w 0x15461f407986f2 0x5c03c8479103e 0x1e60d9837907a6 0x1e422481d3099d) (w 0x12a03cc1b307a6 0x17cc4bc404b8002 0x5ae0008a7c81f3 0x34620d2c54f0dd1))) (q (q (w 0x6ca0e9c5a310ae 0x6bc0e4421b91e2 0x7261888714835f 0x2641d980ab075d) (w 0xb0c0d940ab8752 0xb0e6af81b28523 0x1ae2162c2411719 0x4cc487433380a2)) (q (w 0x1c9c32b8b84866b 0xd86008848c868f 0xd960ba88791b2d 0xeee0798e29144d) (w 0x26ec21a81f306c9 0xeae1c383ab1336 0x14cc33a82250c5d 0x136c64a43d38a7a))))) (q (q (q (q (w 0xfae22381b287ab 0x140a1f6c59b0cbd 0x16045c244058a72 0x10363ce8657157a) (w 0x44f885b51cca 0x1db43e181b88833 0x10643f589fe883b 0x35ea210cd6b13fa)) (q (w 0x10844f7414d829a 0x16d468388688843 0x10de4128d32885b 0xef2223c76d0b89) (w 0xefa224c6750c96 0x16641de43bf8f16 0x8bc224c9ef0892 0xef2227c42113e6))) (q (q (w 0x6ca22cc79d06b6 0xefc187846b98a2 0x127c251873f05ae 0x1af422f8ab5094a) (w 0x16942398d5b0e42 0x27c41de85f103e2 0x10644ff877908b2 0x1124248822913de)) (q (w 0x5c4f3844f12da 0x27f4247842113e6 0x2c040b342d79ad6 0x1b3c40343bd9afe) (w 0x277c6368e528833 0x6ca210c47109f2 0x187447041138226 0x1fb44ff860d0aa2)))) (q (q (q (w 0x27a2224cd6b13fa 0x112622482d785ae 0x27c2227c7ed05ad 0x113c4ff80010892) (w 0xb5a224cd6b13fa 0xb5e22489f30fe2 0x1126391864d0fc1 0xb5e16b8d6b13f9)) (q (w 0x6ca227c65b0ec1 0x1224378437d86fa 0xfa61f481b288b3 0x36a2236c1211591) (w 0xe74167447182a2 0x35464544738596 0x9540d940db81b6 0xfc61f881b284ab))) (q (q (w 0x6ca1cfc39f0365 0xe840d943a38746 0x10e621c81b28743 0x6ca222c4450365) (w 0xe940d941118222 0xe9e1d381b2874b 0x6ca08bc387022d 0x4340d94107820e)) (q (w 0x45608a81b2821b 0x6ca1cec39d0365 0x96c0d943e787ce 0xf5e1eb81b284b7) (w 0x11721bcc3790365 0xe5c0d9445d870e 0xe661cc81b2872f 0x6ca1bdc37b0365))))))) (q (q (q (q (q (q (w 0x98c0d9425d84ba 0x99e13381b284c7 0xfea1fec38707f9 0xe1c13443fb870e) (w 0x9b61c3826c84d3 0x6ca137c38704dd 0x315c0d943cf879e 0x11ee63081b288eb)) (q (w 0x6ca246cbb50365 0x2e2c0d9449197be 0x129e1c38ca6893f 0x6ca254c5fb0365) (w 0x33c0d9416f82de 0x6f60de81b2819f 0x6ca257cad90365 0x840d944c3989e))) (q (q (w 0x134641981b28043 0x6ca170c2e10365 0x377c0d944df9b46 0x13be6da81b289d7) (w 0x6ca278c3871499 0x21c40d9450d90e6 0x148648381b28a33 0x46a08ec3870239)) (q (w 0x200c0d9411b870e 0x14e666c81b28a4b 0x6ca259c4b30365 0x2bbc0d945459896) (w 0x15de1c387108acb 0x6ca26ec4dd0365 0x9440d94585939e 0x5a60b481b284a3)))) (q (q (q (w 0xb022c6c3870e71 0x2a140d942c1870e 0x167641481b28b27 0x6ca2d6c7b90365) (w 0x2cec0d945b19146 0x173640f81b28b83 0xe6a2e9ccdd0365 0xe1c494439b870e)) (q (w 0x17ee50e81b28bf3 0x6ca047c08f0365 0xe1c25645ff9072 0x12602481b2895b) (w 0x6ca019c0330365 0x1540d9417b82f6 0x15be2b781b280ab 0x6ca1c3c3871081))) (q (q (w 0x11cc0d9403b8076 0x11ce01a8a868367 0xa7c303801707f9 0x9041d2460594f2) (w 0x1ab4484885d0556 0x17840b184e501b6 0x1db43b78d9f0e2e 0x25643f187e500d2)) (q (w 0x9e468b82310946 0xca42ec8a211b62 0xd74171816d0c0a 0x1e1c323879d0ad6) (w 0x36e53c8a730d86 0x128c302c7ed146d 0x345c645876d0fc6 0x181e53c86470f3a))))) (q (q (q (q (w 0x29e430380db0c09 0x119c234886681b7 0x1c402882d027e 0x4fe07a8e4e800f) (w 0x1e3c13c8755023d 0x188630c8a788c0f 0x18d63e2837b0eed 0x1f44120841f0749)) (q (w 0x191630181aa8c6f 0x116c3f384ab0679 0x1e7429742e985d2 0x116e2f784be867b) (w 0x425fc7ef1561 0x19260008ab08a5f 0x21ba326c0d502c5 0x18dc34444ed89da))) (q (q (w 0x18de4a088fb0efe 0x1eba329c68b19ad 0xfc457946598b4a 0xec43ae886e8cbf) (w 0x24e4496888b1266 0xbce17c82f28763 0x6dc18d84030175 0x16bc17788d9191a)) (q (w 0x1c5c391856f14e2 0x1c2c6268a731336 0x372c0158629178e 0x1fac2a38a7b0f7a) (w 0x194432b8a6f1ad2 0x1e744ea8b270c8e 0x1f0c32887de85f3 0x310c2f0431b8f3a)))) (q (q (q (w 0x185c30580ac8807 0x19963b483a28adf 0xec613c878f0761 0x24cc22f8d7717c5) (w 0x6ba1d8c92d0762 0x5d20d7c2e50896 0x4e41da46719106 0x14f4317427784ee)) (q (w 0x1b6434a46818a66 0x9a2343c4d50e0e 0x1a542e28037061e 0x1eb43b287671c0a) (w 0x1b7c12e869c8d13 0x1a5e1a984b08d1b 0x1a8e36c857f0a3d 0x7e155801f1011))) (q (q (w 0x1cea352cd6b150d 0x16ca183cbc7060e 0xdb45f988090052 0x2e4423082d88053) (w 0x1bfc43b8ac11266 0x1e3c13c81b71cee 0xc8c192852c88c3 0x9c19743238f16)) (q (w 0x2ad43f2402787ba 0x2aec0d28d18865f 0x19e435f877b0d0a 0x17cc2d28a7c834b) (w 0xd435245b392f6 0x5a611081688d4f 0x2a52354c10b1b11 0x1aae21589d30c36)))))) (q (q (q (q (q (w 0x2c5c4db86d90a3d 0x365c51746ad89b2 0x155431646b787ba 0x15542ca83608d97) (w 0x1ab63568b170b6e 0x131a364c6c91a9d 0x1b5628f851500e6 0x132c28d80850b19)) (q (w 0x11d458b84c714ce 0x1b6435687ff09b2 0x11d41fc86888b1b 0xfe626c86d90d5a) (w 0xdb413c813b101d 0xf7435b8a2f10ee 0x10144e387ef148a 0x2a9454980e9030e))) (q (q (w 0x2ac421a86a51182 0xc6cb46b79352 0x28bc1b682790276 0x10d44e382370b06) (w 0x2ba429340039352 0x27f435b81910006 0x23045528a9301d2 0x149a001cab10d4a)) (q (w 0x2a4c55880030046 0x13e402e805f07f2 0x146c2fe86030c22 0x163403980110d92) (w 0x15546c486a908ea 0x1b542ca85a90b4a 0x2c5c35687ff0db2 0x1fb451d400389b2)))) (q (q (q (w 0x8c08182d3046f 0x4430885a50cfe 0x1ffc36a85950aaa 0x146c02f86ad162e) (w 0xc26c80730db2 0x7c420282008047 0xec42c18a3087f3 0x17b455380e10e6a)) (q (w 0xd416b87eb0206 0x2f22202c4e50efa 0x2cf409d88771582 0x2bc451289bf04f2) (w 0x10d43f68a3b0b06 0x27cc1698a8d133e 0x97c011840514fa 0x13e402e805f00b2))) (q (q (w 0x146c2fe86030c22 0x19fc03980110d92 0x15546c480e90d52 0x1b6436a85950b4a) (w 0x11d40018b170ffe 0x15da001c4d90d5a 0x132c28d862d010a 0x169400184c70a82)) (q (w 0x1ffc36c86d50aaa 0x2c5c35684750d52 0x1c1419c400389b2 0x40a011c62d1c1e) (w 0x17c424542d3865e 0x25744be8435040a 0xb4c53e8a95133e 0x1e7c51742d38482))))) (q (q (q (q (w 0x8243c084351092 0x2a4c4d48a870bde 0x2c2c16989871562 0x1ddc3968241057e) (w 0x1b640018b131706 0x35742d485a500c2 0x1cb43ef42d389b2 0x1e0421a88488673)) (q (w 0x2ac44d48a2f0412 0xacc3d883cd130e 0xce43318241057e 0x261a159c0610006) (w 0xc15985ef1ad6 0x10163d68a868567 0xacc2bbcd6b1525 0xace2d286d9080a))) (q (q (w 0x28ec2c6cbbf1449 0x17c40a487ed06da 0x2a544cf895d12fa 0x15ac081414994fa) (w 0xacc0a484d91aba 0x3642f182d30eca 0xb408b80870582 0x18443008d8901d2)) (q (w 0x165401185b70bfa 0x1842aa85a50b52 0xc26c851b0a2a 0x23ac45e40d98db2) (w 0x5262db86011b12 0x140c73688a90c5a 0x171c00082b3927a 0x8a169c66101b2)))) (q (q (q (w 0x174436c86230c22 0xdc1b182688ba3 0x1b6430486ed06a2 0xb0438482648cc7) (w 0x18b42fe820d13aa 0x37142e881030cc6 0x198436c800309b2 0x5aa132c2d3006a)) (q (w 0xacc06c42d38c32 0x1d02132c26505a6 0x9a400982bb0b02 0x3624017830f022e) (w 0x1d943b38e050d2a 0x169436c800309b2 0xace50386170c16 0x39b4616802f0d41))) (q (q (w 0x16944f6402f8cf6 0x19d4060874085a7 0xc060c2d3010e 0x1b642d28da5169e) (w 0x185c159802f09b2 0x3641328a070c16 0xb42568d88805f 0xbc159c4d900fe)) (q (w 0xbe36c8265140e 0x1bb418282bb04d1 0xb742fe862d0c12 0x371436c82b30582) (w 0xbc06880030ba2 0x371406a82dc84cb 0x1a74396831a81ab 0x3542a0803705a7)))))))) (q (q (q (q (q (q (q (w 0x99428f86cb0bfa 0xbc6e280d10ba2 0x147a017c6d909b2 0xb401b86a305a6) (w 0xb66e286d909b2 0xc01682c1159d 0x149a016c5b51b8a 0x18b46e28d6b0cc6)) (q (w 0x2a4c06885d10bfa 0x17440168d6b1562 0x140a016c02f01a2 0x376201bc5331152) (w 0x160439e82690576 0x140c28582b3127a 0x36436c84d9192a 0x52401140d5805a))) (q (q (w 0x1b6406a84f30b42 0xb401780d9006e 0xb40178a870002 0x24f42c080c0805f) (w 0x2d3c281850b0566 0x38147368a2d192a 0x1b6400184d9005e 0x1a22016c02d01b2)) (q (w 0xb436c84d9069e 0x1a1c503862c805b 0x13041c3877100ea 0x242fc839b1b12) (w 0x1b6400184d9005a 0x13242ca844c805b 0x13642dc836109e2 0x1654151402f8db2)))) (q (q (q (w 0x40c53340378022 0x21c15f8af30972 0x2e0c34a85a90e6e 0x132c493851b0a2a) (w 0x4140e381c3098e 0x186c001802f1b12 0x189430980370c4e 0xbe26c86d9005a)) (q (w 0x184c01782b30d45 0xb636c84d9005a 0xd8401b84dd0a75 0x18946c486130ee2) (w 0xb42d886d90226 0x1694011402f89b2 0x131c29a853b0a2a 0x136401685b10db2))) (q (q (w 0x167c24b4023805e 0x1dc42574037806e 0xdc011408789ba 0x1b64016808709b2) (w 0x1d9430087de8047 0x1aba060c0230bfa 0x3c413c882f1266 0x2a9454989fd145e)) (q (w 0xc20289a9130e 0x117c65940d593ba 0x4cc274882f0526 0x1fac51840d98be2) (w 0x36627283f901b2 0x27cc5128e5f0501 0x13942f880d9151a 0x25f43f5898881b3))))) (q (q (q (q (w 0x35401a80d901e3 0xe7460b80c10e2e 0xbc001869d04c6 0x3a4308860b0a7a) (w 0x125c2d486031b12 0x364c33d86770ee6 0x1b6404385410eca 0x136401685fd0b62)) (q (w 0x30627280230b6e 0x30206ac5f10b65 0x1d9424b86010672 0x16c436c80870a82) (w 0x8c26c802d0bfa 0x90c19a8a228183 0x1a3439b81b281b3 0x1eb4029805f0182))) (q (q (w 0x21c2a084970eca 0x8c2db8d890b62 0x30626c86d9005a 0x7ac5ff820112b9) (w 0x8dc54a410583e2 0x1a74131856b0206 0x2912089c7df0e5a 0x1fbc31c87e319d6)) (q (w 0x19bc41b88f70cda 0x2a4c4b185ef020a 0x101445b89871562 0x146c027804d0226) (w 0x1d946c987ad0182 0x1844305802f0006 0x180c2fe8d8901d2 0x16a42c585b70c02)))) (q (q (q (w 0x21c0118541092e 0x136436c802d0b62 0x1fbc1978a448183 0x13e44ef851a820b) (w 0x2ac40828a928227 0x38410889fe820b 0xec0248a4712ca 0xee12085ed0fd6)) (q (w 0x38627d83330d91 0x27cc72f87790179 0x2f654a899f12ba 0x35405e803b0069) (w 0x44c08280e101e2 0x1cb43bb8af30f0a 0x174c12e8399073a 0x16a40608b830d2a))) (q (q (w 0x3a42fe8601092e 0x16dc30885411b12 0xbc04380230c16 0xc26c802d0b62) (w 0x23744c440238db2 0x16e42db8360805b 0xee0fd89be805f 0x28ea043c13306c9)) (q (w 0x1c843f680050aea 0x3060008a86817b 0x82421a80f3010d 0x17bc31e845a81ab) (w 0x2e440228aca81c3 0x3c640b8092808b 0x4164cc8b471575 0x4c008800d0ddd)))))) (q (q (q (q (q (w 0x1e7432385510c3a 0x35ac31041138c1a 0xb5a089c1130096 0x115c295414987e6) (w 0x70e2338acc8367 0x29ea0e3c22b0759 0xd3c16b41eb8c0a 0x3d4033848a8423)) (q (w 0x9764268bbe8487 0x131451484f919c5 0x16140de84af01a2 0x11ec1f485250006) (w 0x137a0dec6a70b6a 0x13141f584390c8a 0xfa40a6847b05c2 0xa9c316414d8222))) (q (q (w 0x277c67185fd0aca 0x63c17a822f00a6 0x4441f481511936 0x145a029c47b0ab6) (w 0xb4416b42658afe 0xa4e11783368503 0x29ba151c2a70741 0x1f820dec1bd0526)) (q (w 0x1fac0de42b38bfe 0x54c23c84a88583 0x444029829085a3 0x1e74261429187d2) (w 0x1a9c1f482c1011e 0xb4e345886e8583 0x29e2148c29114f1 0x14c0a642dd8046)))) (q (q (q (w 0x53634583b880a7 0xb860a3815114cd 0x2752029c05314f1 0x13ac02942f5888a) (w 0x43403e818e80a7 0xcbe0c08336860b 0xba2199c5ff11cd 0xa6c33e87770fae)) (q (w 0xccc12d8267072e 0xcbc0c9822b0166 0x2408683050bba 0xbd432d865700a6) (w 0x1764168879d07d2 0x111455a83eb054e 0x304420e8a7880a7 0xfac2228ab50cc2))) (q (q (w 0x17640298729054e 0x3042059c10d09d6 0xb8429a85010eda 0x1040d584df0166) (w 0x10e41f5865b0ca2 0x14c3948445156a 0x1ca43f284eb0bb2 0x111455a85d900a6)) (q (w 0xa4416086a7037a 0x14e35382c109d6 0xcda059c8fb1a31 0x1dbc1d0410d8432) (w 0x6f63f5808e8357 0x1674259826794de 0x12c2148c3e90546 0xa6e55a82ef18c6))))) (q (q (q (q (w 0x29e2151c3e915e5 0xb061f482c30b3a 0x2a9413c814d023d 0x21320a6c7170e36) (w 0x5343ef873f0af6 0x95422f8a9d05ae 0xa6c2588263061e 0x277451788250276)) (q (w 0x14c2e3810d138e 0x12cc1f481ab0aca 0xde41bd836b0b26 0x2a32086c2a30582) (w 0x2a2a0a6ca250c0e 0x130c0de42a38fd6 0x53408683e90aca 0x117c1b587170e36))) (q (q (w 0xb5c15188250962 0xdec14d826304aa 0x1594261808f0356 0x434148837907d2) (w 0x9420a6c5930966 0x53439d873f0a1e 0x209414d830f04ce 0xfa40d585650986)) (q (w 0xa441bd85930966 0x1fac537410d821a 0x1c8c5d4802314f2 0xa9c04784450bb2) (w 0x20942908293021a 0x21320a6c10d0872 0x199415941ab81ae 0x6ac39f87150d1e)))) (q (q (q (w 0x2ad43918d2f076e 0x111402985c70bb2 0x534149810d054e 0x10e441283e9168a) (w 0x9e407b410d821a 0x6ae0118a6e829b 0x29ba0dec2190185 0x14c6c783950552)) (q (w 0x14e149810d0222 0x338a038c07105ad 0x4360a8879d167e 0xb5a128ccb90a22) (w 0x18440084263859a 0x32e408642678c46 0xa4605d8b94821b 0x21f423384690ff2))) (q (q (w 0x2fcc58187c90a9e 0x3a4085862d0ffa 0x92435f836d17ca 0x3722149c279036e) (w 0x351214dc4c5098e 0xa8e32b866b0ed6 0x175c3688557164a 0x1c6c18d8bc1197e)) (q (w 0x17ac62486ba8553 0x2b1c23e84790ed6 0x195c27e819d1a8a 0x8d2159c79b0e36) (w 0xb0625b83cb02a6 0xc6c15985291649 0x2132154c71b0552 0x1f0c6a282a908fe))))))) (q (q (q (q (q (q (w 0x14a45e080af164a 0x208406b8b248553 0x1f843e18bc117da 0xaa638d879b0552) (w 0xaa2159c13b1161 0x6ac58f42a98d9e 0xb0e1ee8cca8357 0xb3633c863b09d9)) (q (w 0x11a168c0231515 0x2222170c6230c22 0x18e4566813b0a9a 0xbd61ae831485d3) (w 0x34d2182cab50969 0x10c17743158e1a 0x1c2c391867d005e 0x1b4c540402f9b96))) (q (q (w 0x10e1d4878f13ba 0x81e4d48207130d 0x6c214dc0850535 0x33d44dc41b18d9e) (w 0x1fc4690890d0526 0x144449383a90362 0x246c26588f50c32 0x131429d84c70002)) (q (w 0xb5c47485350a82 0x92e2d4824a8363 0x414092812f1171 0x9240db8203127e) (w 0x496362821b0be6 0xefa097c0011235 0x1dec35f891d01e6 0xbbc474802f0c6a)))) (q (q (q (w 0x239c5e38d271636 0x33d43ce89b90056 0x299c00085f31236 0x5455a82091ad6) (w 0x1ef43138921062a 0x14ec26484cb14ae 0xbe48a8113124e 0x6c2149c21b05ad)) (q (w 0x363c53389150536 0xbc6d98b1100a6 0x150429d84c50996 0x179a017c9150a6a) (w 0x5fe59a879702fe 0x5fc0d8c7f114cd 0x131430c892717ca 0x243448a84c9098e))) (q (q (w 0x4be48a812f005e 0x45a0bfc0011229 0x1b8c14985c50c4e 0x24940d88bd50dae) (w 0x186449384c9025e 0x2454262802f121a 0x15046b4817f1236 0xb5a017c53b0a6a)) (q (w 0x1e44021412f8dca 0x5fe02986f48087 0x11620d3c383034d 0x1e2c56541b18f3e) (w 0xa6e2d583e28527 0xd1a18ac78112c1 0x1e2c5e4432f8f36 0xcd623e86968667))))) (q (q (q (q (w 0x17ea19bc47d11cd 0x1e74227433986f2 0x1163c58044868f 0x14b21a7c5f30811) (w 0x1e2c1de43618f16 0x15e240805686f7 0x6321c1c6bf0ab9 0x1e2c4cb418d8f12)) (q (w 0x3863c680e0870f 0xb5a003c1c5000d 0x95c16b41c586b2 0x95612a82d684af) (w 0xb5a1acc36305ad 0x1b4416b43638db6 0xe5e1fa82d6872b 0xb5a1ccc3db05ad))) (q (q (w 0xaec16b439b87ce 0x20e04182d68577 0xb5a042c08505ad 0x1dc16b407b80f6) (w 0x1d603a82d680ef 0xb5a12dc25b05ad 0xa1416b439d87c2 0xa1e14382d6850b)) (q (w 0xb5a147c28f05ad 0x96416b428d851a 0x1fe03f82d684b3 0xb5a15fc2bf05ad) (w 0xb2416b428b8516 0xb1e16382d68593 0xb5a167c2cf05ad 0xa7c14b42cb8596)))) (q (q (q (w 0xa6614f8298852f 0x9a2135c29f04d5 0xa7c1364269853e 0xb5e14f836884db) (w 0xff21b4c29f07fd 0x8c47a429f853e 0x1a6418782688743 0xd6416742698d2a)) (q (w 0x4bc04182a08753 0x214097851a8543 0xede01188e8875b 0x9a1dcc7eb005d) (w 0x32ac1e4402788f2 0x5244c143bd8f3e 0x249a1edc3590797 0x131c1d643e18772))) (q (q (w 0x1fac49343e3898a 0x246c01780d107cf 0xede36283b687d3 0xcca1f9c753005d) (w 0x26e4490813b04f2 0x169448e8b6b0472 0xf8c1f983e9002e 0xcc414b43e99582)) (q (w 0xbc1f483e6852f 0x5421a8b8c8663 0x249c00b861b123a 0x92419888770fd6) (w 0xf8c1f9802311d2 0x1672198c02f0ef2 0x17121f4c37907ae 0x131419881110992)))))) (q (q (q (q (q (w 0x1184474433191ea 0xfc448e82690856 0x132c262802f07ca 0x363c48686d31242) (w 0x1ecc1f1833114ce 0x299c370833114ce 0x131c35942698662 0xcc61ca84cb0e36)) (q (w 0xee646483b914cd 0x23d41dc80d1124d 0x4b40f981a08773 0x246c2f8864f1372) (w 0x249407986310772 0x299c017843504d2 0x68630d80151ad6 0x81433a85a71255))) (q (q (w 0x2efc48e808703e2 0x3cc21a8a670be2 0x45c00a84471ad6 0x131401781a10c36) (w 0xee448d8269124a 0x1fb44258a66802b 0x9a4262802f022e 0x5630d8015121a)) (q (w 0xf8208bc399096d 0x35ac5334015802a 0xcc21f0c0150343 0xf8447a43318f36) (w 0x1afc198892087c3 0xede47a81a1076e 0xf9a1f1c0790ea5 0x4bc26284e50942)))) (q (q (q (w 0x248415c81a1005e 0x17c41db87ab0662 0xbc3bc8269124a 0x6841dc891b0f12) (w 0xae41f1891c8573 0xae60d083e1005e 0xca41e7816902c9 0x1fb43f5890d124e)) (q (w 0xf84134802f123a 0x24aa0b2c3b90342 0x5a411889b907be 0x246c2f883e10042) (w 0x243413489250772 0xbc3f589270fda 0x1eac49c88370342 0x4cc3c487790be2))) (q (q (w 0x9a449283b91236 0x144a0b4c1a1005e 0x8e433a89210c62 0x1fac49385ab0462) (w 0xae40b287ed121a 0xbc134892511d2 0xcc60d083b91236 0x193c6d884451965)) (q (w 0x24ac1ef89b908fe 0x132431a88250662 0x24e441b83e10996 0x1de42f883b70f56) (w 0x4cc47482b90f12 0x24941dc891b02ca 0x249c3f6890d04d2 0xcc60d0802f0fd6))))) (q (q (q (q (w 0x144c018c031075d 0x24841f1c279023e 0x24e444583310f36 0xedc3d5892d1266) (w 0x1e2401787790be2 0x4cc47482b90342 0x24941dc891b02ca 0x4cc1f1402f84d2)) (q (w 0xbe1d0802e82cb 0x12e3d5804b198d 0x8f20d0c39b0065 0x331c54f87ab012a) (w 0x4bc14042698f0e 0xcc12483590573 0x90453d8023153e 0x28c413882b28067))) (q (q (w 0xd6409783990596 0x9241948a308663 0x904019833102ca 0x115c459810303a6) (w 0x18400d81310bee 0x7fc31c80fb1b86 0x222c54f812d14d2 0x233449788fb1272)) (q (w 0x17c43d5892d1266 0x8c663869f097a 0x6e3c685c714f6 0x3d40bb801d0721) (w 0x71412c82ca803b 0x5de1cc83a88067 0x12c20e9c30f1979 0x241ea43318736)))) (q (q (q (w 0x214097851c8743 0xede25382988753 0x297a1dcc10113f5 0x53c01743d580f6) (w 0xee20c8ccbb0322 0x87c01743b9828a 0x3f401741918322 0x88c5dd8c2f0f82)) (q (w 0xb1a07ec15307ba 0x185c6d9421f84ae 0x1c408643e38c16 0xa2c0b083c6821b) (w 0xf9e0018a6e87cb 0x6ce36285230365 0xdc607683710721 0x167c2ca85fd1649))) (q (q (w 0x2c1459243918a2a 0xfce09580e287e3 0xd6408bc479022d 0x249a1fac7ed1476) (w 0x29ba1fcc50d0b62 0x184c1fecb250c4a 0x29bc53e8a0507ff 0x281459244058be2)) (q (w 0xaa451d44098c26 0x64a215c7ed083b 0x1fb451d8b630292 0x5ac54a810b010a) (w 0x10e61ee8b9a8217 0x1f3c1998b011ced 0x28940db82790276 0x2a3432e89bf0872))))))))) (q (q (q (q (q (q (q (q (w 0x1fb451d8b630856 0x29f40018a8b0216 0x1894204816b152a 0x1fb454a410b87fe) (w 0x1024226c16b07ff 0x42c0298a3b0c4a 0x3882202c40512fa 0xc6c3f1871708be)) (q (w 0x2a3451286c304f2 0x139427b812102a6 0x2c1410686510f86 0x101453744098f3a) (w 0x2c9432b85e2880b 0x2cd2023c20d008e 0x10142bb4397872e 0xed42e5886e880b))) (q (q (w 0x9e43c68ac11266 0x2a5420681b4889f 0x76222cc5b50fda 0x16d421a8a95081a) (w 0xffe1ff841c881b 0x2a4c5028409036a 0x5ac1ff41b58da6 0x6d63698a93036a)) (q (w 0x167c01b85030a29 0x160a1ffcb2509a6 0xa6431f8a25149e 0x1474266872300c2) (w 0x2a2c28a89af1132 0x113c43b441d951a 0x1b0433c836d1cee 0x1f0c2fe8bbe889f)))) (q (q (q (w 0x2a543f68a3b07fe 0xffc06b845087ff 0x28ec2278a2508f2 0x29f40018a8b0fda) (w 0x2a5421a81b5151a 0x2a4c0b58405133e 0x15b43a143ff96b6 0x1bac37b8561144a)) (q (w 0x39fc27280610bbe 0xdc20e851f13aa 0x1fb451d859f06a2 0x2c9431184d3152a) (w 0x2a4c1ff8a050812 0x1e0c0da8a8d16b6 0xde0018a8b0492 0x9dc43b89330599))) (q (q (w 0x6d61b68e7711b2 0xf743c9872504a1 0x229c0da8a2502a6 0x1fb451d85f511ae) (w 0x16d42e386bd02da 0x2a2a0daca8d0f0e 0xdc0da82518006 0x10144cf840d0f3a)) (q (w 0x10ac54a8ad1137e 0x28140ec41b5952a 0x8f20dac1b5059b 0x1bdc138876f18fa) (w 0xffe23c879f0b06 0x1f0c37b817d0371 0x97220ec76d0ede 0x12dc5a2841d127a))))) (q (q (q (q (w 0x1e7c1ee84791c4a 0x28ec546844f144a 0x10d454587ed0856 0x29f40b58a950006) (w 0xdc202899f036a 0xa641e440378aee 0x31142488a15036b 0x1e7c1eb837907d2)) (q (w 0x6e212ec11100a6 0x44416685b50812 0x2a4c226865f1526 0xdc0298a3b0cbe) (w 0x1ae201bca6f080a 0x2a52088c4fb051e 0x11643f68b0505c2 0x844549428f889a))) (q (q (w 0xa3e5378037051e 0xf5e0a7828b0b05 0x2894643868b1721 0x1cec22f84790e2e) (w 0x9c4185830f0962 0xe84167828104de 0xd640978a8d163e 0xc0428a8b0552)) (q (w 0x14c53e87bb0f12 0x363c54980370292 0x11a001c28f1476 0x11f414e835102a2) (w 0xfa61548479156a 0xb042a984f90539 0x1174328840f164a 0xc2c11584a713aa)))) (q (q (q (w 0xfa425884b70056 0x4bc00282cf0502 0xaa43ce8053010a 0xb060a48359168a) (w 0xa3c51d8037080a 0x1b2c28b40038006 0x2c14592862309a6 0x19f44fb4037940a)) (q (w 0x7641be81b909ee 0x13e459f85190046 0x16d43ce84af006e 0xdec4df4037940a) (w 0x2a54512845f08fe 0x1f0c3088bbf0fc6 0x4bc2098b250ca2 0x1e744be899f006e))) (q (q (w 0x281451d83971526 0x4842b0804683b3 0x2bac484883702e2 0x142c3a187410e2e) (w 0x2574102806109ca 0x8c545812f0106 0x10144cf80f30f0e 0xe42147c00312fa)) (q (w 0x1e7458285e10172 0x2e60978a050b6a 0x2e4284828f07f1 0xd640118a8d163e) (w 0xe5c54980750552 0x134c28483f08173 0x2e40ec428f940a 0x2e651d8003080a)))))) (q (q (q (q (q (w 0x940cb80d304e9 0x7cc0df81bb02e2 0x9e451284ff137e 0xabc1558d1905e6) (w 0x1fe447e88351016 0x19e41c5887d10fe 0x2a342f48a8b0492 0x10343be82a90046)) (q (w 0x2a4c5478a5101e6 0x7660308a3b1ad6 0xfe427c804f19c5 0x7663ce828f03b2) (w 0x23f457587591ae5 0xe2c43b887d1266 0x167c5458e250492 0x1b0c147c0230826))) (q (q (w 0x179c54684e50f0e 0x16d43ce80470382 0x1df420680f303b2 0x11e51d8d6b1526) (w 0x2a2c3e180e30b19 0x1b0c1478023164a 0x13dc2ef8a8d0f0e 0x764502879d09ca)) (q (w 0x2a4c3be840d01e6 0x11c0908a3b1ad6 0x2c942cf8452808f 0x76401b8047160a) (w 0x101405c899f140a 0x2a4a01bc00312fa 0x2e65ea80478fda 0x2a5405c86e1008d)))) (q (q (q (w 0x15da01bc037059a 0x25f401b8a7d0be2 0x4ba001ca6f0006 0xde3a1873f1caa) (w 0x11e00481490219 0x98a05cc2d31919 0xb3a086c2811c12 0x7061e383cd0782)) (q (w 0xdfc1e3828505dd 0xa020eccbaf0906 0x8f4128428f838a 0x8f66b58a9314de) (w 0x63c09783a11985 0xf5c73f8149010a 0xb4e40882e6855f 0x1dbc1388c7d0479))) (q (q (w 0x1e7c23c86f70b06 0xc39a892d1266 0x2a543bc82a9151a 0x35ac54985c702d6) (w 0x2894014825085cf 0x2174537812105ce 0x24bc47d8939101a 0x14c39a892d1266)) (q (w 0x1de41548a8d0006 0x2a4c2e3816b152a 0x260c20e40299ad6 0x1c5c2ba87e1096e) (w 0x24b44998a6f047a 0x289423c83dd0f3e 0x24e444580291076 0x2a543bc80030e6a))))) (q (q (q (q (w 0xaa454685c702d6 0x35ac549878900a6 0x9c40f687fe847b 0x53c0a28927047a) (w 0x28941ee847905ce 0x29bc44580291076 0x1e2400187351272 0x171c0b58a950ef2)) (q (w 0x2a340298d6b1526 0xf9c58f40298552 0x5161548d6b1526 0x266421a824105b5) (w 0x28944cf828106da 0xabc0858359025e 0xc042814514de 0x171c0b58a950ef2))) (q (q (w 0xaa40298d6b1526 0x3fa014c0290292 0xa411b40ff8f3e 0x35ac549816b152a) (w 0x70413140298b8e 0x51614580750217 0x1e0437f824d0d09 0x1a141c487d0829f)) (q (w 0x1d5c3a488fb1282 0x2cdc59241c18eb6 0x1ef46a2871b0ca2 0x10ac54a816b065e) (w 0x14142f041ed8d7a 0x33844618763046f 0x15445928dff0b76 0x1c1418387230886)))) (q (q (q (w 0x147a11ecd270f3a 0x135437686090576 0x1d0a11ec23d0b3e 0x964384869d046e) (w 0x2c942dd865113aa 0x2f451d83590dda 0x1e7411e8a950fda 0x2a343618b1f0d7a)) (q (w 0x10ac0d540bd83da 0x2f20d5c001152a 0x7b458f40bd8046 0x2f60d58035017a) (w 0x4620d5c1211cd1 0x18ac2f541198af2 0x5aa08cc1190b36 0x2b4a0b5ca6f059a))) (q (q (w 0xa945ca82ab00c6 0x10c4211889101de 0x39dc1248bf304e6 0xdb440682ad10ba) (w 0x3be3ce802a80c7 0x9c41ac8149058d 0x28a41da883b00f6 0x7b6029836d0242)) (q (w 0x354411bc19b1649 0x29bc3ce85b5041a 0xe34074824103da 0x24e4445880d167a) (w 0x1de4001836d1332 0x107c1548a8d0f0e 0x138434d41ed80a6 0x24cc1ff8a8b14de))))))) (q (q (q (q (q (q (w 0x1e1c00187ab125a 0xc441ee84791cc6 0xbbc32886570616 0x1dbc1bf8337177e) (w 0x7b451281530dee 0x1e741548a8d0ef2 0xe6412482d083db 0xe3c1c5836b1692)) (q (w 0x195c11b423d88f2 0x10ec19b8d2f0f86 0x8f407480f3133e 0x107c3ce8a6f0b6a) (w 0x21a4537423788f2 0x267c21d8d2f0cae 0x57c49389bf1a5a 0x8dc090815902c2))) (q (q (w 0x36e449c8837101a 0x2a343c387790006 0x11e40f6897d0552 0x3a40aa415980f2) (w 0x19440f9876d077e 0x27544cf8337137e 0x11141f585d9068e 0x28943ce87790006)) (q (w 0x2a540f6897d02b2 0xbf41268a8a82ab 0x2fb4101846706c6 0x26fc592812b1afe) (w 0x34bc1a387c30cae 0xd4c23e83370e46 0x267c21d844b062e 0x59c5c680ed01ea)))) (q (q (q (w 0x20340aa8d9706da 0x28943d589391116 0x107c0f6897d02b2 0x1de40018a8f14a2) (w 0xaa45468787152a 0xb1416541558f3a 0x18417e812f0866 0xefc07d846701da)) (q (w 0xc8425a81f105da 0x7422f835904e2 0x294456582030666 0x222c3c38779151e) (w 0x2034513899f106e 0xdb400189991272 0x4ac4b589be803b 0x2a34513899f003a))) (q (q (w 0x20341b6879d0552 0x56600189991272 0x4120f6c79d12d5 0x1b9c0038247063a) (w 0x222c1b68279191a 0x266449c880d10ba 0xf6c003c1350272 0xc54781ed137e)) (q (w 0x25f42e382a9151a 0x26fc00382c0820b 0x2a3c0828a6f15a2 0xc2e382a9151a) (w 0x524258400792fa 0xa4c41d845f06b2 0x222c0ac897d000e 0x1e1c00189991272))))) (q (q (q (q (w 0xefa003c2a9151a 0x7c44df825508d6 0xcc4010847f156a 0x25f400183590736) (w 0xc643fd410580a6 0x12d448b81f10d06 0xdd422f85750e32 0xebc38b8571064a)) (q (w 0x222c541814d076a 0x1e1c3d58939106e 0x1db442c413584f2 0x196c23f87e30762) (w 0x4d4090812b137e 0x14c4be87ab020a 0x1de40018a51000e 0x1e741548a8d0f0e))) (q (q (w 0x173402a83c8800f 0x15623c832906f2 0x3fc3ed805b0531 0xcd41ac882506ba) (w 0x257207fc4790962 0xf7c4cf81359382 0x36e449c88370a86 0x10d424a41398006)) (q (w 0x4e409483fd133e 0x1f0c32b81f1137e 0xcdc6978ba7068e 0x294414c82e3062e) (w 0x20343ce8779151e 0x2a343c38db91272 0x4a64be80030552 0x20342a181ab144d)))) (q (q (q (w 0xba09ccdb91272 0x2efc1c0865710d2 0x11e43ce8e4707a2 0x26fc09083de82b3) (w 0x27044ae8a6f02b2 0x20dc09c899f03da 0x2a343c38db91272 0xe64094897d0006)) (q (w 0x1e74013805501fe 0xea094c4790552 0xd9c1ae895d068e 0x2c9201dc1f1096a) (w 0x2efc32886570c4a 0x4e60b084791c8e 0xcf42af865707f9 0x267c537813900be))) (q (q (w 0xe640b08069082e 0x36e449c883701fe 0xc546878700aa 0xaa43ce802712fa) (w 0x3cc11e8a6e8273 0x24e44068779086a 0xaa454687871b72 0x4e44ae41598006)) (q (w 0x5840ac899f1382 0x25f402a803b0252 0x1c5128479004e 0xaa454a879d02aa) (w 0x197402b8436800f 0x3ec09689bf1aa6 0x267c4e0895d00d2 0x1e1c3bc800302b2)))))) (q (q (q (q (q (w 0x25f402a8479151a 0x1e7c07f83990052 0x30f44cf403b8552 0xdfc0fd8205137e) (w 0x20941ae895d1746 0x7c425a836706a6 0x1a409a405788f2 0x4842a180fb133e)) (q (w 0x3fc1cc80570076 0xc23c879f00aa 0xaa454687870ef2 0x22c201dc02912fa) (w 0x9e40a6888b0062 0x1eac0828939125a 0xec5128133003a 0x2a343c387790006))) (q (q (w 0x76014897d0552 0x59c2228e010bb1 0xd640978d3d133e 0x24cc0118a8b02ca) (w 0x24e4496888b101a 0x1e1c3bc80030f56 0x25f453782a9151a 0xc654a801d0052)) (q (w 0x11142ec82850671 0xe3412082b88077 0x4840c68ac900c2 0xd644d281d90c62) (w 0x233449c880d0732 0x2a343c38db9125a 0xa44be80030552 0x150c090823c80ab)))) (q (q (q (w 0x154225899f01e6 0xec6dc8939101a 0x1de400183f503e2 0x29bc1548a8d0f0e) (w 0x7420f802912fa 0x29f40188a250f3e 0x5ac05e8a95000e 0x2a2c3768b248077)) (q (w 0x26fc124865d0362 0x112c4cf8401116a 0x24e4406801d06ba 0xc1548a8d0e6a) (w 0x1563bc802912fa 0xc5648d3f05a1 0xcdc3b6819a80af 0x3cc2df899f0876))) (q (q (w 0x4b411e89bf01d2 0x269431880570242 0x7420f8a6f00aa 0x233449c880d0f3e) (w 0xaa45468735125a 0x29f4014897d0006 0x289401d80790ef2 0x2a540038a7d0062)) (q (w 0x1122003c0bd02d6 0x1c2c0cf849f0aaa 0x5ac54a401d8f7a 0x1e0038a3b0fda) (w 0x3bc014c611146d 0x188c51b40319a4e 0x154401880ad0077 0x3fa018cd2701de))))) (q (q (q (q (w 0x3bc0cf40558732 0x288205ec14100af 0x484082ca73029a 0x71c07c811b01ce) (w 0x17a417a809b0b52 0x25e208dc35d04da 0x266c4dd8a21109e 0x904106814701f2)) (q (w 0x1d0c2d4809b05ea 0x180c597811b025e 0xd7438686150c22 0x27545df871709a2) (w 0x194418d8ce11a8a 0x3bc05b80bd0026 0x16f40a08cf5066e 0x15443ce87bd005e))) (q (q (w 0x95c140411b8062 0x4a64ea83590292 0x17a403f84850f6e 0x2b0449689990d7a) (w 0x2c670845f0526 0x1f413241358242 0x340b1813989ae 0x4d4328865b0bbe)) (q (w 0x3209ac00b0aa2 0x154432885df0272 0x27541ae80368273 0x28dc5398a710afe) (w 0x154400686230e16 0x29cc5758a708283 0x50458284e505c2 0x1c5c1498887120a)))) (q (q (q (w 0x1e746708b8508be 0x4e40b141418f16 0x4d43d481410cb6 0x401a87f10242) (w 0x1fc28f400b8016 0x2f40064135825e 0xb2a05ec5510ca2 0x1fc4ea813984ae)) (q (w 0x1af42f4848506b2 0x27541ac81388283 0x43209cc07f025e 0x25cc1fd81a50482) (w 0x11409c8a3d147e 0x24bc445880d11f6 0x2f6407c87ab1272 0x1e743d3812f00fe))) (q (q (w 0x1160a0878b0efa 0x11407c80cd06c1 0x117c0ee814117b2 0xc43ce80bd19c2) (w 0x28f40488a3e808b 0x12ec006819f01de 0x117c2a8879d0f7a 0x15fc446407f99c2)) (q (w 0x1ec09784bb001a 0x1fe2a8879d00fe 0x1f7439f8e25146d 0x18a4031899a8123) (w 0x1e2c4848a7514e2 0x18c5f18a7280c7 0x13940488bc70e2e 0x4d4132851f0bd2)))))))) (q (q (q (q (q (q (w 0x1e7403e857f09ae 0x1944006870b0c46 0x2c022807f0aa2 0x401a811b0062) (w 0x2e04c80070fe2 0x2882022c6231441 0x2c022800d0c22 0x401a811b0aa2)) (q (w 0xa2005c0070fe2 0xa63de8651177e 0x1544014803b0019 0x2c014800d00ae) (w 0x401a811b0aa2 0x1512005c0070fe2 0x3432880e513aa 0x2c067816f003a))) (q (q (w 0xc42a8879d0cfa 0x1fc400080350236 0x2f042a5400b800e 0xc6c006870b0076) (w 0x154408d800b0e36 0x1c3f88001006a 0x9b409787428017 0x158c16a82f506ba)) (q (w 0x18a459781a90aaa 0xc429b870b003a 0x1e743de833719ea 0x19442ed401d81de) (w 0x15443ce801d0022 0xd40058009001e 0x7600387f10002 0x24e4496893305d5)))) (q (q (q (w 0x28dc2a882668053 0x401a800b003a 0x2ad2005c0070fe2 0x1c24271401d84aa) (w 0x19442af89d5009e 0x3c0048b3f0022 0x42018c72d0e56 0xee38d85290636)) (q (w 0x2a9c54f85490e7d 0xec376859f025e 0xee18d801117da 0x11623c839907c9) (w 0x9040a481a51311 0x2462027c2cb059e 0xec38c86a7026e 0x8ec38b83230ae2))) (q (q (w 0x13c13882690666 0x203447d8933055a 0x24e4497892d1116 0xf4534836d1332) (w 0xd64097800500ea 0x5da01dca9f0d7e 0x15e03a812f0516 0x17b44c480470069)) (q (w 0x18e08187eb0be6 0x13c4e482710ea1 0x203447d89891a66 0x24bc1e58d3d1116) (w 0xec4cc89ab1272 0x4bc1ac803d0d7e 0xdb43c58a9f00ea 0x44201dc0571462))))) (q (q (q (q (w 0x338a027c12f0e36 0xb3c3ce8b3f00b6 0x2a9c01d839b0342 0x8c0978075009e) (w 0xee1ac8009001e 0x14417782550501 0x18e4159404f850e 0x6b402c81ee80a3)) (q (w 0x1bc40ae87c5067a 0xc34205847f03da 0x1663ce800f1392 0x40c53d80630075) (w 0x17b4249403b8fd6 0x272470786510d4e 0x117c23f86310af6 0x1dac51887e11a8a))) (q (q (w 0x208464e866717da 0x2a7c5e0879b0e36 0x32d42be4063887a 0x1fe22f84791462) (w 0x122031c6cf00c5 0xa4445893302ca 0x2ab41308939125a 0xdbc09f40918ef6)) (q (w 0x35f448580bb0fee 0x2ee1b881b31a8e 0x203449983ff1312 0x151c49c892d10ba) (w 0x24fc00887350b46 0x17340d8815b0492 0x29a43bd80911462 0x2f63618787007a)))) (q (q (q (w 0x2f4066c023153d 0x16432e86a70bda 0x1fac53d81031392 0x33453d40598076) (w 0x54459f85e6817b 0x16d4004800f1312 0x6cc4898d46819f 0x153c181837108ae)) (q (w 0x168c41b885d101a 0x24fc39a82491272 0x33c2f9821b03fe 0xf453485c70f3a) (w 0xf63bd867f14f6 0x30641ff80950095 0x6c048820b1462 0x19fc01e86a70bda))) (q (q (w 0x1e1c3618059017a 0x2401d8063154e 0x2c08187eb001e 0x11b469f400f800e) (w 0x233449c880d07fe 0x1df439a892d1266 0x1e7c013841f019a 0x1a7c31c84411462)) (q (w 0x1df42f68735125a 0x7dc14c85828077 0x244066403d8296 0xec4e4803d1462) (w 0x1fa01dc5ed0d3e 0x1f846a281990c62 0x55c39d87c30622 0x14a43678a9f13b2)))))) (q (q (q (q (w 0x1e6c38d8023015e 0x5fc01d8aa71782 0xee2f68a7b0416 0x24fc2a380bb0b45) (w 0x6c403c89d90492 0x9ec4e48a310cba 0x2174534801b0122 0x24b44998939101a)) (q (w 0x17b43c48cc70f56 0x29ec0118a9f0d8a 0x16a42f28a30807b 0x14a43678ba10cce) (w 0x20dc01e8aa70e36 0x331c36287ab1272 0x17b401d8023153e 0x3c08186a70f12))) (q (q (w 0x1c3f5800b14f6 0x14a418d89d88077 0x35f41bb403d8e36 0x6cc18182fb17e6) (w 0xdc40ff82b115ae 0x23ec49989c91102 0x13fc41b885d101a 0x24e4497892d0a9e)) (q (w 0x1cd449f85a31462 0x29a410d8249024a 0x331c2e38a7b155a 0x2a7c33c87870d8a) (w 0x28c40a983fe80b3 0x1cd449680291266 0x2a9c02c817f1312 0x281454f8cc7007a)))) (w 0xa653d8aad0046 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,15033172057),(2,15570952368),(3,15033376864),(5,16980377721),(6,119860593524869),(7,15033491577),(8,119860593524871),(9,119860593524883),(10,7858970574622003503157),(11,123708011634809),(13,623959260964815701985057824793),(14,869299742516346920),(15,59156649663194098976360092661241380869),(16,106115221422132),(17,1876181),(19,9076834018294884655257),(20,623986766683637670199943692329),(21,139104731275453),(22,9297843639466133823521),(23,9798992004),(24,591806975566278766259881910407),(25,8560320669634796781608),(26,14362288214),(27,108207568655557588473913399),(28,15302434965),(29,123159664599081),(30,9298199462874862592124),(31,107603142224867123278454820),(32,1117015317564457080),(33,14362271799),(34,968380035038765096),(35,7933059324528877953064),(36,138546787024920),(37,930999826210399725391243444312),(39,574460400068223072287630721064),(40,124825169939925361597136927),(41,12953264180),(42,9076834018294884655144),(43,106115154108456),(53,2040037),(54,19948751844240868136501252),(56,84121834545192),(58,9195020328),(59,79723788017704),(61,84121834528808),(65,9731907624),(66,10268778536),(67,2535519104199723463555937063870484),(71,138548733771828),(72,5111474265823770248676545724342313),(73,1207024624592855044),(76,1491011),(78,9261130317296189997108),(82,127008023117960),(83,711652309847171095),(84,136354073288824),(85,6287839163020111044943508718927876),(86,981897982156210240),(87,15503843504),(89,126034796807881184953008164),(92,257522661627091298389806456873),(96,139104865665144),(97,828750303037956231),(98,515045321926098099812703469702),(104,15101255893),(106,309514329519489523862856769561),(107,14027448510),(108,963870386418819095),(109,5030607102133695948204792317550617),(110,864796144030818462),(112,6937277362911205783907758458003481),(113,31133566345106709893292054),(120,1783485376896278532),(123,299614738804488115303301300246),(125,2454463750953809558968432324689928),(126,968380035038945433),(127,9076834018294884663479),(129,138551350992993),(130,4665479150427130598729029706391574),(131,117107988783156),(132,623991906020791995925702058141),(133,609136623815170812868958421032),(137,16980385985),(138,117107988668468),(139,869295345208918056),(140,609137833884810179799797645457),(142,954848892909838389),(143,13208364209366676987945),(145,14647012049144898576388),(147,287228688692211925017509961747),(148,574471281544374290017346953256),(151,1908776),(152,103366958029716727928135687),(158,84628386433217748785111057),(161,9150301217023463555192),(162,74357498024312842293927976),(164,106115288473640),(167,107599010100150317097590829),(171,9298203975272059240620),(178,7261870197505461475076664931459097),(179,93091900341310668878880793),(180,55615974755097390040408105),(187,8560158545545769582632),(189,9298118361792853803060),(191,106111194005528),(193,70126184053354924594487456),(200,57430765657760713921413252),(206,15503966398),(208,76170222711448091618607144),(209,2039991),(210,59156893094199304132117123171017236486),(211,1139516821147476115),(215,477897147109524877472645136524),(216,14698340511),(218,4990042272347147856988088348753961),(219,3984960646211910934569),(220,76170591758968490734878868),(222,869295893823824007),(224,1032479775680835256240996524053),(225,11437373171306787676191),(226,11879686184),(228,1135037413527748797),(231,1108007567077138589),(232,84625951183758698876117000),(233,1044962118955540645),(234,118211594346631),(236,828762948294066216),(238,1035932929870848134),(243,287234733911821991750637297705),(244,178125984538633),(245,138552693751929),(254,84628054391829918900232212),(256,711654512695975969),(259,9150287705672744706081),(262,14698602646),(263,107603142589665840122880101),(264,2039848),(266,10367493556174091345942),(269,8412152194057900466201),(271,55617081735400891926749224),(284,15503990977),(285,13208413748962578186278),(287,106115489849489),(289,217895582757060687011158106117),(293,108864805740689),(295,126034501659974902866935813),(297,2454389457624683023001919437324308),(298,95118829191208),(299,95118829854760),(300,125905692565544),(301,90718635196456),(302,623991300893596719630957051945),(303,126458199482487),(309,1026915284114505769),(311,1026915284114505781),(314,2150190453584585897409895756611588),(315,93696104699460626541699079),(317,108203325431501441642864647),(320,8560118009300698333224),(321,15503966423),(322,100617059360808),(324,20106967047813607907109933848998363153),(326,127005875298344),(327,8560118007651430891560),(328,402914927679365975791050091122586361864230),(330,138554371768461),(331,860287595594170409),(332,1035923583015108649),(333,1013416028762390664),(335,9150418326556760252457),(336,108864805675048),(337,127558852731087),(339,139101174472756),(344,1032473428561901739074327486470),(345,124825059259460919339827231),(346,13540410107939457957927),(347,36573806464465124410597401),(350,38552277361872608387087029389998825608),(351,101715899654184),(353,7932969250889076621465),(356,8560118009300832780328),(357,8560081975006121230376),(359,8560118009300832550952),(361,32038895686787773401235486),(363,7084346957107567919145),(364,886396201694690895436865437737),(366,16644874360),(367,299616552193145448315199102996),(372,240186664045584383773675610126),(377,107598678058756990325628973),(379,65968618583419216146528560072083316754),(380,64987585093062865193459753),(382,3456759802610970293228846808983953707041439748),(383,93091014645392451370721300),(384,9298127404177554374686),(386,869298093988085920),(394,1387177408666705956),(397,15973703895),(399,2048763556934763688188181169250326),(403,36573806527533662746484772),(404,106115288719412),(405,1044962121102794887),(408,7121298999746991915048),(409,11437526291494960676886),(410,106115490054319),(411,137455463833775),(417,14610298719827592028177),(419,14429814943),(421,15100797081),(422,138554371768492),(423,299617156656100303720688066582),(424,127557107720365),(426,8377249254085287559378848803184665),(427,9113547359708362563741),(428,12953460776),(429,9298267022367435382940),(434,2535519096039289704697708442468372),(436,9150449853405433364521),(444,12282388532),(449,110629920908487532063866950),(450,9298127371192272715900),(451,2454458795566616587105469020233753),(453,1387141674136010772),(457,117112081784853),(458,15638257704),(460,106115288719400),(461,106115287646248),(462,101717107744808),(463,846777896962129972),(464,8560325195777566638213),(465,828760198978109492),(466,846774597487591476),(467,846777896022474804),(468,114362498097192),(469,4300262072179287357379657932677142),(470,108864805740584),(471,1396149973036613654),(475,623991300008080946497585586217),(476,7859182270744404107411),(477,309511608144956658305802092552),(478,1071961177268347046),(481,963886876610732057),(483,855785096552431766),(485,869291495643095080),(487,106115154231348),(489,76170628670470486773850265),(490,68009936535594184767217704),(492,122058744193076),(493,106113409425448),(495,84628054184645643940839441),(496,80273342496821),(497,1013427027972390936),(501,106115556941876),(502,9335115464621499588753),(503,123709957873817),(505,31133566345106709893341209),(507,11437373174605322534943),(512,36573843357952170841579545),(513,609137834401373061459521863817),(515,15503991003),(521,127557644689544),(522,6247232244784786599469680049668102),(524,15503990960),(525,178126320082948),(526,5111788733727647288422684939223193),(528,74357350635029282178637959),(531,15089733919008555704326),(534,118211795460229),(539,869298094659068061),(540,869295344135151769),(541,106115557081245),(542,15504023687),(543,26296534901074886576562205),(544,1022569605757963434224976732191),(546,106115557072948),(547,138003005079700),(551,255046176753645897292802596905),(554,1736824),(555,1842008532686258180),(561,1022570210552941657016003649558),(567,106115691372716),(568,1040449725718012039),(569,16644751446),(570,959382182505422900),(578,8486529200182671515712),(581,217895582757038166813528195080),(582,828760199582089268),(584,623979815286658157105034461236),(589,1607818055877165076),(590,124825059259460919339827225),(595,1135011021691519029),(599,117112082309172),(606,9298194966416557285481),(607,1135043453593067585),(615,869298094525046960),(631,959351393092788276),(639,118211795673247),(641,1035945575865442438),(646,118211795263540),(660,15503827137),(663,1116958684795822145),(664,15053020595190753755202),(668,1112492474402897972),(671,103366625961301252495368217),(673,2454463747326441646688199405412374),(680,16980304079),(684,10921503928657643905062),(695,1013427027972718656),(697,39549238965584192134316546891953938440),(699,15033368672),(715,7637744768020833730696),(720,1117016416941883512),(721,4464598511229095051300),(726,1126024165750923316),(727,33249260523575288963399721),(736,959370087072161844),(742,106115154108468),(748,106115557081140),(756,1035953266741813289),(763,103367511432038939214684179),(784,139104865755256),(793,106389051217824415679250449),(795,69289619915666224934273922436493246516),(797,13208332683068297371689),(798,103367511418528140332621849),(800,1108009218089869462),(802,102265185861787),(804,136347764326487),(806,6715326495144419696774),(809,108504892618945568815964185),(812,123709488111775),(814,13893116063),(819,127558852550839),(824,2352977409606350870395089460576276),(830,15436906723),(832,138552693874844),(833,10330573015638421454853),(837,2941239),(840,1117009262330716185),(850,14362280022),(851,1753174),(853,9298118332651164639285),(856,1076477972511776935),(858,9261337509272361509036),(870,127008022667411),(886,15369609392),(888,135254628614303),(889,886468435123296014099766763527),(891,869295345343078550),(906,1135037413527748780),(908,201218077605934),(914,959367885968556165),(920,123709957546129),(922,13872496542763081990185),(936,93696104699460626340372505),(970,93393320049403090404974596),(998,1135034664748851407),(1010,15973728446),(1011,1135012122142826652),(1019,1751936540138848260),(1020,3481897),(1023,117112082473093),(1024,292184982837694851586086641686),(1028,13134545706772720951337),(1029,3514653),(1030,3547445),(1032,1769972931565568044),(1033,108203214755541699262930991),(1036,11400231966485950660616),(1040,127558852673712),(1041,3481873),(1042,12953534641),(1050,3514649),(1051,3547417),(1053,93696104915636158239940630),(1054,262470492037476332793191841836),(1055,3547421),(1058,3514655),(1062,1008928926440472734),(1064,15503769766),(1070,3547433),(1071,124826092160020613624643610),(1072,15348127970173154623520),(1073,1783483730447679532),(1078,869298094524833937),(1079,108202698242201285109932073),(1085,160950945671151468505186172948),(1093,3547447),(1096,51177732271744540592822693277680771078),(1110,1139538263033618577),(1114,11363757328497979400217),(1119,84628054391816724827807751),(1120,136354877857879),(1122,123709756547225),(1124,2040023),(1126,3383639),(1127,720660063086346375),(1129,3514711),(1132,93997782959210404992327709),(1138,14942159953224739758086),(1143,11437373174605322559519),(1145,3514721),(1149,3416421),(1150,3481957),(1151,127557107581101),(1154,3481959),(1160,881451091183166767883663024196),(1169,124826092412252981700476978),(1177,3383655),(1181,1139516820946346144),(1184,3416445),(1187,14899667116),(1193,299617156656059775173943246868),(1211,126034354072493372836585513),(1217,869295894964707481),(1222,106115221414045),(1223,8560271147081997156376),(1239,9298230997419579539653),(1248,869299194304897169),(1258,122060220670124),(1260,1135026966690889852),(1262,136353804632183),(1264,11437373172956054994975),(1265,14228070465),(1269,15503966419),(1274,68010010345087378566348934),(1282,14430150863),(1287,8781663611061588770958),(1299,11363757328498918924313),(1301,123709488251015),(1306,1117012568181407864),(1317,1135030816122511484),(1321,9150409303414520447096),(1322,127558449922184),(1323,16980435137),(1326,1135030815786909820),(1329,1071984270032773325),(1331,1116972980930379896),(1333,123710025072775),(1367,16779108542),(1370,12953575596),(1371,12618009843414641926169),(1376,3383607),(1378,2393542229418190921537392270819348),(1379,15973728467),(1380,12617996333166656643094),(1381,11437512784544503603222),(1382,11437373172956055117855),(1383,122060220809366),(1384,118211795476633),(1391,833250051756654632),(1396,7121271962204766388360),(1397,108203214782563847118823494),(1398,9150310206077084893214),(1400,7121159369465303056526),(1401,2039992),(1405,1135030266366623900),(1412,123708950970527),(1414,999900284628230297),(1415,127555160875089),(1420,833231906056503320),(1442,869295894964723865),(1449,3416373),(1459,8301904129064263073949),(1461,123709018071193),(1471,1121512867863363608),(1472,8377402724799867251619418779992086),(1478,11363716799950899028004),(1482,89464348029142593159110694),(1485,869295895434494109),(1487,130857454665901),(1489,16845750444),(1492,9298230997419579277484),(1495,828762948696899734),(1499,15504023718),(1504,15503728817),(1513,9076653869361651695667),(1516,1108007568553975958),(1524,117112082432069),(1526,130857454641328),(1527,113260906135695),(1531,7674633752569565028488),(1533,72241914774010535626440844),(1534,963857191877664901),(1538,9150553435095270719608),(1539,954848886466486293),(1544,137454927274174),(1546,7933050317332106633369),(1554,869298094524858527),(1560,139101174472878),(1562,11437373172956055117849),(1571,138552693170293),(1581,9076870068535266099366),(1586,130857253478576),(1606,11437445230550093045801),(1611,7859141725702904266899),(1616,954848893111279751),(1623,9113650940298956841093),(1624,127008693616775),(1628,7933059319581075726472),(1629,828750302635253896),(1635,138553766912117),(1643,93695551328666361425813529),(1655,37222603058978762911321896711393214600),(1661,855785096552300583),(1663,886400735277397602011667947561),(1664,15972687935),(1665,936862535100989575),(1667,14430126287),(1668,9335169511116435325048),(1672,869298093987987615),(1674,129757943177392),(1675,15101313184),(1687,14899724463),(1692,15101255840),(1694,8560316177031829520541),(1709,15101190334),(1714,1117016417612570744),(1716,119860996194508),(1717,249),(1721,107598678076772488547999780),(1727,93696104730988573517668377),(1729,84628054391823321830498329),(1730,15975272215088604815391),(1736,58337386136381010359820311),(1739,11363757332347545362452),(1743,138003609215111),(1746,8818588628804915822788),(1748,127008023158934),(1756,13872496543862660726837),(1760,1468229559052197894),(1773,9334921800491069735086),(1781,1062963875161702575),(1783,1117015316825890936),(1785,1035937327917416615),(1787,8301904129064263000223),(1789,1117016417612955768),(1798,8560325195776627441798),(1800,9150598490336890814584),(1801,129757943013552),(1803,1139547055904981088),(1804,9150404802561591402519),(1810,135255568162993),(1817,1116976830026424440),(1824,15237402452140222750751),(1847,1139547059462455416),(1851,11363649245956488470569),(1854,126037785180420023637155881),(1856,337597993417555398603645537157751930953759),(1861,1139547059462267000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728368 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa4202cc47f0339 0x2424233846910ba 0x13942a3886f0172 0x1e7410685e713b2) (w 0x18e0db82790cf2 0xccc21688d91355 0x9e40318121070a 0x2b444e48a050b6a)) (q (w 0xb0c07e83b680c7 0x18c5188479004e 0x281454f803d154e 0x1ea40bf89890046) (w 0xec3ce80290be6 0x2c08187eb14f6 0xa62014c00f000e 0x1dbc19b87e10e36))) (q (q (w 0x11e416181530dee 0x954164403b8f3a 0x154198829d156a 0xf61ac839b0bb2) (w 0x3cc0908bd312a5 0xef202ac5f3069e 0x12f2031c723050a 0x26ac02a80798046)) (q (w 0x2a9c20f843b0f0e 0xe6433380ff00c6 0xd202ac79f08f2 0x484099812b0602) (w 0x8c69e40638fd6 0x7c412980f31356 0x1fe25884b7083e 0xb3c14081d303b9)))) (q (q (q (w 0x7fc41a817900c2 0x11fc56589c91112 0xd6403f845f156a 0x154518878b0be6) (w 0x184c057801280ff 0x1c2418984bd035e 0x12f204ac73b17da 0x25438d829d0066)) (q (w 0x20d44d5817900c2 0x222407480f3070e 0x128c5658ac51392 0x117c55a847f08fa) (w 0x1e2c3be85f306b2 0xce02a8a3106da 0x90401181a5153d 0x9fc40688fb0596))) (q (q (w 0x3dc49c892f00c2 0xa7403c8db901f6 0x1c5c391871b154e 0x1e2c3be85f306b2) (w 0x2a9a04ac0551462 0x27243538c110036 0x276432a86510f86 0x1d045f687e501ae)) (q (w 0x6e1ac8033012a 0x276421d872317d9 0x272432e8613047e 0x82401681ff1356) (w 0x28c4031807f0036 0x5b41ac812f00aa 0x40c007802914f6 0x6e00387eb0016))))) (q (q (q (q (w 0xe6c198801d074d 0x275432881b8803b 0x16d400e83eb088a 0x29ec00d817b0342) (w 0xa41ac800f0fd6 0x6e003800b0206 0x1cea016c4a70669 0xd6425887dd025e)) (q (w 0xe1456740338292 0x2845a9889080ab 0x2b3417488850146 0x16e401980550d4e) (w 0x9041878257005e 0x27240fc8aad14d2 0x117c1e589ab168a 0x12e41158965156a))) (q (q (w 0xd6425884791462 0x21414040338292 0x3c0198055825e 0x6c4c4814902fe) (w 0x1fac081802906b2 0x152007c00b000e 0xce081814906b2 0xe842098afb0251)) (q (w 0x2abc011808504de 0xc2c55a8ba3025e 0x524016800f0066 0xa41ac89890796) (w 0x40c3f5801b02fe 0x2c53d800b000e 0x384a003c0070fd6 0x44c51b400b825e)))) (q (q (q (w 0xd4068800713c6 0xf4a007c0070002 0x3c0f5401b8b32 0xa406880068053) (w 0x202419382b08067 0x3c33086ab0492 0x1cfa02ac8fb000e 0x3a41af85c5041e)) (q (w 0x12404781fd0466 0x24cc4e4827b00aa 0x251c244883711f6 0x28c449c892f125a) (w 0xcc01a80910e6a 0x2a7c03c8aa7198e 0x356c30d85a50cea 0x1f340978721158e))) (q (q (w 0x185c3f6860b13b2 0x1c00780290046 0x3a45f4897680ab 0xd2424c887b1142) (w 0x1cc4355824912ca 0x1542f889890092 0x1f3422f8ac7025e 0x7c44ec8d5b0e42)) (q (w 0x198430b86750c16 0x1c2d28033006a 0x8c3f68a9f00f2 0x1fb45258029001e) (w 0x1560078029000e 0x92415886fd0b45 0x9e44f04063886a 0xd2c4da825d1436)))))) (q (q (q (q (q (w 0x356c22f861b147e 0x8c2b787cd025e 0x1bec266863680f3 0xd7c074873f0b8a) (w 0x26d411987b505be 0x251c24483790b5a 0x1e44b981651436 0x222c499827b00c6)) (q (w 0x1cd449c892f125a 0x19f46638033006a 0x28f433c8485148e 0x356c2d28675147e) (w 0x1c84563861b132a 0x1542b787cd025e 0x1c00780290046 0x65c42f887680c7))) (q (q (w 0x1e621a836f062a 0x8ec57582b50705 0x25dc1c9838a80ff 0x9244848903101a) (w 0x145c73e8842811f 0x27c058804d03b6 0x13942e485cb141e 0x1ed403c808f00fe)) (q (w 0x251c24387df05e2 0x9242278a1b0f3e 0x291c520825f086a 0x7c451e8485147e) (w 0x26542b385a50cea 0x2b1c6ad845f0c36 0x15bc3e6812f0e42 0x26d401487310046)))) (q (q (q (w 0x18c2f889730696 0x1c0078033006a 0xcb416b404d80aa 0xd34507873f00f3) (w 0x97423a80dd0a0e 0x25cc1a58731009a 0x2b1c09780630be2 0x186c6ad87210f9a)) (q (w 0x169401980350ade 0xa40078023000e 0x185c056403380aa 0x190c3258055009b) (w 0xa600380290066 0x1ad43ef864b14b9 0x16943678419173e 0x1c6c00384070fda))) (q (q (w 0xce00780290f36 0x1ad202ac6c714c5 0x1c6c4108063973e 0x192c0268a3680ff) (w 0x1694367807f0fbe 0x101c38d879b0066 0xf82014c0070052 0x1f0c00680130022)) (q (w 0x1e743238d5b0fc6 0x1366ad83e28067 0x1f7a027c04f0591 0x1fe04d8a6b17f6) (w 0x4c008800d005d 0x20845f68599001b 0x1c6c203839506b2 0x4e305800c8023))))) (q (q (q (q (w 0x24657837f0369 0x12dc0c88359104a 0xcca004c3b907ba 0x18456082cb04e2) (w 0xdb40b383bb10ee 0xa400b8006811f 0x4bc0c183a88123 0x25e42d28d170472)) (q (w 0x2560038d390052 0x32ec00a8a6b07dd 0xa4042814907aa 0x263a00ac0070c2e) (w 0x5409783590c16 0x1c01480950c2e 0x1fe42ac8a70802b 0xccc4cd888711b2))) (q (q (w 0x9e4361813b0c3e 0x192c53989bb1ad2 0x345c11c834b118a 0xd40148a2112f2) (w 0x1c00a8d390122 0x19d4325800c802b 0x24630b85a50c16 0x35a200ac007002a)) (q (w 0x10ec18283510c1e 0x1d0439180050052 0xaf204ac0070b4a 0x8141a689590d26) (w 0x21c6fb82bf061e 0x301c1d58435011e 0x288409980951336 0x4bc1ac80171a2a)))) (q (q (q (w 0x3c53d85a50472 0xd400a85f10052 0x2882043c0071a72 0x5c047ca73056e) (w 0x5404880870472 0xa40038d39006a 0xa7425182c8802b 0xd4418780310066)) (q (w 0x345411c864713aa 0xd643a08723000a 0xeaa019c12f0b4a 0x29ec4bc80d90be2) (w 0x5c5108033006a 0x8bc1108229001e 0xce0038029002a 0x1d046d284d30025))) (q (q (w 0x8e40978359000a 0x1c01980d10b4a 0x5c51040138052 0x25e2019c029000e) (w 0x540038029045e 0x29cc1f98a70810f 0x58a04ac6d91376 0x190433e877701be)) (q (w 0x18bc38487c30b76 0xd445cf8d150062 0xd740198087012a 0x191c3ce89d506b6) (w 0x5c11c85a50442 0x541148013045e 0xce0078029000e 0xcc01a808f12f1))))))) (q (q (q (q (q (q (w 0x541178239002e 0xce00980070052 0x25c44d984011325 0x2604400897e810f) (w 0x150c4d1408f92ce 0x29c04785f1056e 0x1e2400b85e9010e 0x34401a82390046)) (q (w 0x8a40f880130066 0xa400a822f0442 0x328401e4013800e 0x2d9c198801d0fb2) (w 0x443a087230bb2 0xe6c2d2812f06b2 0xa40098053000e 0x1f8c251848c802b))) (q (q (w 0x10845158d9f0eea 0x7669c879d0c8e 0xa4009805312f1 0x21e0078a7a8067) (w 0x12c411d845f0ca5 0x111400e89f509ca 0x4c02989d51c4a 0x19643ce8647002e)) (q (w 0x9e436c80070052 0x26ec06d8a7314e2 0x288432c87a70db2 0x1c00b86470506) (w 0x21c0198029002a 0x190432683a6803b 0x34543178031061e 0xd742228351173e)))) (q (q (q (w 0x21c00e82f901b6 0x8a41ad8a210066 0x1e7469c86590506 0x14c00787a70c8e) (w 0x5c2d280150026 0xeba00ec029000e 0x222c24e80319a02 0x41449c892d0e2e)) (q (w 0x29cc13c86c30e6a 0xf0c51081330472 0x5c00e803512f2 0x4c0298007002a) (w 0x560078c470052 0x95429c804f0079 0x134c38a81c905ca 0xe6c00887231b4a))) (q (q (w 0x34542d287410046 0x54068812f06b2 0xa4009800f000e 0x17c46c882888023) (w 0x14c330897112aa 0x34401a87890026 0x5c11881f10022 0x8c6638029000e)) (q (w 0xaca00bc00f002a 0x24b438b888b0062 0x1e2402580f71272 0x34401a80a70046) (w 0xa4110801300a6 0x54048801704f2 0xf8a00ec011000e 0x1dbc03f40318e42))))) (q (q (q (q (w 0x17040b48539073e 0xd340e484af061e 0x8c41148617158e 0x132019c0230122) (w 0x190c006870f156a 0x3c39f80330c96 0x44014801300a6 0x5404880170b4a)) (q (w 0x12940264033800e 0x4c01480530066 0xce00380150122 0x190c01ec6170019) (w 0x2e7a025cd5b0fca 0x12c55a84a30066 0x442f485a50062 0x24400980530046))) (q (q (w 0xc60038029002a 0x1a44af801d12a1 0x29c01885f101f6 0x4c02985e9002e) (w 0x4406880350f12 0xa4118822103e2 0x1c0488023198e 0x1c11c800f002a)) (q (w 0x1ec1f040078052 0xc3c140400f80e2 0xe0400740118612 0x4e12a828e801f) (w 0x96438484030501 0x3432885bb13aa 0x4bc1ac80050dda 0x23fc00640158f3a)))) (q (q (q (w 0x1423f83470de2 0xa543a140178f3a 0x8d42d48083018e 0x1400b8015016e) (w 0x8d200ac12f06b2 0x319400685a90caa 0x34bc5d48bed0e82 0x842ec87e70e46)) (q (w 0xfac1538053000a 0xa8c006401d888a 0xe545f6871b0636 0x218a014c3590e36) (w 0xc6055846708d2 0xebc1da837305a5 0x106436780628067 0xd62d2871b155e))) (q (q (w 0x1365db843d052d 0x1c6c20380550019 0xec60a81d4809f 0x1844006403b88f2) (w 0x30c202ac6230aa2 0x126c4044063850a 0x34453c40718492 0x1094234883c80f7)) (q (w 0x14c42138365158a 0x10cc1b2407f8256 0x4ac298807f084e 0x15446848a7880ff) (w 0x2a043c79d0056 0xd1c3788a350e1e 0x1e744e3847f0cba 0x1e0421a86710256)))))) (q (q (q (q (q (w 0x8241ac80871562 0x2e1b689a901e6 0x6417e808d00d9 0x9fc233819502e2) (w 0x6ec0df812b04fa 0x202c4e387511afe 0x21fc00b8ac1106a 0x2ac421a8a2710ee)) (q (w 0x2c348812f00aa 0x2994554836d0f1e 0x26a4079820906b2 0xf1c03184b08017) (w 0xe640af8477002f 0x5e1cc80168033 0x11bc38681191cdd 0x16d43d28359002e))) (q (q (w 0x39bc3e983ec802f 0x11bc1e2821e80c7 0x301403b80630962 0x29e41cc8359002e) (w 0x24ec1ac8019046a 0x11bc6ed40178732 0x20c0bb88ad050a 0xe641ac812f0b52)) (q (w 0x11401680148033 0x5c1cc8359022e 0x2a4c552800b145e 0x32005c029130e) (w 0x281400ac6250c26 0x2e005801794f2 0x2ac4014c5511cdd 0x29e2031c7ef008b)))) (q (q (q (w 0x1fbc55880778052 0x2c5498a450107 0x20242a381e88017 0x115c55280411166) (w 0x48406980a517b2 0x258c0ba81bb0b52 0x19447e88351016 0x21f443f806100d2)) (q (w 0x92445a848b0486 0x3cc5328023153a 0x2ac453c879d086a 0x2a4c104800b00ee) (w 0x1a42020c9871352 0x261c54980410052 0x1c3c01b8aa480ef 0x28bc0548a3506ba))) (q (q (w 0x196c3788347033a 0x8c54e847f09fe 0xd0c05f40378f3a 0x22c0b88123039a) (w 0x9d2043c19700d2 0x1c40a782ab004a 0x36a455286790d82 0x299455481710242)) (q (w 0x960118a9d0492 0x2a9440a80931ae5 0x19c03280a50fee 0x258c2d4802500c2) (w 0x271c0cb8195010e 0x202c0dd81bf006e 0x208c3fc88fd106a 0x21f443f8d071266))))) (q (q (q (q (w 0x2ac421a88b510ee 0x29945548a4500ee 0x19a44d480f30412 0x2a7412487830b6a) (w 0x2a4c02086910046 0x1a44031800b130e 0x5c54989870082 0x3cc40c8d968017)) (q (w 0x1a40e84025886a 0x960958024806f 0xba005c07b0015 0x16d40238cb90ffe) (w 0x2c64005808514f2 0x106522800b02da 0xb62023c2dd1539 0x9dc15884671206))) (q (q (w 0x10d437e86ff191a 0x2ac40db88d90d82 0x2b440148a9d138e 0xdb44d4800b0046) (w 0xec5178a790f1e 0x2a940058a450082 0x299a014ca930106 0x1b3423885b50ffe)) (q (w 0x1ec005802914f2 0x2a1a005c8c9002e 0x192200bc00b0c92 0x2a1c2f78a2f01aa) (w 0x34f425a40298016 0xa44d4821708fe 0xd6409789870046 0x38c54e4029948a)))) (q (q (q (w 0x4cc53c80230052 0x2c5438987145e 0x24453c4029954a 0x1065498aed0077) (w 0x3442014c1cb0052 0xd6410b898d0212 0x26a453c80230d9e 0x45588a2f01aa)) (q (w 0x2c54389870bde 0x18c14f898c80c7 0x28bc2f780d51352 0x2a1c0008ab1130e) (w 0x291401480410016 0x134c28a40298396 0x1bc428180a9146a 0x11dc005865d0f3e))) (q (q (w 0xa45228057025e 0x3c40df404194f2 0x202c0348d7305ee 0x122c12188fd106a) (w 0x22d421a887d10fe 0x924104812701e6 0x299400b87830bde 0x2a944c3800b150e)) (q (w 0x197400a40418082 0x2a7402089a900c7 0x10653c8a450046 0xa402086cf0ccd) (w 0x2c242d04029948a 0xa45498aed14f2 0x3d412740298396 0x139c03f82fd0dfa)))))))) (q (q (q (q (q (q (q (w 0x18f42fb827d029e 0x118c0e18ab70de6 0x2b0446689330566 0x4b4418882f11f6) (w 0xdb431c81ff0bde 0x163c43040418cf2 0x175437e806d0382 0x24cc23180e10de6)) (q (w 0x1a0c0bc8639119a 0x17bc020817501da 0x1b2032c1ff025a 0x18e407081310c66) (w 0x17bc096868302f2 0x9345c6406783fe 0x30d423482fd0866 0x19c46a888b0386))) (q (q (w 0x3b4032887711da 0x5c02081750d06 0x29e40118a9d0f06 0x4b45548a6506da) (w 0x271c4c381ff0bde 0x2a1c4608aa50052 0x6411a40418016 0x2ac453c86271276)) (q (w 0x19b200cca450732 0x1e0421a87d1161e 0x19e69e84ce80cb 0x17543ab80651352) (w 0x20dc4a088cd11ee 0x17bc0968831105e 0x271c31c898703fe 0x2a1c4608359025e)))) (q (q (q (w 0x28bc00c8a450732 0x2c01486610082 0xa8426d826e80cb 0x45c14082350616) (w 0x3cc0b984cf00c2 0x7fc2f7812d1352 0x4bc54389c7130e 0x1984522839906b2)) (q (w 0x19c011800b0052 0x271c4c38ab709ca 0xe645438359025e 0xa40208a2f148a) (w 0x1b601180650016 0x162c0bb8bef19dd 0x18400281170112 0x10d40b981bf0cda))) (q (q (w 0x17bc09689a901e6 0x271c31c898703fe 0x29141ac812f150e 0x2c01486610032) (w 0x233441f88ed00ce 0x8c032806d11aa 0x29141cc8359025e 0x6653c8041145e)) (q (w 0x26a4020c0050029 0x17bc51780d514f2 0x29141ac812f130e 0x2c54380011562) (w 0x291409780190cce 0xc7c10a8d828033 0x19631c85ef025a 0x4c456486fd0829))))) (q (q (q (q (w 0x23ec46688091ae6 0x1e0c418882f16a6 0xcec21d40678492 0x11bc1b389c10e7e) (w 0x32c0648097052a 0x258c2d48367044e 0x19c0bc83df00c2 0x1944d486271562)) (q (w 0x38c1248a2f024e 0x29e40118a9d0f06 0x17bc0968a45154a 0x271c31c898703fe) (w 0x640058a870052 0x117c034857280cb 0x34f443684b112c6 0x26a40118bc10e36))) (q (q (w 0x28bc14f80d514f2 0x261c0ff85ef148a 0x1b3c00c8029138e 0x2a1c03280011562) (w 0x19436786670016 0x186c53c4019948a 0xb2c6f9851c80cb 0x7cc517802500c2)) (q (w 0x941cc84ce804b 0x1c540e482e3061e 0xa44e38da509a6 0x26a401181131562) (w 0x1d0468a8a790c36 0x6454985a506b2 0x261c005812f148a 0x9405785a0804b)))) (q (q (q (w 0x645498a7906b2 0x161c2d04025948a 0x258c14d82311a2e 0x20d40b8803700c2) (w 0x9412488b510fe 0x2a744d480f303e6 0x2ac453c80230c36 0x4b400c8a930226)) (q (w 0x2a1c5228029138e 0x1cfa00cc9870016 0x21f419f88fd007e 0x92417f887b154a) (w 0x9622f86cf025e 0x12fc014c00b0181 0x1f32033c019007f 0x81c3908d5b004a))) (q (q (w 0x26a407980190852 0xa455887810b4a 0x261c53c8023153a 0x29e42d080671526) (w 0x2a4a00cc0671526 0x6600c806700ca 0x2ba40c9810f0285 0xac01340258432)) (q (w 0x9453c40278f3e 0x55c008873a8053 0xeb2008c3590e36 0x16c02f818f0b86) (w 0xc2c2588479053a 0x8c00883a104de 0x21414082cf0016 0xf6c016812f06b2)))))) (q (q (q (q (q (w 0x6456f8a790032 0x4600b87c9148a 0x11a015c63100b1 0x22145a980599cee) (w 0x641ee8a2f1076 0x2a1c4608aa500b7 0x16bc023405f8016 0x2c345a28a2f067e)) (q (w 0xac552801900be 0x271c23f87e50e2e 0x2c54386310c72 0x14a46f7819c8057) (w 0x21dc02c405f88fe 0x1660058a870882 0x16a032c2231735 0x2c00c83dd13ba))) (q (q (w 0x20ec46c804680b7 0x28bc0a58bae80cf 0x20941ae840f00ce 0x26346128b451352) (w 0x17c55288c100b6 0x2c54380190432 0x117c0268e8080b7 0x1451a87c3155e)) (q (w 0x2a943678bc10a52 0xf74517836d00b2 0x13600c800b150e 0x1f843f187211099) (w 0x2c53c8009083a 0xb400c84790f3e 0x1343e486610013 0x271c5528059145e)))) (q (q (q (w 0x28bc032802b00b6 0x13400c8aa500b2 0xb6015805b138e 0x19b422f8d8511ed) (w 0x16a410087c3155e 0x260c51a8a2f0b16 0x14a43338821000a 0x13401686cf1782)) (q (w 0x2a1c015805b138e 0x316a002c0190016 0x9c422f871b0f36 0x2b0436783b50766) (w 0x39dc2278877154a 0xf7451789dd06da 0x29e40118a9d0032 0xae0058a87000a))) (q (q (w 0x1f40a18c9714cd 0x9610c8025037a 0x113c51780650011 0x2a740058a87154a) (w 0x6453c80250046 0x21dc22f8e40805b 0x28bc1888e770962 0x2f0433381570e76)) (q (w 0x271c01686cf0e36 0x8c54e802b004a 0x1f24008800514f2 0x640058a87002e) (w 0x28ba002ca450cc2 0x40409d8a6700ae 0xa4392818f138e 0x4840058a8714f2))))) (q (q (q (q (w 0x6456f8019010a 0x146a014c005148a 0x43c01784fb0072 0x1b3c011818b0202) (w 0x39bc41280ae8057 0x1f40398a67034e 0x1e52015c2190056 0x2a9413c86c1003e)) (q (w 0x21f43fc88fd0056 0x8c54e82491cee 0xa40908ab114f2 0xf74517813b138e) (w 0x2a1c0028019148a 0x173c437401f8016 0x21dc3e589331246 0x39dc0db86790d82))) (q (q (w 0x2a94023878106da 0x4ec4e3801f00be 0x2a1c1ee8a2f13ba 0x1452280190016) (w 0x9470c401f8052 0x2ac453c8a57004e 0x30c05a4025950e 0x20941a9841115e2)) (q (w 0x2d1432e8c2506ce 0x260c00440278432 0x1dbc1bf8aaf104a 0x4ec51786f708f2) (w 0x943e48027138e 0x2a1c0028121003e 0x291433080190016 0x10dc1ab81ce800b)))) (q (q (q (w 0x18c431c89c708fe 0xb64345883a8013 0x1b3c5e08040803f 0x271c09d801f154a) (w 0x2a1c0118a9d00c6 0x10e44ee8a2f07b6 0x29e400580190446 0x10d421284331352)) (q (w 0x165228005002e 0xa341e6800f0215 0x3e1ce87a3072a 0x3842002c03f0009) (w 0x2a4c5b586170c16 0x5e53c8019000a 0x26bc16585810d61 0x2e34000833f0482))) (q (q (w 0x22145a98429087e 0x186c4d4401f91de 0x8c54e8783003e 0x2142d2851f0752) (w 0x145498019025e 0x28bc0088017138e 0x4653c800b150e 0x7640a281c51c19)) (q (w 0xe74005800f0f3e 0x16941d4812f0022 0x3e0028a930032 0x3c52984db14f1) (w 0x44042812f14aa 0x3e0028a930032 0x1cc2008ce8b14f1 0x291200bc6171bf6))))))) (q (q (q (q (q (q (w 0xea00fcab10226 0x28bc21f8a45045e 0x2a4c00c800b150e 0x13c2814025800a) (w 0x1b6400d811d0a3a 0x2e5200dc5a50046 0x1af422f87f919f6 0xbfc52a887b10fa)) (q (w 0x6c54e80390492 0x3c074817d030e 0x26a41178a450852 0x2a4c00c800b0022) (w 0x1334059400b800a 0x12642238aa51142 0x117c3ef86bd0d9e 0x16846ad87210f9a))) (q (q (w 0x2a741248a79153a 0x10a40fa800b05ba 0x4455887810f3e 0x8bc5228349004a) (w 0x26a41a589c7001e 0x2e0028a930032 0xf3407389eb0531 0x6240c081850702)) (q (w 0x191400580731c66 0x1e7c4a382e305ca 0x8bc5228349004a 0x641a589c7001e) (w 0x2e4d480051526 0x2c6fd861714f1 0x2a4c01d80051526 0x174467400b800a)))) (q (q (q (w 0x156c062824b023a 0x385c3408dfb0ac6 0x20411680170e62 0xd2c2d2800b12c6) (w 0x2e0028a930032 0x2c1128d651a2d 0x1600c80051526 0x12005c06b14e1)) (q (w 0x17bc00140059ad6 0x1600380048007 0x8c3e6860b0079 0x356c006400f825e) (w 0x5e0d884890c2e 0x25c1af85970029 0x661168090802b 0x2e0200dc007130d))) (q (q (w 0x1c53c40259582 0x258c11f89c6804f 0xe8a014c21303fe 0x14194402b800a) (w 0xee00283a4805b 0x41a01ec005074d 0x1408a403f800a 0x11e00283788083)) (q (w 0x1762026c00516fd 0x141e7404f800a 0x166002847480af 0x124202dc0050919) (w 0x1404e405d800a 0x19e00283d880cb 0x86a034c005095d 0x14010406b800a))))) (q (q (q (q (w 0x1b600284ee8043 0x1702038c0050a19 0x142e64073800a 0x126002804880ef) (w 0x14a03dc00507d5 0x141cd4053800a 0x1fe002825a80fb 0x72040c0050661)) (q (w 0x14009401d800a 0x16002825c8027 0x8c33f800b05b9 0x1c22a400b800e) (w 0x20e0038a928047 0xba042c0071489 0xf201fc03f0082 0x1cc017804100fe))) (q (q (w 0xbe27a802e8083 0x2c015805b04d5 0x12ac0e48dea8057 0x2bca02dc00b009e) (w 0x14c4c3404d809a 0x1543524073948a 0x1260248001000e 0x9c0038045150d)) (q (w 0x1140038648808b 0x2a4c3e4800e808b 0x9c00380450fde 0x1162728850801f) (w 0x2ad2007c211001d 0x10404080750026 0x1f41ac812f003a 0x9c0078007148a)))) (q (q (q (w 0x19cc68185a0801f 0x3e108800e8027 0xca00ec04d004d 0x3c13c83af1026) (w 0x2143f78082804f 0x1ca019c01d0092 0x35ac019848f000e 0x1cfc03c85888067)) (q (w 0x37402c87150a0e 0x356c39087cd158e 0x169402980190696 0x182c30b800d0c96) (w 0x6630c800b001e 0x1f3400c86cf0009 0x186c30b800d0c32 0x2c00780330c16))) (q (q (w 0x1c5c22f804a800b 0x146b5801a801b 0x2fdc0274005803a 0x1aa00cc23f043a) (w 0x14ba00dc00f0016 0x76002801b1ad6 0x89c1b380150609 0x4f40bc896300c2)) (q (w 0x3c03d80290266 0x9c40228aa4802b 0x1274220853f0053 0x271c00a882f119a) (w 0x35ac03d80630012 0x1b3c0ab4009801e 0x110447c40158016 0x91400a8aa51ae6)))))) (q (q (q (q (q (w 0x1dfc3e482f10dfe 0x56005800f153a 0x15a42c886c11221 0x19b43ad8dc10836) (w 0x234c479853f0baa 0xc4442888911f6 0x10c5548639002a 0xd9c00281330b8e)) (q (w 0x2a743bf88cb12c6 0x271a00ac00b001e 0x22ec3f980150032 0xbdc22b894b1166) (w 0x3ac47280610b52 0x1a0c0ba817912c6 0x824099813d117e 0x35ac52280091352))) (q (q (w 0x2ada004c00f000a 0x18e402884410052 0x79a00ac00f119a 0x19e401382f30dfe) (w 0x271c02f8aa50d82 0x4558877f002a 0x20bc47d8ac11266 0x7452280091062)) (q (w 0x171c04c80430266 0x2a7455480050036 0x28bc005800f1ad6 0x1400d80031ad6) (w 0x60038577000e 0x1fbc6b580111561 0x2ff2001c001000e 0xfc0f1802b00e2)))) (q (q (q (w 0x15c03b80670042 0x11c6b58a45005a 0xc2bb4009801e 0x5b400080070012) (w 0x3442394001800a 0x245c0cb88108007 0x18ec2e4871903ae 0x24144228cff023e)) (q (w 0x1b0466b88871112 0xd141a08419154a 0x4cc54e8aa9067e 0x46005800f08ca) (w 0x1b3c195803f00b9 0x335c1b58aa5006a 0x126444f8ac107ee 0x271c11984650022))) (q (q (w 0x10bc04881f10b4a 0x5b424786211562 0x460078d6b1352 0x283c0368069005d) (w 0x7840f281df158e 0x193c2d08d5b0e42 0x1f7a00ac0911ad6 0x356c390805d0ed2)) (q (w 0x185c0328dfb0b42 0x32c41aa40199ad6 0xfc0fe806f105e 0x44232801901d2) (w 0x188400a89c70466 0x186c0018007145e 0x35ac04889dd06d2 0x4068800502da))))) (q (q (q (w 0xf2001c00f091e 0x128c252873f061e 0x356c390805b156a 0x16946b586170b42) (w 0x3466b40118122 0xdc4178ac1004a 0x1b0413c801101d2 0x8e41188aa512c6)) (q (w 0x7c52281330f92 0x1c5178a9d15da 0x1a9c6b5809113ba 0x34433080050006) (w 0xe005800f0002 0x1cfc18783110075 0x251c2d0835f0e42 0x68c02386171bf6))) (q (w 0x2c01c400d8b4a 0x3401f806f0026 0x186c00b8233000e 0x68c002816d0122) (w 0x624780010006 0xc00080070011 0x11800502da 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h36 h42 h56 h64 h81 h100 h108 h110 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728368 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z786,Z4034,Z786,Z786⟩,Z1446,(R u110 (R u101 Z2310 101) 110)⟩,⟨⟨(R u100 Z185 100),Z3570,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z959,Z4126,Z959,Z959⟩,Z1591,Z2560⟩,⟨⟨Z489,Z3784,Z489,Z489⟩,(R u21 Z1086 21),Z1811,Z2772⟩,⟨⟨Z596,Z3933,Z596,Z596⟩,(R u121 Z1277 121),(R u101 Z1996 101),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3390,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z813,(R Z4054 u42 42),Z813,Z813⟩,Z1503,(R u110 Z2371 110)⟩,⟨⟨Z305,Z3615,Z305,Z305⟩,⟨Z990,Z4148,Z990,Z990⟩,Z1637,Z2604⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,(R u21 Z1140 21),(R u37 Z1873 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R Z644 u5 5),Z3953,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1337 u122 122),(R u100 Z2050 100),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,Z4073,Z883,Z883⟩,Z1533,Z2409⟩,⟨⟨Z396,Z3665,Z396,Z396⟩,Z1030,(R u37 (R u1 Z1677 1) 37),Z2651⟩,⟨⟨Z538,Z3874,Z538,Z538⟩,Z1187,(R u101 Z1898 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u110 Z707 110),Z3973,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1375,Z2112,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,⟨Z926,Z4093,Z926,Z926⟩,Z1554,Z2435⟩,⟨⟨(R u65 Z447 65),Z3750,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1758,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z558,Z3913,Z558,Z558⟩,Z1225,(R u110 (R u101 Z1939 101) 110),(R u57 Z2929 57)⟩,⟨⟨Z756,Z4011,Z756,Z756⟩,Z1428,(R Z2217 u108 108),(R (R u127 Z3259 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z790,(R Z4039 u42 42),Z790,Z790⟩,(R u21 Z1462 21),(R u101 Z2320 101)⟩,⟨⟨Z247,Z3578,Z247,Z247⟩,⟨Z969,Z4131,Z969,Z969⟩,(R u127 Z1598 127),Z2566⟩,⟨⟨Z497,Z3792,Z497,Z497⟩,(R u85 Z1106 85),(R u100 Z1848 100),(R u120 Z2792 120)⟩,⟨⟨Z608,Z3938,Z608,Z608⟩,Z1305,Z2009,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z819,Z4058,Z819,Z819⟩,Z1512,(R u110 Z2375 110)⟩,⟨⟨(R Z326 u5 5),Z3632,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1011 u28 28),Z4156,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1644,Z2617⟩,⟨⟨Z517,Z3841,Z517,Z517⟩,(R u85 Z1156 85),(R u37 Z1879 37),(R u127 Z2850 127)⟩,⟨⟨(R Z666 u69 69),Z3958,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1341,(R u120 (R u100 Z2056 100) 120),(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z898,(R Z4081 u42 42),Z898,Z898⟩,Z1539,Z2415⟩,⟨⟨Z404,Z3690,Z404,Z404⟩,Z1037,(R u101 (R u65 Z1703 65) 101),(R u100 Z2676 100)⟩,⟨⟨Z543,Z3888,Z543,Z543⟩,Z1199,(R u37 Z1906 37),(R u57 Z2917 57)⟩,⟨⟨Z718,Z3979,Z718,Z718⟩,Z1389,Z2175,Z3158⟩⟩,⟨⟨⟨Z158,Z3525,Z158,Z158⟩,⟨(R Z930 u81 81),Z4099,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1570,(R u64 Z2452 64)⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,(R u85 Z1066 85),Z1784,Z2700⟩,⟨⟨Z563,Z3919,Z563,Z563⟩,Z1229,(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨⟨Z771,Z4019,Z771,Z771⟩,Z1432,(R Z2221 u108 108),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3347,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z794,Z4043,Z794,Z794⟩,(R u85 Z1481 85),(R u110 Z2361 110)⟩,⟨⟨Z265,Z3601,Z265,Z265⟩,⟨Z979,Z4136,Z979,Z979⟩,(R u64 Z1610 64),Z2583⟩,⟨⟨Z501,Z3816,Z501,Z501⟩,(R u85 Z1111 85),(R u100 Z1857 100),Z2797⟩,⟨⟨(R Z616 u108 108),Z3944,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1312 u28 28),(R (R Z2034 u36 36) u56 56),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3433,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z823,Z4063,Z823,Z823⟩,Z1517,Z2382⟩,⟨⟨(R Z347 u69 69),Z3639,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1016,Z4165,Z1016,Z1016⟩,(R Z1654 u128 128),Z2639⟩,⟨⟨Z521,Z3860,Z521,Z521⟩,(R u85 Z1166 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2891 120)⟩,⟨⟨Z671,Z3964,Z671,Z671⟩,(R Z1363 u28 28),(R u57 Z2080 57),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z904,Z4085,Z904,Z904⟩,Z1543,(R u127 Z2420 127)⟩,⟨⟨(R u1 Z415 1),Z3721,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1041,(R (R Z1734 u36 36) u42 42),(R u120 Z2680 120)⟩,⟨⟨Z547,Z3897,Z547,Z547⟩,Z1216,(R u37 Z1915 37),(R u57 Z2921 57)⟩,⟨⟨Z742,Z3987,Z742,Z742⟩,Z1393,Z2191,(R Z3183 u46 46)⟩⟩,⟨⟨⟨Z175,Z3547,Z175,Z175⟩,⟨Z936,(R Z4116 u42 42),Z936,Z936⟩,Z1582,(R u110 Z2465 110)⟩,⟨⟨Z470,Z3760,Z470,Z470⟩,Z1076,(R u100 Z1796 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z586 u28 28),Z3924,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u57 Z1245 57),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,Z1436,Z2233,(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3382,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z4048,Z809,Z809⟩,(R u85 Z1490 85),(R u110 Z2367 110)⟩,⟨⟨Z292,Z3610,Z292,Z292⟩,⟨(R Z985 u81 81),Z4142,(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z1627 u28 28),(R Z2591 u122 122)⟩,⟨⟨Z507,Z3821,Z507,Z507⟩,(R u21 Z1130 21),(R u100 Z1867 100),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z622,Z3948,Z622,Z622⟩,Z1322,(R u120 Z2045 120),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3445,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4069,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1527,Z2389⟩,⟨⟨Z353,Z3647,Z353,Z353⟩,Z1026,(R Z1658 u128 128),Z2645⟩,⟨⟨Z529,Z3864,Z529,Z529⟩,(R u85 Z1170 85),(R u101 Z1892 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z693 u46 46),Z3968,(R Z693 u46 46),(R Z693 u46 46)⟩,Z1367,(R u121 Z2100 121),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,Z4089,Z922,Z922⟩,Z1547,Z2426⟩,⟨⟨(R u65 Z440 65),Z3733,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1048 21),(R u100 Z1752 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z554,(R Z3907 u42 42),Z554,Z554⟩,(R u120 Z1221 120),(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨⟨Z748,Z3999,Z748,Z748⟩,Z1424,Z2195,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3564,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z945,(R Z4121 u42 42),Z945,Z945⟩,(R u127 Z1586 127),(R u57 Z2490 57)⟩,⟨⟨(R Z481 u42 42),Z3775,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1080 21),(R u100 Z1800 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z590 u28 28),(R Z3929 u42 42),(R Z590 u28 28),(R Z590 u28 28)⟩,(R u121 Z1265 121),(R u101 Z1985 101),(R u57 Z2947 57)⟩,⟨⟨Z781,Z4028,Z781,Z781⟩,Z1440,(R u37 Z2291 37),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3324,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z787,Z4035,Z787,Z787⟩,Z1447,(R u110 (R u101 Z2311 101) 110)⟩,⟨⟨(R u100 Z186 100),Z3572,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z962,Z4127,Z962,Z962⟩,(R u127 Z1592 127),Z2562⟩,⟨⟨Z491,Z3786,Z491,Z491⟩,Z1102,Z1817,(R Z2777 u56 56)⟩,⟨⟨Z597,Z3934,Z597,Z597⟩,(R u121 Z1280 121),(R u101 Z1997 101),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z815,Z4055,Z815,Z815⟩,Z1506,(R u110 Z2372 110)⟩,⟨⟨Z308,Z3616,Z308,Z308⟩,⟨Z992,Z4149,Z992,Z992⟩,Z1638,Z2610⟩,⟨⟨Z513,Z3833,Z513,Z513⟩,(R u21 Z1142 21),(R u37 Z1874 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z645,Z3954,Z645,Z645⟩,(R Z1338 u122 122),(R u120 Z2051 120),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z894,Z4074,Z894,Z894⟩,Z1536,(R u127 Z2411 127)⟩,⟨⟨Z400,Z3668,Z400,Z400⟩,Z1031,(R u37 (R u1 Z1678 1) 37),Z2656⟩,⟨⟨Z539,Z3875,Z539,Z539⟩,Z1188,(R u101 Z1901 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u110 Z710 110),Z3974,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1379,(R u110 Z2161 110),(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨Z147,Z3521,Z147,Z147⟩,⟨Z927,Z4094,Z927,Z927⟩,Z1558,(R u64 Z2441 64)⟩,⟨⟨(R u65 Z449 65),Z3752,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1060 85),Z1763,(R u120 Z2691 120)⟩,⟨⟨Z559,Z3915,Z559,Z559⟩,(R u120 Z1226 120),(R u110 (R u101 Z1940 101) 110),(R u121 Z2935 121)⟩,⟨⟨Z757,Z4013,Z757,Z757⟩,Z1429,(R Z2218 u108 108),(R (R u127 Z3260 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,Z4040,Z791,Z791⟩,Z1470,(R u110 Z2356 110)⟩,⟨⟨Z258,Z3579,Z258,Z258⟩,⟨Z970,Z4133,Z970,Z970⟩,(R u127 Z1599 127),Z2567⟩,⟨⟨Z498,Z3810,Z498,Z498⟩,(R u85 Z1107 85),(R u100 Z1851 100),(R u120 Z2793 120)⟩,⟨⟨(R Z613 u108 108),Z3940,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1309 u28 28),Z2011,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z820,Z4059,Z820,Z820⟩,Z1513,(R u110 Z2377 110)⟩,⟨⟨Z331,Z3633,Z331,Z331⟩,⟨(R Z1013 u28 28),Z4157,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1646,Z2618⟩,⟨⟨Z518,Z3854,Z518,Z518⟩,(R u85 Z1157 85),(R u37 Z1880 37),(R u120 Z2886 120)⟩,⟨⟨(R Z668 u69 69),Z3959,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1352,(R u120 Z2057 120),(R Z3076 u28 28)⟩⟩,⟨⟨⟨Z113,Z3489,Z113,Z113⟩,⟨Z899,(R Z4082 u42 42),Z899,Z899⟩,Z1540,(R u127 Z2416 127)⟩,⟨⟨Z405,Z3691,Z405,Z405⟩,Z1038,(R u101 (R u65 Z1704 65) 101),Z2677⟩,⟨⟨Z544,Z3891,Z544,Z544⟩,(R Z1206 u56 56),(R u37 Z1908 37),(R u57 Z2918 57)⟩,⟨⟨Z724,Z3981,Z724,Z724⟩,Z1390,Z2179,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3528,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z932 u81 81),Z4100,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1575 u63 63),(R u64 Z2454 64)⟩,⟨⟨Z460,Z3757,Z460,Z460⟩,(R u85 Z1068 85),Z1785,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z564,Z3920,Z564,Z564⟩,Z1235,(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨⟨Z772,Z4020,Z772,Z772⟩,Z1433,Z2222,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z795,Z4044,Z795,Z795⟩,(R u85 Z1482 85),(R u110 Z2362 110)⟩,⟨⟨(R Z270 u5 5),Z3606,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z980,Z4138,Z980,Z980⟩,(R u64 Z1615 64),Z2586⟩,⟨⟨Z504,Z3817,Z504,Z504⟩,(R u85 Z1112 85),(R u100 Z1860 100),Z2798⟩,⟨⟨(R Z617 u108 108),Z3945,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1313,(R u100 Z2042 100),(R u127 (R u121 Z3026 121) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z824,Z4065,Z824,Z824⟩,Z1518,Z2383⟩,⟨⟨(R Z348 u69 69),Z3641,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1018,(R Z1655 u128 128),Z2641⟩,⟨⟨Z522,Z3861,Z522,Z522⟩,(R u85 Z1167 85),(R u101 Z1889 101),(R u120 Z2892 120)⟩,⟨⟨Z677,Z3965,Z677,Z677⟩,(R Z1364 u28 28),(R u57 Z2083 57),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z906,Z4086,Z906,Z906⟩,Z1544,Z2421⟩,⟨⟨(R u1 Z417 1),Z3722,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1044 21),(R u100 Z1749 100),(R u100 Z2681 100)⟩,⟨⟨Z548,Z3898,Z548,Z548⟩,(R u120 Z1217 120),(R u101 Z1932 101),(R u57 Z2922 57)⟩,⟨⟨Z745,Z3990,Z745,Z745⟩,Z1421,Z2192,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3548,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z941,(R Z4117 u42 42),Z941,Z941⟩,(R u127 Z1583 127),(R u110 Z2476 110)⟩,⟨⟨Z471,Z3762,Z471,Z471⟩,(R u21 Z1077 21),(R u100 Z1797 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z587,Z3925,Z587,Z587⟩,(R u57 Z1248 57),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨⟨Z778,Z4025,Z778,Z778⟩,Z1437,Z2242,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3385,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,Z4050,Z810,Z810⟩,(R u85 Z1493 85),(R u110 Z2368 110)⟩,⟨⟨(R Z295 u69 69),Z3611,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z986 u81 81),Z4143,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1633,(R Z2592 u122 122)⟩,⟨⟨Z508,Z3822,Z508,Z508⟩,(R u21 Z1131 21),(R (R u100 Z1868 100) u108 108),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z631,(R Z3950 u42 42),Z631,Z631⟩,Z1325,(R u120 Z2047 120),(R u127 (R u121 Z3036 121) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4070,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1529,Z2391⟩,⟨⟨Z363,Z3651,Z363,Z363⟩,Z1027,Z1659,Z2646⟩,⟨⟨Z531,Z3866,Z531,Z531⟩,(R u85 Z1171 85),(R u101 Z1894 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z694 u46 46),(R Z3970 u42 42),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1370,(R u121 Z2102 121),(R Z3129 u63 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3514,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z923,Z4090,Z923,Z923⟩,Z1550,(R u127 Z2427 127)⟩,⟨⟨(R u65 Z441 65),Z3735,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1049 21),(R u100 Z1753 100),(R u120 Z2686 120)⟩,⟨⟨Z555,Z3908,Z555,Z555⟩,Z1222,(R u110 (R u101 Z1936 101) 110),(R u57 Z2926 57)⟩,⟨⟨Z749,Z4001,Z749,Z749⟩,Z1425,Z2196,(R u127 Z3256 127)⟩⟩,⟨⟨⟨Z181,Z3566,Z181,Z181⟩,⟨Z946,(R Z4122 u42 42),Z946,Z946⟩,Z1587,(R u121 Z2516 121)⟩,⟨⟨(R Z484 u42 42),Z3776,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1081 21),(R u100 Z1801 100),Z2753⟩,⟨⟨(R Z591 u28 28),Z3930,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u121 Z1268 121),(R u101 Z1986 101),(R u57 Z2948 57)⟩,⟨⟨Z782,Z4029,Z782,Z782⟩,Z1443,(R Z2299 u46 46),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,Z4036,Z788,Z788⟩,(R u21 Z1449 21),(R u101 Z2316 101)⟩,⟨⟨(R u100 Z187 100),Z3574,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z967,Z4128,Z967,Z967⟩,(R u127 Z1595 127),Z2563⟩,⟨⟨Z492,Z3789,Z492,Z492⟩,(R u85 Z1103 85),(R u100 Z1845 100),(R u120 Z2790 120)⟩,⟨⟨Z602,Z3935,Z602,Z602⟩,(R Z1282 u81 81),(R u101 Z1998 101),Z2999⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z816,Z4056,Z816,Z816⟩,Z1507,(R u110 Z2373 110)⟩,⟨⟨Z318,Z3619,Z318,Z318⟩,⟨Z995,Z4151,Z995,Z995⟩,Z1640,Z2615⟩,⟨⟨Z515,Z3835,Z515,Z515⟩,(R u21 Z1144 21),(R u37 Z1875 37),(R u120 Z2842 120)⟩,⟨⟨Z647,Z3955,Z647,Z647⟩,(R Z1339 u122 122),(R u120 (R u100 Z2054 100) 120),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z896,Z4076,Z896,Z896⟩,Z1537,Z2413⟩,⟨⟨Z401,Z3670,Z401,Z401⟩,Z1035,(R u101 (R u65 Z1692 65) 101),Z2662⟩,⟨⟨Z541,Z3881,Z541,Z541⟩,Z1193,(R u101 (R Z1904 u69 69) 101),(R u57 Z2914 57)⟩,⟨⟨Z711,Z3976,Z711,Z711⟩,Z1384,(R (R Z2167 u108 108) u122 122),(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨Z149,Z3522,Z149,Z149⟩,⟨Z928,Z4097,Z928,Z928⟩,Z1559,(R u64 Z2443 64)⟩,⟨⟨(R u65 Z450 65),Z3753,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1062 85),Z1765,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z560,Z3916,Z560,Z560⟩,(R u120 Z1227 120),(R u101 Z1941 101),(R u121 Z2936 121)⟩,⟨⟨Z758,Z4017,Z758,Z758⟩,Z1430,(R Z2219 u108 108),(R (R u127 Z3261 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z792,Z4041,Z792,Z792⟩,(R u85 Z1475 85),(R u110 Z2358 110)⟩,⟨⟨Z261,Z3589,Z261,Z261⟩,⟨Z971,Z4134,Z971,Z971⟩,Z1600,Z2579⟩,⟨⟨Z499,Z3811,Z499,Z499⟩,(R u85 Z1108 85),(R u100 Z1854 100),(R u120 Z2794 120)⟩,⟨⟨(R Z614 u108 108),Z3941,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1310 u28 28),Z2020,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z821,Z4060,Z821,Z821⟩,Z1514,(R u110 Z2379 110)⟩,⟨⟨Z332,Z3635,Z332,Z332⟩,⟨(R Z1014 u28 28),Z4158,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1649,Z2619⟩,⟨⟨Z519,Z3858,Z519,Z519⟩,(R u85 Z1158 85),(R u37 Z1882 37),(R u120 Z2888 120)⟩,⟨⟨(R Z669 u69 69),Z3961,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1358,Z2064,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z901,Z4083,Z901,Z901⟩,Z1541,Z2417⟩,⟨⟨(R u1 Z408 1),Z3716,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1039,Z1712,(R u120 Z2678 120)⟩,⟨⟨Z545,Z3892,Z545,Z545⟩,Z1213,(R u37 Z1909 37),(R u57 Z2919 57)⟩,⟨⟨Z735,Z3983,Z735,Z735⟩,Z1391,Z2181,(R u64 Z3162 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3545,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z933 u81 81),(R Z4114 u42 42),(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1577 u63 63),(R Z2457 u46 46)⟩,⟨⟨Z462,Z3758,Z462,Z462⟩,(R u85 Z1073 85),(R Z1787 u36 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z565,Z3922,Z565,Z565⟩,(R u57 Z1239 57),(R u37 Z1962 37),(R u121 Z2940 121)⟩,⟨⟨Z775,Z4021,Z775,Z775⟩,Z1434,Z2229,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3372,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z796,Z4045,Z796,Z796⟩,(R u85 Z1487 85),(R u110 Z2365 110)⟩,⟨⟨Z284,Z3608,Z284,Z284⟩,⟨Z982,Z4139,Z982,Z982⟩,(R u64 Z1621 64),(R Z2588 u122 122)⟩,⟨⟨Z505,Z3818,Z505,Z505⟩,Z1128,(R (R u100 Z1865 100) u108 108),Z2804⟩,⟨⟨Z619,Z3946,Z619,Z619⟩,(R Z1314 u28 28),(R u120 (R u100 Z2043 100) 120),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z825,Z4066,Z825,Z825⟩,Z1519,Z2386⟩,⟨⟨(R Z349 u69 69),Z3642,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1019,(R Z1656 u128 128),Z2642⟩,⟨⟨Z524,Z3862,Z524,Z524⟩,(R u85 Z1168 85),(R u101 Z1890 101),(R u120 Z2898 120)⟩,⟨⟨Z688,Z3966,Z688,Z688⟩,(R Z1365 u28 28),(R u121 Z2093 121),Z3105⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3508,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z920,Z4087,Z920,Z920⟩,Z1545,(R u127 Z2424 127)⟩,⟨⟨(R u65 Z434 65),Z3724,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1045 21),(R u100 Z1750 100),(R u100 Z2683 100)⟩,⟨⟨Z550,Z3902,Z550,Z550⟩,(R u120 Z1218 120),(R u110 (R u101 Z1933 101) 110),(R u57 Z2923 57)⟩,⟨⟨Z746,(R Z3995 u42 42),Z746,Z746⟩,Z1422,Z2193,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3551,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z943,(R Z4118 u42 42),Z943,Z943⟩,Z1584,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z473,Z3763,Z473,Z473⟩,(R u21 Z1078 21),(R u100 Z1798 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z588 u28 28),Z3926,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u57 Z1251 57),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨⟨Z779,Z4026,Z779,Z779⟩,Z1438,(R (R Z2245 u36 36) u42 42),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3386,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z4051,Z811,Z811⟩,Z1496,(R u110 Z2369 110)⟩,⟨⟨(R Z298 u69 69),Z3613,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z988 u81 81),Z4145,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1634,(R Z2593 u122 122)⟩,⟨⟨Z510,Z3823,Z510,Z510⟩,(R u21 Z1132 21),(R (R u100 Z1869 100) u108 108),(R u120 Z2838 120)⟩,⟨⟨Z634,Z3951,Z634,Z634⟩,Z1328,(R u100 Z2048 100),(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨⟨Z88,Z3456,Z88,Z88⟩,⟨(R u21 (R u1 Z847 1) 21),Z4071,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1530,Z2395⟩,⟨⟨Z375,Z3661,Z375,Z375⟩,Z1028,(R u37 (R u1 Z1666 1) 37),Z2647⟩,⟨⟨Z532,Z3867,Z532,Z532⟩,Z1180,(R u101 Z1895 101),(R u120 Z2908 120)⟩,⟨⟨(R Z695 u46 46),Z3971,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1372,(R u121 Z2106 121),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3515,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,Z4091,Z924,Z924⟩,Z1551,(R u127 Z2428 127)⟩,⟨⟨(R u65 Z443 65),Z3739,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1050 21),(R u100 Z1754 100),(R u100 Z2687 100)⟩,⟨⟨Z556,Z3909,Z556,Z556⟩,(R u120 Z1223 120),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨Z751,Z4003,Z751,Z751⟩,Z1426,Z2209,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3568,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z954,Z4124,Z954,Z954⟩,(R u127 Z1588 127),(R Z2537 u81 81)⟩,⟨⟨Z486,Z3780,Z486,Z486⟩,(R u21 Z1083 21),Z1808,Z2770⟩,⟨⟨Z592,Z3931,Z592,Z592⟩,(R u121 Z1271 121),(R u101 Z1987 101),(R u57 Z2950 57)⟩,⟨⟨Z783,Z4031,Z783,Z783⟩,Z1444,(R u110 (R u101 Z2304 101) 110),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z789,Z4037,Z789,Z789⟩,(R u21 Z1461 21),(R u101 Z2317 101)⟩,⟨⟨Z188,Z3577,Z188,Z188⟩,⟨Z968,Z4130,Z968,Z968⟩,(R u127 Z1597 127),Z2565⟩,⟨⟨Z495,Z3791,Z495,Z495⟩,(R u85 Z1104 85),(R u100 Z1847 100),(R u120 Z2791 120)⟩,⟨⟨Z603,Z3937,Z603,Z603⟩,Z1288,(R u101 Z1999 101),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z817,Z4057,Z817,Z817⟩,Z1511,(R u110 Z2374 110)⟩,⟨⟨(R Z323 u5 5),Z3620,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1001,Z4152,Z1001,Z1001⟩,Z1643,Z2616⟩,⟨⟨Z516,Z3840,Z516,Z516⟩,(R u21 Z1145 21),(R u37 Z1878 37),(R u127 Z2849 127)⟩,⟨⟨Z656,Z3956,Z656,Z656⟩,(R Z1340 u122 122),(R u100 Z2055 100),Z3052⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z897,Z4077,Z897,Z897⟩,Z1538,(R u127 Z2414 127)⟩,⟨⟨Z402,Z3689,Z402,Z402⟩,Z1036,(R u101 (R u65 Z1698 65) 101),(R u120 Z2674 120)⟩,⟨⟨Z542,Z3887,Z542,Z542⟩,Z1194,Z1905,(R u57 Z2916 57)⟩,⟨⟨(R u110 Z716 110),Z3978,(R u110 Z716 110),(R u110 Z716 110)⟩,Z1388,Z2170,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z155,Z3524,Z155,Z155⟩,⟨Z929,Z4098,Z929,Z929⟩,Z1565,(R u64 Z2445 64)⟩,⟨⟨Z455,Z3754,Z455,Z455⟩,(R u85 Z1064 85),Z1782,(R u100 Z2693 100)⟩,⟨⟨Z561,Z3918,Z561,Z561⟩,(R u120 Z1228 120),Z1958,(R u121 Z2937 121)⟩,⟨⟨Z763,Z4018,Z763,Z763⟩,Z1431,(R Z2220 u108 108),(R (R u127 Z3262 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,Z4042,Z793,Z793⟩,(R u85 Z1478 85),(R u110 Z2359 110)⟩,⟨⟨Z262,Z3593,Z262,Z262⟩,⟨Z972,Z4135,Z972,Z972⟩,Z1606,Z2580⟩,⟨⟨Z500,Z3813,Z500,Z500⟩,(R u85 Z1109 85),(R u100 Z1856 100),(R u120 Z2795 120)⟩,⟨⟨(R Z615 u108 108),Z3943,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1311 u28 28),Z2026,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z822,Z4062,Z822,Z822⟩,Z1516,(R u110 Z2380 110)⟩,⟨⟨Z334,Z3637,Z334,Z334⟩,⟨(R Z1015 u28 28),Z4159,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1653,Z2620⟩,⟨⟨Z520,Z3859,Z520,Z520⟩,(R u85 Z1159 85),(R u37 Z1885 37),(R u120 Z2889 120)⟩,⟨⟨(R Z670 u69 69),Z3963,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1362 u28 28),(R u57 Z2076 57),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z903,Z4084,Z903,Z903⟩,Z1542,(R u127 Z2418 127)⟩,⟨⟨(R u1 Z411 1),Z3718,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1040,Z1731,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z546,Z3896,Z546,Z546⟩,(R u120 Z1215 120),(R u37 Z1911 37),(R u57 Z2920 57)⟩,⟨⟨Z736,Z3985,Z736,Z736⟩,Z1392,Z2185,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3546,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z934 u81 81),(R Z4115 u42 42),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1580,(R u110 Z2463 110)⟩,⟨⟨Z465,Z3759,Z465,Z465⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z1788 u36 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z567,Z3923,Z567,Z567⟩,(R u57 Z1242 57),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨Z776,(R Z4023 u42 42),Z776,Z776⟩,Z1435,Z2230,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z806,Z4047,Z806,Z806⟩,(R u85 Z1488 85),(R u110 Z2366 110)⟩,⟨⟨Z287,Z3609,Z287,Z287⟩,⟨(R Z983 u81 81),Z4141,(R Z983 u81 81),(R Z983 u81 81)⟩,(R u64 Z1622 64),(R Z2589 u122 122)⟩,⟨⟨Z506,Z3820,Z506,Z506⟩,Z1129,(R (R u100 Z1866 100) u108 108),Z2806⟩,⟨⟨Z621,Z3947,Z621,Z621⟩,Z1319,(R u100 Z2044 100),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z827,(R Z4068 u42 42),Z827,Z827⟩,Z1522,Z2387⟩,⟨⟨(R Z352 u69 69),Z3644,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1020,(R Z1657 u128 128),Z2644⟩,⟨⟨Z528,Z3863,Z528,Z528⟩,(R u85 Z1169 85),(R u101 Z1891 101),(R u120 Z2901 120)⟩,⟨⟨Z692,Z3967,Z692,Z692⟩,(R Z1366 u28 28),(R u121 Z2096 121),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3509,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z921,Z4088,Z921,Z921⟩,Z1546,(R u127 Z2425 127)⟩,⟨⟨(R u65 Z437 65),Z3725,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1046 21),(R u100 Z1751 100),(R u120 Z2684 120)⟩,⟨⟨Z551,Z3905,Z551,Z551⟩,Z1219,(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨Z747,Z3997,Z747,Z747⟩,Z1423,Z2194,(R u127 Z3251 127)⟩⟩,⟨⟨⟨Z179,Z3563,Z179,Z179⟩,⟨Z944,(R Z4119 u42 42),Z944,Z944⟩,Z1585,Z2488⟩,⟨⟨Z476,Z3764,Z476,Z476⟩,(R u21 Z1079 21),(R u100 Z1799 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z589 u28 28),Z3927,(R Z589 u28 28),(R Z589 u28 28)⟩,(R u57 Z1254 57),(R u37 Z1973 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z780,Z4027,Z780,Z780⟩,Z1439,(R u37 Z2290 37),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z812,Z4052,Z812,Z812⟩,Z1500,(R u110 Z2370 110)⟩,⟨⟨Z300,Z3614,Z300,Z300⟩,⟨Z989,Z4146,Z989,Z989⟩,Z1635,Z2594⟩,⟨⟨Z511,Z3825,Z511,Z511⟩,(R u21 Z1133 21),(R (R u100 Z1870 100) u108 108),(R u120 Z2839 120)⟩,⟨⟨(R Z643 u5 5),Z3952,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1336 u122 122),(R u120 (R u100 Z2049 100) 120),(R u127 (R u121 Z3038 121) 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4072,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1532,(R Z2408 u63 63)⟩,⟨⟨Z378,Z3663,Z378,Z378⟩,Z1029,(R u37 (R u1 Z1672 1) 37),Z2649⟩,⟨⟨Z534,Z3868,Z534,Z534⟩,Z1182,(R u101 Z1896 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z697 u46 46),Z3972,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1373,(R u121 Z2109 121),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z925,Z4092,Z925,Z925⟩,Z1553,Z2430⟩,⟨⟨(R u65 Z446 65),Z3741,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1052 21),Z1755,(R u100 Z2689 100)⟩,⟨⟨Z557,Z3911,Z557,Z557⟩,(R u120 Z1224 120),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z753,Z4006,Z753,Z753⟩,Z1427,Z2214,(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3569,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z956,Z4125,Z956,Z956⟩,(R u127 Z1589 127),Z2541⟩,⟨⟨Z488,Z3783,Z488,Z488⟩,(R u21 Z1085 21),Z1809,Z2771⟩,⟨⟨Z594,Z3932,Z594,Z594⟩,(R u121 Z1274 121),(R u101 Z1995 101),(R u57 Z2951 57)⟩,⟨⟨Z784,Z4032,Z784,Z784⟩,Z1445,(R u110 (R u101 Z2307 101) 110),Z3322⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
