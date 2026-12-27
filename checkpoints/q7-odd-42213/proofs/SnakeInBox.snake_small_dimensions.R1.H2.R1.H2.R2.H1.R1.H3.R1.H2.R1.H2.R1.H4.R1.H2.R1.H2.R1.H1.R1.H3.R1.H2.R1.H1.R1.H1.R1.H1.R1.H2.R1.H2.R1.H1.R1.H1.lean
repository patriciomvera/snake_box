import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s801070 : Store4 := (node (node (node (node (node (lf 155653) (lf 12953559213) (lf 140754267504860) (lf 155653)) (node (lf 83417800140907063963435012) (lf 8560262142083443769480) (lf 3391797) (lf 83417800140907063963435012)) (node (lf 106113677893785) (lf 6510321741) (lf 3408249) (lf 106113677893785)) (node (lf 11879702695) (lf 9076870067985174806694) (lf 126455917625396) (lf 11879702695))) (node (node (lf 2617434119) (lf 17114341567) (lf 70927023808609) (lf 2617434119)) (node (lf 1253401) (lf 8707854109071898083468) (lf 3457353) (lf 1253401)) (node (lf 125905424130181) (lf 69825498701855) (lf 125353990062096) (lf 125905424130181)) (node (lf 106114751766697) (lf 136904835899561) (lf 139651399532616) (lf 106114751766697))) (node (node (lf 92919001325701) (lf 1153027620231151792) (lf 3227907) (lf 92919001325701)) (node (lf 120409073885339) (lf 123709085573265) (lf 3424599) (lf 120409073885339)) (node (lf 15503515783) (lf 106390194929471083827036192) (lf 86871887822876) (lf 15503515783)) (node (lf 103366241058964) (lf 1007715) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 3422740499) (lf 6912811079) (lf 3375385) (lf 3422740499)) (node (lf 999903581619609742) (lf 8120967257) (lf 3375461) (lf 999903581619609742)) (node (lf 1417261) (lf 13134550210374361710628) (lf 125354929586206) (lf 1417261)) (node (lf 12819341499) (lf 17114783975) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 9798992004) (lf 12684992669) (lf 140753327849660) (lf 9798992004)) (node (lf 86321931657349) (lf 1794253) (lf 3375425) (lf 86321931657349)) (node (lf 106113677861009) (lf 15101305051) (lf 3187075) (lf 106113677861009)) (node (lf 11745419407) (lf 66527500755017) (lf 109964048269376) (lf 11745419407))) (node (node (lf 13356032135) (lf 17114325179) (lf 17249067257) (lf 13356032135)) (node (lf 119307817394325) (lf 7449731143) (lf 3244363) (lf 119307817394325)) (node (lf 1026915284316102788) (lf 6375989279) (lf 85772107743256) (lf 1026915284316102788)) (node (lf 3557187603) (lf 1941613) (lf 136354475212896) (lf 3557187603))) (node (node (lf 112710479126669) (lf 1613893) (lf 3350935) (lf 112710479126669)) (node (lf 86322065875085) (lf 186923151458372) (lf 3359067) (lf 86322065875085)) (node (lf 97318121824393) (lf 123709890961569) (lf 109961632350236) (lf 97318121824393)) (node (lf 16510238886) (lf 2056439) (lf 16510238886) (lf 16510238886))) (node (node (lf 945853788618653843) (lf 12027736546106405347334) (lf 3326235) (lf 945853788618653843)) (node (lf 53328528793629) (lf 123709622395033) (lf 3408231) (lf 53328528793629)) (node (lf 7315365933) (lf 1062977070778040484) (lf 139648580960286) (lf 7315365933)) (node (lf 35738221977645) (lf 1693423836756508760) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 10000343173) (lf 69823350956063) (lf 14093889002893577273406) (lf 10000343173)) (node (lf 702645114753925252) (lf 6241787981) (lf 3547567) (lf 702645114753925252)) (node (lf 1351717) (lf 1008927827197264028) (lf 3383707) (lf 1351717)) (node (lf 16040452239) (lf 57731139051561) (lf 1572928) (lf 16040452239))) (node (node (lf 40134925950983) (lf 9371810785588751483038) (lf 141304358772929) (lf 40134925950983)) (node (lf 118757994471560) (lf 16040714383) (lf 3211601) (lf 118757994471560)) (node (lf 11745435815) (lf 140202833862863) (lf 105563317338136) (lf 11745435815)) (node (lf 1532083) (lf 69826438291535) (lf 139653278580836) (lf 1532083))) (node (node (lf 927837190414786694) (lf 6778626117) (lf 3244303) (lf 927837190414786694)) (node (lf 8117414157133615890572) (lf 188022797303830) (lf 3318163) (lf 8117414157133615890572)) (node (lf 1044931881915957412) (lf 9445746396616225063072) (lf 1277980) (lf 1044931881915957412)) (node (lf 8120705077) (lf 2056419) (lf 8120705077) (lf 8120705077))) (node (node (lf 3556941843) (lf 57729796874309) (lf 3227943) (lf 3556941843)) (node (lf 88521357631641) (lf 123159866572952) (lf 3244399) (lf 88521357631641)) (node (lf 11611185293) (lf 13208364209916567371846) (lf 123156577386536) (lf 11611185293)) (node (lf 106115557187741) (lf 140754200363224) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13221798021) (lf 106115691405471) (lf 9445881521099734106302) (lf 13221798021)) (node (lf 1677910023) (lf 15906480325) (lf 3227975) (lf 1677910023)) (node (lf 99517413531813) (lf 53332690034719) (lf 3539327) (lf 99517413531813)) (node (lf 35737416605713) (lf 136904835915977) (lf 125357748158536) (lf 35737416605713))) (node (node (lf 40134926016521) (lf 106115691323553) (lf 141303956119745) (lf 40134926016521)) (node (lf 10404369013426366930962) (lf 53331750395977) (lf 3490133) (lf 10404369013426366930962)) (node (lf 15503532199) (lf 1144036915530023070) (lf 126454038577176) (lf 15503532199)) (node (lf 11363464594523139899412) (lf 140203773452463) (lf 2080894) (lf 11363464594523139899412))) (node (node (lf 7674638247921714299016) (lf 125907571875973) (lf 3211543) (lf 7674638247921714299016)) (node (lf 86441664369572614550798358) (lf 729161) (lf 3490145) (lf 86441664369572614550798358)) (node (lf 163831125229612) (lf 15436906723) (lf 98966650126366) (lf 163831125229612)) (node (lf 4362412057) (lf 1126035161941164210) (lf 4362412057) (lf 4362412057))) (node (node (lf 29139004465157) (lf 99135754527527676485861384) (lf 3309867) (lf 29139004465157)) (node (lf 106113677910169) (lf 14967087323) (lf 3359091) (lf 106113677910169)) (node (lf 15906218125) (lf 131407277777063) (lf 139649252048936) (lf 15906218125)) (node (lf 106115557138605) (lf 2089211) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 141838207991812) (lf 12953559197) (lf 140754267504828) (lf 141838207991812)) (node (lf 86321931657363) (lf 745549) (lf 3506485) (lf 86321931657363)) (node (lf 123705863938201) (lf 6510321693) (lf 3449251) (lf 123705863938201)) (node (lf 12819243183) (lf 1908841) (lf 1474612) (lf 12819243183))) (node (node (lf 4764917767) (lf 106115691307167) (lf 70927023808577) (lf 4764917767)) (node (lf 18143619768341) (lf 5436465223) (lf 3490121) (lf 18143619768341)) (node (lf 125906229502117) (lf 8523604059) (lf 126453501706256) (lf 125906229502117)) (node (lf 106114751766673) (lf 128108474212521) (lf 125359358771296) (lf 106114751766673))) (node (node (lf 92919001391241) (lf 1153027620231151776) (lf 3252619) (lf 92919001391241)) (node (lf 102815008776339) (lf 123709085556881) (lf 3473751) (lf 102815008776339)) (node (lf 1035923583082487942) (lf 123710025212065) (lf 92369446043676) (lf 1035923583082487942)) (node (lf 12752142502) (lf 1007667) (lf 12752142502) (lf 12752142502))) (node (node (lf 10109040946669330530323) (lf 4899528711) (lf 3408153) (lf 10109040946669330530323)) (node (lf 1318945) (lf 8120901705) (lf 3391845) (lf 1318945)) (node (lf 3288703013) (lf 13134568226422339960868) (lf 126454441230366) (lf 3288703013)) (node (lf 16845889723) (lf 2089207) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 1409359877) (lf 1564735) (lf 2089087) (lf 1409359877)) (node (lf 99516339658901) (lf 1794255) (lf 3408193) (lf 99516339658901)) (node (lf 123705863905425) (lf 15101305037) (lf 3219847) (lf 123705863905425)) (node (lf 16040452263) (lf 66527500754985) (lf 123158187999296) (lf 16040452263))) (node (node (lf 891803995215036551) (lf 12819226783) (lf 17249067233) (lf 891803995215036551)) (node (lf 87971199090824) (lf 7449862223) (lf 3293515) (lf 87971199090824)) (node (lf 1026919682631049348) (lf 8523603999) (lf 86871619387416) (lf 1026919682631049348)) (node (lf 1482931) (lf 200118431744044) (lf 139653010145376) (lf 1482931))) (node (node (lf 918828891648401540) (lf 5167980613) (lf 3416479) (lf 918828891648401540)) (node (lf 121506840682645) (lf 186923151458324) (lf 3178845) (lf 121506840682645)) (node (lf 128104984289447) (lf 9445746397716005191888) (lf 123155772080156) (lf 128104984289447)) (node (lf 16510337190) (lf 2023651) (lf 16510337190) (lf 16510337190))) (node (node (lf 1220629) (lf 127007083520135) (lf 3359007) (lf 1220629)) (node (lf 53330676293663) (lf 136904298930329) (lf 3457383) (lf 53330676293663)) (node (lf 11879686309) (lf 1044961022799544484) (lf 98967321215016) (lf 11879686309)) (node (lf 35738221912093) (lf 140754200477928) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 11074084997) (lf 69823216705567) (lf 14093889002892771967038) (lf 11074084997)) (node (lf 810733704834072708) (lf 6241755205) (lf 3178821) (lf 810733704834072708)) (node (lf 55528894308389) (lf 1826911) (lf 3408255) (lf 55528894308389)) (node (lf 1450033) (lf 66527500509225) (lf 136352327729216) (lf 1450033))) (node (node (lf 13745036271621) (lf 1581121) (lf 17249018081) (lf 13745036271621)) (node (lf 972865490711117960) (lf 1712209) (lf 3375445) (lf 972865490711117960)) (node (lf 96218610196615) (lf 140202833862815) (lf 109961363914776) (lf 96218610196615)) (node (lf 1466515) (lf 69826438291503) (lf 1884262) (lf 1466515))) (node (node (lf 927837191354318991) (lf 6778560517) (lf 3522835) (lf 927837191354318991)) (node (lf 1302559) (lf 188022394503190) (lf 3375457) (lf 1302559)) (node (lf 1044928033423917192) (lf 6913040483) (lf 136349911810076) (lf 1044928033423917192)) (node (lf 3557105689) (lf 2056371) (lf 3557105689) (lf 3557105689))) (node (node (lf 1946361877) (lf 99135754527527676485877828) (lf 3309863) (lf 1946361877)) (node (lf 106113677910173) (lf 136354476007576) (lf 3260783) (lf 106113677910173)) (node (lf 15906218149) (lf 13208364209916567371814) (lf 126455112319016) (lf 15906218149)) (node (lf 12953559227) (lf 2056315) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1105927) (lf 140200686117051) (lf 9445881521099733975230) (lf 1105927)) (node (lf 2080563219) (lf 15906611405) (lf 3375433) (lf 2080563219)) (node (lf 125905692598437) (lf 6510338127) (lf 105562780467216) (lf 125905692598437)) (node (lf 11215841098488869093392) (lf 136904835915945) (lf 126457259802696) (lf 11215841098488869093392))) (node (node (lf 40134926082057) (lf 141300197744817) (lf 3162371) (lf 40134926082057)) (node (lf 87421711769747) (lf 53331750363153) (lf 3539285) (lf 87421711769747)) (node (lf 11745419399) (lf 1843297) (lf 1245208) (lf 11745419399)) (node (lf 103366241173668) (lf 139654017630382) (lf 139654620758136) (lf 103366241173668))) (node (node (lf 1204243) (lf 125358017388676) (lf 3227927) (lf 1204243)) (node (lf 86441664369572614550798350) (lf 991321) (lf 3514795) (lf 86441664369572614550798350)) (node (lf 1433773) (lf 1876069) (lf 105563719991326) (lf 1433773)) (node (lf 8120705065) (lf 17114800375) (lf 8120705065) (lf 8120705065))) (node (node (lf 1946329093) (lf 8560262142083443769540) (lf 3326251) (lf 1946329093)) (node (lf 123705863954585) (lf 1810525) (lf 3391859) (lf 123705863954585)) (node (lf 7449485359) (lf 9076870068535266394278) (lf 105565196386356) (lf 7449485359)) (node (lf 106115557138589) (lf 2056411) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1106053) (lf 12685058221) (lf 140754267373756) (lf 1106053)) (node (lf 99516071190675) (lf 181425459019852) (lf 3522869) (lf 99516071190675)) (node (lf 106113677893777) (lf 6241755165) (lf 3506553) (lf 106113677893777)) (node (lf 16040468655) (lf 66527500755045) (lf 136351522422836) (lf 16040468655))) (node (node (lf 11208302727) (lf 140200686117039) (lf 70927023611969) (lf 11208302727)) (node (lf 84628054144109948558278664) (lf 7449747535) (lf 3162443) (lf 84628054144109948558278664)) (node (lf 125906229436549) (lf 6376087583) (lf 1179664) (lf 125906229436549)) (node (lf 106114751733905) (lf 136904835670185) (lf 126458870415456) (lf 106114751733905))) (node (node (lf 110512261243017) (lf 1153027620231053472) (lf 3293443) (lf 110512261243017)) (node (lf 1286173) (lf 123709085524113) (lf 3490135) (lf 1286173)) (node (lf 1384489) (lf 123710025179297) (lf 98966515908636) (lf 1384489)) (node (lf 135252682358950) (lf 811059) (lf 135252682358950) (lf 135252682358950))) (node (node (lf 10403094675) (lf 6912860231) (lf 3522841) (lf 10403094675)) (node (lf 18144022470681) (lf 6510288969) (lf 3457381) (lf 18144022470681)) (node (lf 7315267629) (lf 130307766132901) (lf 1294366) (lf 7315267629)) (node (lf 9224227824150620029082) (lf 2023655) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 2483200005) (lf 69823350956091) (lf 69827243663423) (lf 2483200005)) (node (lf 99516071190661) (lf 14631420108) (lf 3506497) (lf 99516071190661)) (node (lf 123708011454617) (lf 15101304989) (lf 3416479) (lf 123708011454617)) (node (lf 12819226767) (lf 66527500738633) (lf 125357211287616) (lf 12819226767))) (node (node (lf 1122313) (lf 17114325167) (lf 17249067201) (lf 1122313)) (node (lf 118757994471572) (lf 16040714439) (lf 3342667) (lf 118757994471572)) (node (lf 1368103) (lf 105785658228184424664121374) (lf 92369177608216) (lf 1368103)) (node (lf 12550840499) (lf 15906676909) (lf 126459138850916) (lf 12550840499))) (node (node (lf 1171471) (lf 6778593349) (lf 3547567) (lf 1171471)) (node (lf 6936696433977169445004) (lf 186922882859028) (lf 3277149) (lf 6936696433977169445004)) (node (lf 128104447385737) (lf 8302034753247350751392) (lf 125354795368476) (lf 128104447385737)) (node (lf 4362510377) (lf 2023635) (lf 4362510377) (lf 4362510377))) (node (node (lf 29139004465171) (lf 1646665) (lf 3440927) (lf 29139004465171)) (node (lf 53330676293661) (lf 136903761928345) (lf 3178861) (lf 53330676293661)) (node (lf 15906250925) (lf 1062975421309026468) (lf 105564391079976) (lf 15906250925)) (node (lf 33538661785629) (lf 140754200477912) (lf 33538661785629) (lf 33538661785629)))) (node (node (node (lf 13221568645) (lf 69823216607263) (lf 14093884496544365527102) (lf 13221568645)) (node (lf 1677910035) (lf 7315628109) (lf 3227973) (lf 1677910035)) (node (lf 55528894341157) (lf 6510338139) (lf 3441023) (lf 55528894341157)) (node (lf 35737416622121) (lf 136904835916005) (lf 139650862661696) (lf 35737416622121))) (node (node (lf 22541666230281) (lf 96718788228421268288176160) (lf 17249018049) (lf 22541666230281)) (node (lf 17044376608787) (lf 53331750412361) (lf 3391829) (lf 17044376608787)) (node (lf 127005338443943) (lf 140202699514015) (lf 123155503644696) (lf 127005338443943)) (node (lf 1482805) (lf 1648378493358686254) (lf 139653412798566) (lf 1482805))) (node (node (lf 44533509398543) (lf 11953940561512800755716) (lf 3178773) (lf 44533509398543)) (node (lf 34636831121431) (lf 1777753) (lf 3408225) (lf 34636831121431)) (node (lf 1044931881915957384) (lf 194620404039779) (lf 139648446742556) (lf 1044931881915957384)) (node (lf 8120606761) (lf 1859795) (lf 8120606761) (lf 8120606761))) (node (node (lf 1677893637) (lf 99135754527523827993837576) (lf 3195179) (lf 1677893637)) (node (lf 123705863954589) (lf 6376104027) (lf 3285391) (lf 123705863954589)) (node (lf 12684992653) (lf 13208337187768711561254) (lf 1376296) (lf 12684992653)) (node (lf 12685107381) (lf 8523833435) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1543577607) (lf 12953575599) (lf 9408965512754617893054) (lf 1543577607)) (node (lf 2080563207) (lf 14832738445) (lf 3408201) (lf 2080563207)) (node (lf 99517145063557) (lf 8523620447) (lf 109960827043856) (lf 99517145063557)) (node (lf 106114751783081) (lf 128108608430249) (lf 1638472) (lf 106114751783081))) (node (node (lf 92919001325703) (lf 141300197728433) (lf 3187075) (lf 92919001325703)) (node (lf 102815008792731) (lf 12396576851988690042896) (lf 3359063) (lf 102815008792731)) (node (lf 15503581351) (lf 106389051217826615441096736) (lf 136349643374616) (lf 15503581351)) (node (lf 103366241173652) (lf 131407076245678) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 1543675923) (lf 1630279) (lf 3277079) (lf 1543675923)) (node (lf 86441664369572614550765582) (lf 729113) (lf 3539297) (lf 86441664369572614550765582)) (node (lf 1532077) (lf 13134568226422340206660) (lf 109961766567966) (lf 1532077)) (node (lf 8120705049) (lf 16712130791) (lf 8120705049) (lf 8120705049))) (node (node (lf 3557007381) (lf 7969930299079227113608) (lf 3211569) (lf 3557007381)) (node (lf 123705863954577) (lf 6510321755) (lf 3252619) (lf 123705863954577)) (node (lf 7449468967) (lf 9076843046387410583718) (lf 109963242962996) (lf 7449468967)) (node (lf 12953559221) (lf 2056379) (lf 12953559221) (lf 12953559221))))) (node (node (node (node (lf 1204359) (lf 12685058205) (lf 137454792966332) (lf 1204359)) (node (lf 99516339626131) (lf 1695949) (lf 3350935) (lf 99516339626131)) (node (lf 123708011454621) (lf 12839366271999406604316) (lf 3539321) (lf 123708011454621)) (node (lf 12819226791) (lf 57731273498697) (lf 139650057355316) (lf 12819226791))) (node (node (lf 11208351879) (lf 12819325087) (lf 70926620958785) (lf 11208351879)) (node (lf 88520954912905) (lf 6375989319) (lf 3195211) (lf 88520954912905)) (node (lf 810742502202318980) (lf 8523604047) (lf 136349106503696) (lf 810742502202318980)) (node (lf 797232803100295312) (lf 1049465172316979368) (lf 1835104) (lf 797232803100295312))) (node (node (lf 95118293082253) (lf 1153027620096835744) (lf 3326211) (lf 95118293082253)) (node (lf 51129237069845) (lf 6241689621) (lf 3539287) (lf 51129237069845)) (node (lf 22542605918217) (lf 123710025113761) (lf 105563585773596) (lf 22542605918217)) (node (lf 16510337202) (lf 203417839222834) (lf 16510337202) (lf 16510337202))) (node (node (lf 14161191059) (lf 6912794631) (lf 3244315) (lf 14161191059)) (node (lf 35736342749213) (lf 136904298930377) (lf 3359079) (lf 35736342749213)) (node (lf 4094009381) (lf 1062977070778040516) (lf 136350046027806) (lf 4094009381)) (node (lf 1548349) (lf 2039929) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4630683653) (lf 69823350956079) (lf 14093889002893577404510) (lf 4630683653)) (node (lf 99516339626117) (lf 1679437) (lf 3522881) (lf 99516339626117)) (node (lf 123708011454609) (lf 14832738461) (lf 3359103) (lf 123708011454609)) (node (lf 16040583343) (lf 66527500738601) (lf 126456722931776) (lf 16040583343))) (node (node (lf 13745036271623) (lf 17114325151) (lf 141304358969537) (lf 13745036271623)) (node (lf 118757524668552) (lf 16040845519) (lf 3178833) (lf 118757524668552)) (node (lf 1324083581899038726) (lf 140202833862875) (lf 98966247473176) (lf 1324083581899038726)) (node (lf 12148170899) (lf 130307430383788) (lf 1867876) (lf 12148170899))) (node (node (lf 9961593105863934074886) (lf 4899512325) (lf 3383707) (lf 9961593105863934074886)) (node (lf 8117414157133615939732) (lf 188022797303878) (lf 3211615) (lf 8117414157133615939732)) (node (lf 792726454291169416) (lf 9445746397716005126304) (lf 126454307012636) (lf 792726454291169416)) (node (lf 4362510361) (lf 2023603) (lf 4362510361) (lf 4362510361))) (node (node (lf 1946329107) (lf 44535120453701) (lf 3522847) (lf 1946329107)) (node (lf 53330676293657) (lf 136354476007624) (lf 3211631) (lf 53330676293657)) (node (lf 12684992677) (lf 1892455) (lf 109962437656616) (lf 12684992677)) (node (lf 106115557187765) (lf 136905708339416) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 11074183301) (lf 12953575611) (lf 9445881521099734106334) (lf 11074183301)) (node (lf 2080579607) (lf 15906513101) (lf 3260741) (lf 2080579607)) (node (lf 55528894275589) (lf 69825498701915) (lf 3506559) (lf 55528894275589)) (node (lf 35737416605737) (lf 128108608659625) (lf 123158724870216) (lf 35737416605737))) (node (node (lf 40133852274697) (lf 106115691421873) (lf 17248821441) (lf 40133852274697)) (node (lf 50029859676187) (lf 53331750412305) (lf 3473749) (lf 50029859676187)) (node (lf 11342766215) (lf 1008928926708908190) (lf 125354526933016) (lf 11342766215)) (node (lf 29140480991253) (lf 140203773452495) (lf 2031736) (lf 29140480991253))) (node (node (lf 7674566190327676371080) (lf 112713432342661) (lf 3162391) (lf 7674566190327676371080)) (node (lf 34636696870935) (lf 794713) (lf 3440993) (lf 34636696870935)) (node (lf 1044931881915941000) (lf 15504023779) (lf 92369580261406) (lf 1044931881915941000)) (node (lf 8120606745) (lf 1859763) (lf 8120606745) (lf 8120606745))) (node (node (lf 3556974613) (lf 99135754527527676485877768) (lf 3244331) (lf 3556974613)) (node (lf 88521357598865) (lf 12765696389844770185242) (lf 3482023) (lf 88521357598865)) (node (lf 15906349229) (lf 13208364209916567142438) (lf 136350717116456) (lf 15906349229)) (node (lf 12685107357) (lf 8523833403) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1543626759) (lf 12953575583) (lf 2105473) (lf 1543626759)) (node (lf 10256524826167014998022) (lf 15906480269) (lf 3424585) (lf 10256524826167014998022)) (node (lf 125906229469349) (lf 6510338079) (lf 123154966773776) (lf 125906229469349)) (node (lf 106114751783057) (lf 136904835899593) (lf 136352864600136) (lf 106114751783057))) (node (node (lf 110512261111943) (lf 869299194305052832) (lf 3195139) (lf 110512261111943)) (node (lf 102814874558611) (lf 123709085573321) (lf 3408215) (lf 102814874558611)) (node (lf 127005338427527) (lf 106390194929471084095537184) (lf 139648178307096) (lf 127005338427527)) (node (lf 99517749035156) (lf 139654017433774) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 1812127763) (lf 5302198343) (lf 3326231) (lf 1812127763)) (node (lf 999903581619609754) (lf 6510288969) (lf 3342691) (lf 999903581619609754)) (node (lf 12483674284) (lf 13134568226422340206628) (lf 123155906297886) (lf 12483674284)) (node (lf 8120508441) (lf 2040055) (lf 8120508441) (lf 8120508441))) (node (node (lf 3556941829) (lf 8560262138234951729288) (lf 3375413) (lf 3556941829)) (node (lf 123708011454623) (lf 6241869853) (lf 3375481) (lf 123708011454623)) (node (lf 7449600047) (lf 9076870068535266164902) (lf 123157382692916) (lf 7449600047)) (node (lf 106115557073053) (lf 17248919741) (lf 106115557073053) (lf 106115557073053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7e13082df059d 0x70e0e183cf0395 0x7020e5c1ab038d 0x57a2dec08f023a) (w 0x138a10dc21b044a 0x7ec0de44e38a1a 0x170628884bc8b7f 0x52411f449b8936)) (q (w 0x1460c880508b87 0x17161e783d706f5 0x222e3c3f90801 0x143a2e4c085011a) (w 0x10cc2c5450f8a22 0x10dc20045cb886a 0x57a2e6c5a90b26 0xdc210cc2190446))) (q (q (w 0xbac2cb422386a6 0xba42cf45cf85da 0x14d22e7c5cf0b52 0x173c29e853305ce) (w 0xfe421684048ba3 0x17561d283f08ba7 0x15f42bf856b0866 0x144425945d78b0a)) (q (w 0xf2420145d9897a 0x3e42af45db87da 0xfe420245dd821a 0x17860fe85d28bbf) (w 0xb322f1c51109a5 0x13e41e345e58bb2 0xb841a044f9889e 0x108c20845e7884e)))) (q (q (q (w 0xfe410284048bd3 0x8bc0e145eb8856 0xf8c11781c68bdb 0x17c628684b48bdf) (w 0xe842c645f389aa 0x16322fac56d0b26 0x17de2b685890746 0xb3c2f1c5e30979)) (q (w 0x136626d84d88bf3 0x17ee11a8341091a 0x162a2fec5ef0b29 0x16aa2ffc58905d2) (w 0x100a300c5a105d2 0x10ac2ef460387f2 0x18161fe81e48bbf 0x27a303c1010a81))) (q (q (w 0xf3c0de445988b2 0x182e0d0815e8c13 0x152a306c29f080d 0xfba307c54905d2) (w 0xf041b0461187be 0x18561e984028c27 0xa1423c84d10955 0xf7c1f6461782b2)) (q (w 0x186e0d781bc8c33 0x101230ec3a507dd 0x112423d461f83fa 0xf8c0e3447b82b2) (w 0x188e09b81c28c43 0x86c1204625843e 0x18a60fe81190c4f 0x57a315c1370055))))) (q (q (q (q (w 0x13f422d462d87fa 0x117e224845e88b7 0x1202317c16b02bd 0x136c24144818a1a) (w 0x13dc25b44b98972 0xd84166863189ca 0x4e41f2837e8c67 0x18d610381bc86ff)) (q (w 0x57a31bc1310385 0x10a41f542298452 0x15fc086857a8c73 0x40c080858a8c77) (w 0x40c078855e8c7b 0x19062f885008c7f 0x1042273c51109cd 0xf8c0e4464387ea))) (q (q (w 0x11e623c81588c8b 0x55a323c3db07d9 0xb42324c1a10232 0x113e269844f097a) (w 0x91a31ac1ab0c69 0x22325c1010406 0x1302326c0890106 0x140c24f464f8a06)) (q (w 0xfe420b449f89ae 0x194627e844089af 0x7d60fa820502bd 0x19442544653837a) (w 0x12a2328c2850006 0x6ac0df465589fa 0x196618e82ce8caf 0x196e25a850d0939)))) (q (q (q (w 0x8240af465d84e6 0x112422341f783ee 0x89c0b7815e8413 0x6ac0e581bf037a) (w 0x112626d84c4888f 0x18d2262c0870c35 0x6c40af461b810e 0x198604786348cbf)) (q (w 0x198e181807d0595 0xd82332c3dd07d5 0xcfa333c1130722 0x9342c445f98bf2) (w 0x17cc19f46698b1a 0x178e2f1833e8cd7 0x1192251c4db0945 0x9341644465889a))) (q (q (w 0x19b6039854489b7 0x110622184410005 0x110e16585d90cb1 0x19be0c381810481) (w 0x71a338c4b50595 0x6ea339c13d0cbe 0x4d40af46758356 0x11362268484826b)) (q (w 0x16ba23bc47702b1 0x12a414243918722 0x12a60f7815e890b 0x6f233bc4290b71) (w 0x5bc0de4679802e 0x128627b84a082df 0xb32336c0770cd9 0xeb41b4467b8cb6)))))) (q (q (q (q (q (w 0x19fe1e184108cfb 0xa231c5f108c5 0x8fa21dc43d0876 0x112c338443d843e) (w 0xc742f186588897 0x19c61fc84188bc7 0x1a2340c1ab0ca5 0x4e42b640bb8176)) (q (w 0x1f418184428d07 0x1a1e21a85908d0b 0xfba344c1cd0ae9 0x18c4165468b85da) (w 0xb4055468d86be 0x2ce02280b28d1f 0x7e4254469185da 0x138628884e08953))) (q (q (w 0x1042348c0f10d21 0x4a2349c32b0422 0x6ec123808f02d6 0x7ee08381fb037a) (w 0x172e19d85cb07d9 0x10561b883c10829 0x72234ac1d30b05 0x1a5e1ef86950356)) (q (w 0x1a6620183650375 0x100c1e9816b0375 0x19e433a469b82da 0x70a34ec1ab0cf3) (w 0xbec2e6469f843e 0x6f40b9806b0596 0x7240d583c90cea 0xb4425e85110966)))) (q (q (q (w 0x8840af85bb0656 0x7f40e18217043a 0x25c0d5833b05ba 0x17362c9869f0ace) (w 0x167c29382c500b1 0xb401d8035009a 0x118423680a501ba 0x12f426085110a06)) (q (w 0x74c2e68584806b 0x29201dc1df0d2e 0xd4168404d88c6 0x8740af403585ba) (w 0x6f206ec21700b3 0x196c13c44618356 0x1cc02682cc88c7 0x934166404d81ca))) (q (q (w 0x11b621b824681cb 0x5ac035803501c6 0xcac33a81bd02e2 0x159c2dd815f012e) (w 0x87c11082170952 0x16140d5820b030e 0xa3201ac1df03a6 0x30402b82c10586)) (q (w 0x69c0af81e50192 0x244083823f02d6 0x4ec2548675037a 0x1c0028025004e) (w 0x176416540278356 0x10dc337405785a2 0x9c0a181fd0b26 0xd40e583c907ca))))) (q (q (q (q (w 0x2840a285930b0a 0x9e01d81df03a6 0xf7c0d58187038d 0x3062548674806b) (w 0x5cc12383490811 0x7f434e812902d6 0xe5421c83df07da 0xfac0a281430182)) (q (w 0xd61ef8439006a 0x2440fd812302bd 0x10e40d58675037a 0x4ec0e582170952) (w 0x51401a8007000a 0x57a01ac3df0142 0x106a060c1f103fe 0xd434a40c98666))) (q (q (w 0x4ee23280a4806b 0xb320b8c24906d9 0x17f42ad41a78cd2 0x9c01a859083f7) (w 0x25c0fd40278076 0x6b409481ba806b 0x8840e5403b82ba 0x1434274415d87c6)) (q (w 0xa601481c883f7 0x185a156c2ad077d 0x9d2160c3b10766 0xd5c1bd42c38936) (w 0x14c417585ca877f 0xfaa24dc3df004e 0x13dc27544c187be 0x7ee0fd84b489d7)))) (q (q (q (w 0x14ec25ac2eb0c31 0x126e24d8439004e 0x2b2272c4f709c9 0xfba008c0b10022) (w 0x70227bc3dd072a 0xf4c0de45038116 0xb442e084fe8a4f 0x57a2b3c2db07d2)) (q (w 0x2f40f24593842e 0x172e1f281ca8b3f 0xb2a2e6c0270a75 0x90a2fec3e90c82) (w 0x19060fe810d086e 0x85c0af816b08d9 0x11b6254810d0cea 0x9842ce44a9830e))) (q (q (w 0x12a625486408cb7 0x12f2236c21d08d9 0x934169836109c2 0x70a25ec35304c2) (w 0x18ba236c4a908da 0x7040d684a98306 0x6ea270c247037a 0x614122462f87ae)) (q (w 0x82610480028c83 0x16ba334c03904f1 0x5040e4438f871e 0x7bc0fc80588cdf) (w 0x16621b8247048a 0x8a20fcc1e10461 0x62c0e24229845a 0xfe411684190463))))))) (q (q (q (q (q (q (w 0x61c0e4469587c6 0xdca0c3c1ab0396 0x61c0fc437386a6 0x76c2c841f98396) (w 0x6fa34bc46d0b6e 0x19ec13a416f82de 0x10cc30c86968cf7 0x124424746978d2e)) (q (w 0x70c0c480e0891f 0x11b42c841898456 0x1a8611481ca88db 0x1a8e130835306e9) (w 0x7e2352c2eb0b6d 0x6ac0de8187088e 0x111e1f186a083f3 0x1a5c23681db0d49))) (q (q (w 0x7d22e6c5cd08db 0x7d234ac1ab0d2a 0xf6234bc3df030e 0x864122406780ce) (w 0x11b429d43d981fe 0x57a236c5cd03b2 0x160a2e6c20103e6 0x19c2350c46d03aa)) (q (w 0x16da0c2c5cd030a 0x98416746a18d42 0x12d625a86a08d4b 0x12d2237c49108dd) (w 0x161225ac6a10866 0x14f22c2c52f03be 0x16162c281d503a6 0x12d429781d9004d)))) (q (q (q (w 0x73424d402788da 0x12d4013846d0b0a 0xa1432a8494804f 0x108c2dc446d84aa) (w 0x126e1c9859c892b 0x90a25ac1ab0bdd 0x142270c1fd09c2 0xf7c0e540518562)) (q (w 0x16fe04585be8b0b 0x1a8a32ac2d70cb1 0x81434d46a1870e 0x175e2e785d68d37) (w 0x19ca221c2d70885 0x8f40c2467387ca 0x8f62228002830b 0x18a001c43f0005))) (q (q (w 0x11d40ac406388a6 0x10fe252828482b3 0xa12222c4a70509 0x12b414244538956) (w 0xbde26482f6850b 0xf1a1aac4df06a9 0x144423543c789f6 0xbde28882f688d7)) (q (w 0x18a1e3c50d078d 0x142422b40638922 0x10fe284843e88af 0x562001c50b0005) (w 0x142c22241598a16 0x11c627e8470888b 0x13ca23ac4fd0931 0x13d424b449189ea))))) (q (q (q (q (w 0x8f6268823c892f 0x11a2229c4d108a5 0x19cc0e14469890e 0x126616b8684890f) (w 0x12f20c2c2370309 0x44c1b14237870e 0x5bc0098128894b 0xf941be44a7837e)) (q (w 0x5dc20244ab8272 0x6bc0df44ad875e 0x8a431041af823e 0xca41928452897b) (w 0x16c412685a0864b 0x6ac08e81be88a7 0x13261c285b2837f 0x1002268c1370011))) (q (q (w 0x89412244ad895a 0x164a0c2c5cd030a 0x91c121819f0346 0x13ce10e824489bf) (w 0x13d626f85cd033e 0x6ea0c2c1850485 0x57c01d81ad002e 0x91c121869b0306)) (q (w 0x5cc1d7403b89c2 0x10140dd84fb8536 0x13f61e483cf0806 0x1024202816d0c59) (w 0x142e1fc841a8a13 0x4a201dc1fd0075 0x6ec0de801702e6 0x1436204840507a6)))) (q (q (q (w 0x67e0d1819f02bd 0xcfa0d1c3170c85 0xbf414243198632 0xbf418b833e8a23) (w 0x87c1108568862f 0xc6617e83188b27 0xcfc225c44b09a9 0x190e14d84048c5b)) (q (w 0x1042339c42d0a15 0x10b430142138426 0x10fc27683aa8d0b 0x12ba0b2c1650d47) (w 0x142a257c2bd087e 0x8c1ba46a7845e 0x1aae0fe84608d53 0x19d2010c0210d51))) (q (q (w 0xfdc2f446a983fa 0x10b42c8420d841a 0xa541ae46ad8b72 0x1abe1d48400852b) (w 0x11e2358c20b0821 0x9020cac195032e 0x127c13c4197843a 0xff420344798682)) (q (w 0x19d434e8128893f 0x1ace21486028253 0x2420b9c1730ce9 0x13ec20140cb8196) (w 0x135419e44fb87a6 0xa0400a827a867b 0xa060c783bc802b 0x4a226ac6430d65)))))) (q (q (q (q (q (w 0x5cc20146438d2a 0x10a41fc86950c86 0x190e045863482e7 0xfb235ac3bd0831) (w 0xb6c2fe46b78866 0x1ae621b84e08bfb 0x1aee17583df0d6d 0x61611083e30309)) (q (w 0xcfa217c42f0c8d 0x9842fc444f889e 0x61621681848bf3 0xfb2323c42d0ce1) (w 0xc0c31646bd886a 0xc0c076862c8d7f 0x155e25a85568d83 0x124e21d849304a9))) (q (q (w 0x1461e980510839 0x1b0e075831f0681 0x62e20c818b0385 0xfaa118c18f0461) (w 0x822362c3dd072a 0xb44363c0950132 0x67c12346c9850a 0x9343194105820a)) (q (w 0x1b2e1a98387033f 0xcfa087c10f09e9 0xc74212830301da 0x170432c44f585ae) (w 0x1b3e08f81c08d9b 0x1b4621682030809 0xeb41fc82010805 0x3dc02180aa8da7)))) (q (q (q (w 0x1b561cc83ea81ef 0xf6c20b82810835 0x1876176861c8503 0x187a36bc219047d) (w 0x3ec19c46d9886e 0x5ae0b5867c8673 0x6ba253c045094d 0x1ac40e141af810a)) (q (w 0x1b7621483ec8db7 0x1abe1ae82fb0d5d 0x72236fc1b7078d 0x11405846e18272) (w 0x2ba372c2e90dc7 0x47c32b44a7894e 0x5414c825a8caf 0x6b40dd401584f6))) (q (q (w 0x67430541bb823e 0x9ee1f281c484b7 0x19aa14cc3dd0d15 0x182e181866301d2) (w 0x151a00cc019024d 0x5f40974127840e 0x12aa0bec37106ea 0x7dc24f437186ae)) (q (w 0x1fc104437582be 0xe242d9449f80e2 0x5dc0f0815e8cd7 0xcfa0f0c4050802) (w 0x5ba170c42705c2 0xe5c1b8468b811a 0xf44101840286e3 0x64415883bc8dcf))))) (q (q (q (q (w 0x19e0f180668323 0xefa0dfc08d037d 0xea41af413d827a 0xc2c1d7840283c7) (w 0x48e091867c8563 0x1b5a1dfc0f90485 0x7bc0dd46d781f2 0x1ba601e80aa83df)) (q (w 0xfc2375c1b10389 0x40412146ed85d6 0xa7c0bc83ae8ddf 0x2ce17480b2853f) (w 0x2b4055804505dd 0x18c631884da815b 0x4f2378c30d0809 0x6c42cf413d87ca))) (q (q (w 0x1b4e21686d28b3f 0xa6236ec3db0db9 0xfe426a42998732 0x135621686288733) (w 0x43a11bc2d9046d 0x76c2ba410f886e 0xe66214839883b7 0x22314c2db00ad)) (q (w 0x464354403f807e 0x1400380ca8de7 0x127c28882c8800b 0x9d415c82b50062) (w 0xc04142400784e6 0x1b7c166403185fa 0x102414f80d08197 0x93423182c8853f)))) (q (q (q (w 0x10ac26b446385b2 0x1b7e18685468a23 0x1a9a0fdc1fb0d41 0x4dc0a946a187c6) (w 0x99432846a7807a 0x99616882cf012a 0xcb622284cf0659 0x202267c26105a5)) (q (w 0x15a2040c43b08aa 0x167221dc31f063a 0x16721c6c5af071a 0xc8c20744558576) (w 0x1b8c2ba440f87ea 0x1a8237ac2e9004e 0xeb420046f78856 0xd04148833e8df3))) (q (q (w 0xaf416f83b48df7 0x185c25884ef0332 0xd0437d82a5088a 0x4dc0aa46fd82f6) (w 0xe842d646ff807a 0xb5c37e47018736 0x170426c848b046a 0x3ac23f84830902)) (q (w 0x10441fb81a30826 0x11fe10884250642 0xaa41a086cd09a5 0xc8420983b5056e) (w 0xec4018862c856f 0x734075819b056e 0x564277847d08f6 0x10441fb841302f6)))))))) (q (q (q (q (q (q (q (w 0xb5c10884250642 0x19fc23f81b902c6 0x56610884250642 0xbb42ce826f0ca9) (w 0xb542fd82cd0a76 0x17c424485c1039e 0x184421282350916 0x16bc08a82c082c7)) (q (w 0x123426c86fb0b66 0x167208ac425046a 0xe841d2811505ca 0x104c0ac81630736) (w 0x11fc0dc83f70346 0x19fc07581cd0aea 0x84421283210822 0x82208ac1d10b6e))) (q (q (w 0x1b406c80db003e 0x36a036c079018e 0x127c05c80d9003e 0x11a40368071003f) (w 0xd0437d82a5050a 0x1364244846b067e 0x11a400f406d891a 0x9741bf401f850a)) (q (w 0x1e616f86590b66 0xd0437d82a5003d 0x131c2e0846f09a6 0x167200fc07100fa) (w 0x14ec30882ed00f2 0xed422084f080f3 0xb7c32c82a904c6 0x7c03f807102f6)))) (q (q (q (w 0x185a063c3210826 0xd0437d84af0332 0x66402780da81b3 0x119c23b846f0172) (w 0x36422084dd08a2 0x196416882a90046 0x1c403e817b018e 0x10441fb801f00fe)) (q (w 0xc8407584130346 0x1b411a8211084a 0xfdc0d1841301d6 0x84421283210822) (w 0xdea00fc2d7022a 0x13e1ab8139072e 0xc64126816506b9 0xad42d785b306a6))) (q (q (w 0xc8417283410df6 0x145c26c851309c6 0xe841cd8383046a 0x7c28c848f0d12) (w 0x167421280eb0422 0x14ea036c689074a 0xf7c30e40c7839e 0x102c1dd8078822b)) (q (w 0x64c0aa81310272 0xc840e785150c9e 0x123c11a868900da 0x3ac108801f0a32) (w 0x1154292406d884a 0xd0408a806d0086 0x31c190851709b2 0x1094075801f0d12))))) (q (q (q (q (w 0x7e0e885b705ae 0xf241e981310391 0x57a036c40706ea 0xff40e480798262) (w 0x2c2063c3c907a6 0x67a0acc009007a 0xf742da416386a6 0x10942d3416587b6)) (q (w 0x97c139417b8b72 0xfec188419b856a 0x5420cfc4030812 0xb3a009c1550026) (w 0xe741bd41cd85c6 0x342152c3d7079e 0xb420bcc17902ee 0x97c0e642b585ba))) (q (q (w 0x127c1aa41cd864e 0x116215bc26104c6 0x17404040038006 0xc6c18a84848103) (w 0xb96098865e85c7 0xc561ef81c3038e 0xb960e182e50979 0x194218dc2290839)) (q (w 0xf9437043218496 0xd761f2804e86ab 0x9a6242847504d1 0x661b4801906cd) (w 0x191a1b3c0890155 0x9c2ba436987c2 0x59c0b4835e86eb 0xd7e1ed863882cf)))) (q (q (q (w 0x9601281490285 0xd320a4c00d06c1 0x28c2fe42c5858a 0x87c122434d8ace) (w 0xd9e020836686ff 0xe5e21f84cb060d 0x1bda1d8c0230101 0x99c16943bb8666)) (q (w 0xb22133c6c70412 0x1a8214ac251052a 0x12542d385650666 0xbf42424333883e) (w 0xb3c37d82e10546 0xfee21382db0bce 0x151a093c1fd024d 0x24220ec55502ba))) (q (q (w 0x5e35586a9002e 0x41c21b830d053d 0x11660ef857488a3 0x10f412384370abd) (w 0x41c2af443d83fa 0x17bc2c3446781e6 0xeec2c3446b8ab2 0x11421ddc5590afe)) (q (w 0x21400444518406 0x97c32841418282 0x190c2aa4475849e 0x117c000809e88f7) (w 0xbf4149803108da 0x14bc0ae853e8003 0x15141fc86d088db 0x88410186ee88fb)))))) (q (q (q (q (q (w 0x190c2a8447f885a 0x169c18184590a76 0x1ac40e34481804e 0x71a241c3c907e6) (w 0x12042c1448981ba 0x16440ae85b88903 0x12042fe84210b06 0x9e01381db0b4e)) (q (w 0x1ec17f83050ca1 0x122e12582848903 0xa12109c3f70425 0x104c20882a907ea) (w 0xfd4154839687ef 0x123621185e90826 0x11d415b83f509f1 0xade038824d0496))) (q (q (w 0x10141e483d30911 0x10dc20485af075a 0x12be2a88203061a 0xd0225ec6ab0a5d) (w 0xc41fb82a301aa 0x97c12a40d58602 0x132c266843f092e 0x152212ac293060e)) (q (w 0x162a183c597061a 0x122c164443f8dbe 0x107620e85448917 0xec224bc6ab0b05) (w 0x170416482cf001e 0x159c28084ff0be2 0x16421d8c2db07d2 0x9c03581db092e)))) (q (q (q (w 0x3ac001402783aa 0x92c1318474892f 0x132e07d854088eb 0x13361f182210ce5) (w 0x10dc2d544ef8b1a 0x10b4215858a89e3 0x13e4278859489f3 0xf8c110841a89e3)) (q (w 0x162c354857e8a27 0x15ec1fc85128a2b 0x1bc24045198b0e 0x165425a855a8903) (w 0x15ec21685188bd3 0x2c13c45198b0e 0xede1db828c8bf7 0x17ea288c3e10a22))) (q (q (w 0x51401345fb8522 0x185e02e8002804f 0x177429a80ff0a55 0x404086854a8c73) (w 0x150425a85548c9f 0x1946118831a896b 0x7d232ac4810599 0x5bc0de831b0462)) (q (w 0x16ac0d583e307f2 0xf8c114841a8637 0x197e21583f90bd6 0x116601384590a59) (w 0x14c2031c0b500c5 0x15d205ac57b03ae 0x86c121452d804e 0x152c07f85408ce7))))) (q (q (q (q (w 0x68410d467f88ce 0x193a358c243048e 0x382366c63b00fa 0x8bc2f780f700a2) (w 0x1332028c3e30dd2 0x96c11f40e18626 0x16e236fc2190da3 0x6b412d40e181c2)) (q (w 0x7f40e081bd09aa 0x1b860f9825a89ab 0x1bbe10d825b0489 0x10b4358820103e6) (w 0xef41bc814e8def 0x56c0d081190c92 0xa2c27e83af082e 0xa6c08680a70622))) (q (q (w 0x1354342808b0d62 0x10b41fc81fd0bc2 0xde631d86f6814f 0x181a20bc10d0ded) (w 0x18ee37b860781f2 0x7bc369825b0c4d 0x29e21681fd014e 0x189e36b811b02ad)) (q (w 0x14240f783fd0561 0x1640ce869b04b6 0x85c12d405983fa 0x13ca0f7c2470486) (w 0x7bc0f985cd04b6 0x16ac279c10d0563 0x3842c844f189e2 0x192634a846081c3)))) (q (q (q (w 0xef2010c02102f9 0xba405746858272 0x77429d46d7808a 0xb4a381c0e10dfb) (w 0x3ec059470584c6 0x15e2059c5410a92 0xf8c32845418aae 0x8ac0e1455787f2)) (q (w 0x4c42ab843b0ca3 0x6f40b781f50a82 0xc7c21385fd00d6 0x15060d58313004e) (w 0xc6e18d842b0c91 0xf401481910c55 0xc2418585110012 0x107c26b85a70cbe))) (q (q (w 0xc6c03580850bfa 0x14b40df81ab07c6 0x114c30084a68053 0x6462d882c909b6) (w 0x140418dc49507d1 0xb6c32b81910be2 0x12542fe41918356 0x14b4014819100d6)) (q (w 0x38418987030a82 0x14ec03b85828323 0x14a403e852e892b 0x1241d744a78cda) (w 0x11e0688407008e 0x12631f84cb0a95 0x644265c1d10b05 0x7442c340e181c2))))))) (q (q (q (q (q (q (w 0x14462ab81f48323 0x7122a0c5e10b21 0x4641148009026e 0x81c30d86610cea) (w 0x14a20e2c3e30356 0x11642a081c503ba 0x1506070830305f6 0xc0c2a086430969)) (q (w 0x152a25ac0e1063e 0xe8c0a940b38166 0x4642234541823e 0x19d410285108aaf) (w 0xc4c01385710aae 0x177a25ac1ab096a 0x12d2288c42b0d2a 0xc4c07082fb0cbe))) (q (q (w 0x7c40ff86ee896b 0x160a0f8c4310d62 0x8b40f041ff896a 0xf8c21583f90836) (w 0x10b40e88530845b 0xc4c0eb852b0d42 0x14d2215c1ff063e 0x10ae0ff842b03ae)) (q (w 0x12d630380f10ab5 0x6142b680510ab5 0x8bc3114051896a 0x6142b6855b0012) (w 0x14425a80830112 0x150c31d854680a3 0xc0c01381d100a2 0xc4c215831f01c2)))) (q (q (q (w 0x7442c5405183fe 0x1440ff8313099a 0x3d4083855a80a3 0x7c608381f083ff) (w 0x151a215c5290a62 0x163a25ac10d0206 0x1b8c2c4455786e2 0xc4c11645df8bfe)) (q (w 0x14602880e105f6 0x1c12116c2e90589 0x47c33a409d813a 0x8ac113815e858b) (w 0x9741b885b4844f 0x110404d82d3099e 0x274136824f08a6 0x186c004445385b6))) (q (q (w 0x10ec18186250aaa 0x17fe0d581fd0cf2 0x17fc2d580c70db1 0x165417d85870de6) (w 0x17fe10181ee8b0f 0x1b841bf461b820e 0x3840eb858686ff 0x14429f80270af2)) (q (w 0x161e028853f03ba 0x37c10180bd0da1 0xc0c2c980f90aaa 0x13c4189831f0876) (w 0x11ec0c8443b8b2a 0x15e42c3843b0606 0x13c60708051004e 0x120436b809d0b41))))) (q (q (q (q (w 0x14a04ec2db00d6 0x9f401582bf031a 0xd4c2a085b08057 0x188c015825d02fa) (w 0x214004801b026e 0x18042d080450dae 0x139c166824908a6 0xb6c28084ff0be2)) (q (w 0x6ac1aa85b50b56 0x6e2b480270af2 0x10ec16d809d0636 0x42c0138579037e) (w 0x11cc17a8329090a 0x16ac07d8569064a 0x161c23d830509e2 0xc6a015c05101c2))) (q (q (w 0xac029c5c109fe 0x15e4070843b05b6 0xae0288587004e 0x8b416684530b41) (w 0xb6c280801b0be2 0x11c42d580270af2 0x1974166401b81a6 0xd3c13084530566)) (q (w 0xfa437a841f0b42 0x1214196809d0036 0xbd417d831305b6 0x11ec18284f10b56) (w 0x6fc1aa85b501c2 0x9c2bc81ab0b0e 0x7d200dc02b00a2 0x4b416281c30456)))) (q (q (q (w 0xae11183770b62 0x139c27f833307d1 0xaac19485690056 0xd542da82db054e) (w 0xae01385790356 0xb6c01580530035 0x9c2bc85870876 0x64402884f101c2)) (q (w 0x15e407085870876 0x11a00dc051004e 0x6f40e083d3023e 0x11b4298402b840e) (w 0x1460ae85e8808f 0xb9434f815b0d09 0xcd41f182210c8e 0x14428c80b50ab2))) (q (q (w 0x49c230405188b2 0x1ac039858300a7 0x11c02880970c52 0xd60ae803480a3) (w 0x3c011834d092d 0x136416482cf05c2 0x141402e85f10b82 0x159c2fe850109fe)) (q (w 0xb6c028842707d2 0x17840e2854680a3 0x27618182fb08b2 0xbec04e847d0af5) (w 0x14a204ec0510606 0x77422c852f038a 0x6c0288303013a 0x9040d082e480a3)))))) (q (q (q (q (q (w 0x804172409d8442 0x34e110842d013a 0x1440da8459016a 0x94c132858e816b) (w 0x3862c485f7073a 0x2d2096c07f0c2d 0xec2028c05103a2 0xb6c16582e101da)) (q (w 0x19242bd40b5884e 0x63607180ac82fb 0x141403584d9067e 0xb6c1f383e90bfa) (w 0xabc19b41918676 0xb920dfc50b0ce2 0x34c2c842238452 0x11fc2a1422d8a5a))) (q (q (w 0x74405a42658ada 0x141426c85010be2 0x2d621382db07d2 0xa9e2a186430ad5) (w 0x19d20e2c1c50b05 0x81622382050232 0x9c15381c50a8a 0x28411680b50606)) (q (w 0x1ad2028c01b00a2 0x1a841e98139066a 0xf8c11785ef0bda 0x8b40e88050838b) (w 0x8b6215853480a3 0x8be2bf86570b45 0x15fa153c1f10af5 0x129a0f8c1f10c6a)))) (q (q (q (w 0x1ac0be81f109aa 0x6c2b38629083e 0xd20bec45900a2 0xa9c2bf40358356) (w 0x7c6062822d006a 0x129c039815d0a61 0x57401a8530845b 0x15641e980c8806b)) (q (w 0x15fc04b822108d6 0x107c01a852f0af6 0x10741f1822d0bfa 0x1164028817d03e2) (w 0xfe434a84048193 0x804111415d85f6 0x5742bd809d813a 0x57622c8567083e))) (q (q (w 0xd429780970775 0x14400d80c902ba 0x72c0b78228806b 0x1724064c1ab07c6) (w 0x14b40d58645026e 0x14b41bc857a82bb 0x1bf4028803502ba 0x21c0478008806b)) (q (w 0x6bc004415d8a52 0xf402180410a42 0x9c10285708087 0xcbc185828c82df) (w 0x111c01485eb0662 0x5f626881c88053 0x14401a802902dd 0xbec28840298b06))))) (q (q (q (q (w 0xa6028802902de 0xb6c12f84750ca9 0xa42c1403585fe 0x16941b885a28053) (w 0x18e0d4806282df 0x152c0d4c64d0159 0x34c2c541af8c9e 0x1440e880270ae2)) (q (w 0x27429840d38052 0xa8204ec1d7083e 0x984146853304ae 0xd1c198832f0686) (w 0x2429c817702ea 0x4e412082450a26 0x6841e981b3026e 0x88411186210386))) (q (q (w 0x11640eb85310862 0xfa20bac02901a6 0xb3c2e084ff013a 0xa400d82db02ea) (w 0x27601481d108b2 0x151c2e381790445 0x9940c284f9087e 0x9c035807d096a)) (q (w 0x274069802900a2 0x8840d0824482eb 0x4340c241778862 0x4342c841798ada) (w 0x69c17d86f88397 0xc2c1db41f18596 0xf5c0f083810612 0x163c34183550386)))) (q (q (q (w 0x1704167825d04c2 0x13e413681f10966 0x56c0bb85df07f2 0x5e40e583e30446) (w 0x6c0ba802705b6 0x74404e80d300a2 0x52c13f401b8052 0x16e2014c23f0b86)) (q (w 0x6ac1aa401b8036 0xd541eb84aa80a3 0x12f4298409d873a 0x1b1c151828481a7) (w 0x1d41a083170df6 0x1ac069831d0146 0x141426c831d0ace 0xfa427f85c10cb2))) (q (q (w 0x1d616d801b0842 0x1b41a9811103c5 0x14e429b86a90de6 0x7f416280510a52) (w 0x540a6827c80db 0x1bcc20383af052e 0x6ac16284830d52 0x13fc287801b03fa)) (q (w 0x5612482db07d2 0x1984043803f04fd 0x54298854701c2 0xfa427f85c1004e) (w 0x2200ac24905b6 0x1984043855d0c4a 0x14cc2c48549012e 0xcec1798053002a))))))))) (q (q (q (q (q (q (q (q (w 0x1964011825d07ce 0xc742b384ff0b82 0xbf417d82cd0526 0x17c403a82cb0606) (w 0x6c21083e90a02 0x14c200ac52d05b6 0x73412786c900da 0x1704271831d002a)) (q (w 0xbec166829309fe 0x1d4165830305fa 0x10841f485010be2 0x5629682db0036) (w 0x3cc34f80290af9 0x80c2ac8475043e 0x14bc2a28097012a 0xbcc29680150af6))) (q (q (w 0xc742b383e70676 0x13fc2e0865904ba 0xc0c17e82cd0492 0x14042f880750596) (w 0xb6c00d842107d2 0x12c1e9860c802b 0x3440de802b0232 0x1b7a014c5bd0382)) (q (w 0xfe067802b817a 0x8fc14e81a50095 0xac10c803f019a 0xfc228855e807f) (w 0xfc35c854a807f 0x1b3c0e08119023a 0x1ae201fc1fd0cfe 0xfc03985350c72)))) (q (q (q (w 0x7fc014403f80d6 0x1cc093843f0a8e 0x1ac01f858b0a62 0x12e21b8058807f) (w 0x182408c81ab0911 0x1e2029c1fd0382 0x16610c869f03ca 0x1642af843709f9)) (q (w 0xb140328489018e 0x119c0d586f3002e 0x194302401783fa 0x7f408e800904b6) (w 0x189410f81ab087a 0x5c025855f0a2a 0x6c195801780a6 0x1942029c52d002a))) (q (q (w 0x1ce0fa806d8262 0xbc09d407588c2 0x1b1c1338209098e 0x18cc1288253050a) (w 0x16c028858f06a6 0x19e42c681110122 0xc8c16d82c50cea 0x14c40d5801b064e)) (q (w 0x3d407e851b00e6 0xcac2ad807501c6 0x19406f40798036 0x46411386230012) (w 0x1cc0d586750cf2 0x162c2ad807500f2 0x54296803f00a6 0xfe00d832b0626))))) (q (q (q (q (w 0x14e07f837f03dd 0x15ec2ac8065886e 0x54296803f0afe 0x1aaa01fc01b0656) (w 0x5400b407380d6 0x149c30f40178a5a 0xea4346407583fa 0x1b64201835305f6)) (q (w 0x14dc02880c70a72 0x1aa437982c50222 0x1e629a81fd086e 0xff40af825b032d) (w 0xbec0fe86f30c3e 0x25c2b38057083e 0x14b416d801700f2 0x164401f8073002a))) (q (q (w 0x5e21b861a802b 0x122a00ac0150b05 0x1ec03784810412 0x4c409c8024807f) (w 0x87c0e1823f0156 0x91c0d08218804b 0x96c1ec4079877e 0x188a048c20103e6)) (q (w 0x23400486f301ba 0x5429686ab010a 0x53c0c18636802b 0x1642051c1f50266) (w 0x10dc1584015802a 0x5600a8582817b 0xa2063c24f0641 0x1532014c207061a)))) (q (q (q (w 0x1bf400a40cd8c6a 0x128c3478278819f 0x34616d83e90a0a 0xa4406886430165) (w 0x9d2059c049072e 0x170413182d3003a 0x7628284a309fe 0x8ac2af86d70ab9)) (q (w 0x34623081f50c6e 0xb1c0598481003a 0xb6c00a842307d2 0xc9c191832b063a) (w 0x76067852d0036 0x158407d81890d01 0x34e1268657045e 0x14b4195831d0626))) (q (q (w 0x17c400e82c9019e 0x5421183e90a02 0xc7406882db0036 0x14b4067801b0656) (w 0xb3406980d0803b 0xfa428085f1003a 0xc4c16d80150846 0x33c00d832b063a)) (q (w 0x464113401d8a5a 0x34e0fa86230cea 0x1b404680850012 0xb1401e80a280db) (w 0x1b42b08009023e 0x934036c08d010a 0x14042f8806b059a 0x34a051c42307d2)))))) (q (q (q (q (q (w 0x159400486230456 0x74042808d01a7 0x33c296801b0656 0x166436b85a2803b) (w 0x152430786e281bf 0x5fc1da40e18092 0x1244141840f07ee 0x117422f82c90166)) (q (w 0xc04f824f00f6 0x143c29685010be2 0x17416782610046 0x13fc2e081cd0ace) (w 0x6c16d842307d2 0x2ce00a801d0142 0xb2404085fb0919 0x8441fa80c7007e))) (q (q (w 0x14042f880b30d26 0x8c28284a30a1e 0x7342b3805d059e 0x108c1f484ff0b82) (w 0x74050801b05b6 0x184c021403f802a 0x11e404f82bb0d26 0x2bc071800b001a)) (q (w 0x2b404082c708be 0x13d405a803105de 0xf9c02e803f0676 0x1364287850109c6) (w 0x159c16780230a0a 0x9b429680a1003a 0xfa427f85c1039a 0x6c16d80150846)))) (q (q (q (w 0x1ba402080088017 0x158201fc0fb0156 0xc02d803f0cae 0xd4246403f8142) (w 0xfc057c2110136 0x179a01fc023045e 0x9bc01f833b031a 0xb34149824f049a)) (q (w 0x17c41f3800b0bfa 0x141426c850f0a02 0xfa427f85c1059e 0x108c00e856705b6) (w 0x2e296801b002a 0x2bc16d80a30035 0x170416780230a1e 0xb34149856709fe))) (q (q (w 0xb6c1f485010be2 0x6c211806b0bfa 0xfc361806c807f 0x1ac166824d04de) (w 0x136428085f10016 0x170400e82cf0a0a 0x5421183e909fe 0x2e29682db0036)) (q (w 0x38402480290159 0x8c1f3800300f6 0xfa427f85c1059e 0x159c02e80a105b6) (w 0x37a014c01b0846 0x3c0a4403f8cae 0xfc14a82850412 0xf041fa84130552))))) (q (q (q (q (w 0x17c401486930422 0x14b4287850109c6 0x13fc2e082cf0046 0x17400582db07d2) (w 0x54211801d0ace 0x1b3c066400f8036 0x154014c23503ce 0xaf41e080db06c2)) (q (w 0x12c434982110172 0xc4222809f08d2 0x179c1fd82a308b6 0x20416380e3001a) (w 0x2d418082fd015a 0x174007833b09ea 0x141c237848f07ce 0x141426c850109c6))) (q (q (w 0xb3c011850f041a 0xb6c1f484ff0b82 0x54211801d0ace 0x2c29680a10036) (w 0x26c10483f6801b 0xfc12980d10422 0xb3c011850f0846 0x3e14985c105b6)) (q (w 0xb0406c81670469 0xc61a984130766 0x83c206812f06e5 0x1841a983c70062) (w 0xa4c271809f0002 0x364014400185fa 0x84420980310766 0x116c23882690002)))) (q (q (q (w 0x38c2f383fb0546 0xcec27a82fd015a 0x17f41668293001e 0x123c01383e7001a) (w 0x140427185f10a0e 0x83428284d909ce 0x170416780230a1e 0x159c16d83e909fe)) (q (w 0x6c00a8423003a 0x6005852d0142 0x1bfa006c2e90cb5 0x165c2d180090746) (w 0x3600680b0801f 0x10c006810b0a49 0x8d40c98199001e 0x9a412982c103d6))) (q (q (w 0xfdc15480e70412 0x26c1fa8413091a 0x123c06986930422 0x8c287820d0a0e) (w 0xfa427f85c1059e 0x6c211856705b6 0x13d42a8400d8526 0x2342fe82cd001a)) (q (w 0x4035808b010a 0x136428085f10016 0xfa400e852d0a0a 0xb6c00d80150846) (w 0x13a000c583019e 0x2e1f28371055a 0xf1435181ed0371 0x12ec226863306c6))))))) (q (q (q (q (q (q (w 0x3616684b709ca 0x14ea007c0650b1d 0x76000801583ae 0xa629580650a61) (w 0x1642018c1d10001 0xdc4007403f80ca 0xfa021c25d04c2 0x177405e403f8062)) (q (w 0xcac18e80310ab6 0x169a01fc03f0036 0xfe01f801b063a 0x14d2024c1d70001) (w 0xc7401880490052 0x15d401f801b0656 0x2fc0344029804e 0x1b9400485490106))) (q (q (w 0x71c0d7815f079a 0xfe32786230c6e 0x4e42a780170b1d 0x98401f85888093) (w 0x5840af81b10092 0x8540e1863708ee 0x162201fc33b0416 0xa4414a8279095e)) (q (w 0xfc20883f70782 0x12d4055802d0082 0x1104104821303a2 0x1fc01186d70c2e) (w 0xb3c035807100fa 0x170428784a3059a 0x13fc28285f109c6 0xf9c1f485670a02)))) (q (q (q (w 0xa4000801b05b6 0xb0c167403f8142 0x1562118590809f 0x152027c261009d) (w 0x177a02ac41f09e6 0xfa02ec33b0562 0x18f201fc01b00aa 0x354030c54b03a2)) (q (w 0x8c05680030412 0x1ac038807d00fe 0x143c26c82cd059e 0x13fc28285f10b82) (w 0xf9c1f485670a02 0xa4000801b05b6 0x169a032c03f0142 0xfc03280698842))) (q (q (w 0x1b6a01fc01d0036 0xcec12a804907ea 0x69c021855a8093 0x10dc279404384da) (w 0x12401a809b0086 0xb6c127824d04c2 0x177a01ac023058e 0x10e19d805d086e)) (q (w 0xb3c0e880350396 0x13fc2f885c10a1e 0xb6c1f485670a02 0xfc01480010036) (w 0x5e00b8550806b 0xd600d80550069 0x1642024c557034d 0xd400e4017802e))))) (q (q (q (q (w 0x16c0088158803b 0x26c05080030c0e 0x5bc17e830308ea 0x98417780310092) (w 0xf9c136824f049a 0x17c400e803f058e 0xb3c011825d0a02 0xb6c1f484ff0b82)) (q (w 0x16ca008c0290ace 0xb02018c59d013a 0x84c209815f02c2 0x15941058217043a) (w 0x20c00486250c46 0x154408080ad0112 0xd417e85a6806b 0xa4c1f380310b22))) (q (q (w 0x198c2d3403184ba 0x440e882db0062 0x17c42e0850f059e 0xb6c1f4850109fe) (w 0xfc01480010036 0x7400d8069003a 0x1642008c001002a 0xfa40e8841f09e6)) (q (w 0x416d85f10a02 0xf0c06b82f6802b 0x73415b80c707ee 0x143c03882c90496) (w 0x17041678023093e 0x10a00ec2db0596 0x742a4810303a2 0x1b5c1678023025a)))) (q (q (q (w 0xfa42b384ff0b82 0x1ac0eb80290036 0xb6c00a82cb00fa 0x5a00ec0010022) (w 0xb2c03e801d0846 0x4008801b002a 0x184056401585b6 0x17f40c8806b00fa)) (q (w 0x54034800107ce 0x14ec00880290036 0x9c2ba800103ae 0x4608085fe8003) (w 0x561d282e707dd 0x7e200bc2e70ba9 0x63c156401b87be 0xd5415281c3003b))) (q (q (w 0x17fa013c139013a 0x16da014c1070872 0xc0c22540318002 0x23c0be403589ea) (w 0xf7c0d58635010e 0x57c0338008807f 0x19d4162811906b2 0x4dc32986970d3a)) (q (w 0x1442c281870392 0x10e0d5803107be 0x1ba2024c0dd0c6d 0x10cc378405581e2) (w 0x10e021858280b7 0xe6c2e2801d0955 0xf7c0e483d70386 0xe6c332401d8272)))))) (q (q (q (q (q (w 0x18608d867c80bb 0x140a032c02d04e9 0x19f40af4067840e 0x12e086804a80d3) (w 0x7d40dd862f00d1 0x1a60a981570302 0x1b608f80450746 0xd2a038c2eb0d6d)) (q (w 0xa2414b83510672 0x1fe2568401050e 0x2061cc83af0d65 0xc0c27a85f309b5) (w 0x1a2042c5510b22 0x10cc00b4069823e 0x23635782c8810f 0xfb2047c18f03c1))) (q (q (w 0x26e1ef85a705d6 0x28e14d82f90621 0x1752056c3a505e1 0xdc02640af85da) (w 0x2c61d084c0809b 0x8dc25f85f10195 0xd4c12682d9099e 0xb340db83608167)) (q (w 0x2d62f884e3078e 0xdaa05cc2270629 0x2f609082590796 0x2fe1cd83a50b35) (w 0xb7a063c07d0069 0x179416f40cb8bb2 0x7a416040cd849a 0x3ac00f82130df6)))) (q (q (q (w 0x1baa067c1a30826 0x712068c25b0476 0x1592069c22302b6 0xe841f540d5863e) (w 0x30606086b081af 0x30206cc39b0b65 0x11c417140c18202 0x8940ce824481b7)) (q (w 0xa42a740c18182 0x442a6402980ba 0x14dc057859881bf 0x3841d083f081c3) (w 0x10bc2d840e18ba2 0x302073c3f10742 0x8ec37f40c18202 0x3440aa40f38c46))) (q (q (w 0x18cc1e281b881a3 0x3ee16684b901eb 0x1e607c837f00f1 0xbc01980370925) (w 0x18c2f880a5059a 0xc1426384bf08ca 0x25c03b8057056a 0xc421985a6805f)) (q (w 0xc418e86768067 0xaec13b40378066 0x16cc292802d04c2 0x7407b80ab0b3a) (w 0x15442b280f10d22 0xb0420a402d8a76 0xc6410986fb03d2 0x7e075801f0422))))) (q (q (q (q (w 0x13ac2698517005a 0x130c2e084490942 0x16cc30e865b059e 0x15e29d801d07be) (w 0xcc0188429083e 0x10c03e806b006e 0x18e01884350b22 0x6c437f84a90d4d)) (q (w 0x4dc2d781c90742 0x242ce80cd0c46 0x224041861d0b66 0x154402b83df003a) (w 0x107c02180c70a76 0xdc01980310852 0xc421a859100c6 0x10c0e780310cee))) (q (q (w 0x14ea019c0310d0e 0xcc03b80378136 0x15e0188043063a 0xc2031c6bb0b49) (w 0x1dc041c033006e 0xf2403f40898086 0xfb42cb830706b6 0x1fe2e880af01c2)) (q (w 0xb204dc0d90981 0xb7c26184a10816 0x13ac2698517003e 0xb7c26185c10892) (w 0xc4212809b04c2 0x1dc03e806b0066 0x7e04480570086 0xcc01880af0b39)))) (q (q (q (w 0x10c03b853b003e 0x10c0e78082803f 0x15e05885ae805b 0xf7c2d380150b39) (w 0x15c066809a802b 0xc74018801f0066 0x18742ce401f805a 0x73c041c3df0a76)) (q (w 0x7e0218031003e 0x1302044c5d10c31 0x138c04640a5817e 0x2cc25f83f30be2) (w 0x2be1a9824d099e 0x138c05a83f30119 0x11cc010408d8be2 0x25404c823d09d2))) (q (q (w 0xd4c0578117011a 0x98403b8163049a 0x34c06a82de812b 0xd4c04685b9097e) (w 0x15e04d8057049a 0xb204cc2f10c31 0xcc018804300ae 0x20c018401f803e)) (q (w 0x7e02181cf003e 0x23424e80650155 0xb61308353049a 0x232032c0df0b19) (w 0x192046c353049a 0x126425f808d0162 0x26c18e826105be 0x8415c80da8137)))))))) (q (q (q (q (q (q (q (w 0x12fc274827305be 0x2bc126808d093a 0xcc021814506a6 0xc4c065402184c2) (w 0x16c403284ef0cc6 0x8601980430042 0x106415786370779 0x59411084cd07f2)) (q (w 0xe8401085b50b1e 0x9b404c809b0982 0xcc01b833b00ba 0x115419e40218086) (w 0x198c28e831f0be2 0x38c084855d0606 0x4415880790a92 0x18641d282f10b12))) (q (q (w 0xdc19d80210982 0x1862010c0330086 0xcec032c4c1015a 0xd2404740998142) (w 0x10bc37b841b09ae 0x5c2d083f907b6 0x26e0588560811f 0x1534071802f0a41)) (q (w 0x26c05882b1021e 0x28403282030122 0x98416784bf011a 0xf2406b85ae805f) (w 0xb2c17d802f080a 0xb3c25f85f1011a 0x26a017c26100ee 0xcac0298145012a)))) (q (q (q (w 0x2640328015005e 0xcc01080a10086 0x14e04a85f4805f 0xf9c01785890982) (w 0x10c0328017028a 0xbe01980210142 0x148c04b824d0099 0x130408785630e02)) (q (w 0x163c052800f0052 0x3e050806500ba 0x23c30c83450561 0x6141a284ee8053) (w 0x13041d085b101ce 0x1940a28029012a 0x1622014c00f0142 0xbc260802900a6))) (q (q (w 0xf9c0328017001e 0xcc01080a1028a 0x60c284400f8086 0x80c02d40178486) (w 0x1c41e483dd0a9e 0x153c362854c8043 0x152414c854e8053 0x1af4176859c805f)) (q (w 0xe4231403387be 0x137c17d85250576 0x15441018101053e 0x1f4019806b06b6) (w 0x1361ca85b28087 0x130402180538b5e 0x169c00785750a76 0x8629d807d0042))))) (q (q (q (q (w 0x1492021c2bb0cd1 0x10c1fe8551020a 0x2dc22b809e8087 0xeac17b84ed00be) (w 0x3140cf828f001a 0x100c20482fb0086 0xea40b483c103ce 0x44c252866701ea)) (q (w 0x12cc25d844d0676 0xb3425b84e50942 0x66c1318575049a 0x1704250865905a2) (w 0x93416684b3096e 0x1302006c033063a 0x169a006c00d00a6 0x3403183dd00e2))) (q (q (w 0x36007853b0042 0x1af4010c2ed074d 0xd6c019c4c107be 0xe7c2ce404386de) (w 0xce1b784c10066 0x12a41d686e706d9 0x404121821701ba 0x16bc2a882030c96)) (q (w 0x17c425080070492 0xb7c2ba84bf0986 0xc74021803304c2 0x1f4006800f0a76) (w 0x1b9c0b8804e800f 0x157c1d680390656 0x87c06e851f0952 0x168c12184df042e)))) (q (q (q (w 0x152c01682030c96 0x1af403885cf0ae2 0x1f400386cd07be 0x14ec0da83e700d6) (w 0xca003c00d001e 0x40400b402d801e 0xbec2a882030c96 0xb413084990886)) (q (w 0x1e003800d0a76 0x14ec00386bb0b4d 0x1b4c10d40078b22 0x86c0b68602801b) (w 0x40417682430b42 0xbc35e82030c96 0x841f5401782ca 0x5e00b836f0d7a))) (q (q (w 0x80c010c1010ce5 0xbb42d085490da6 0xeba00bc6bd002e 0x10140b6839f061e) (w 0x80c32585db07e2 0xf6c2d0855505da 0x129200bc0170792 0x174c1d482fb0c62)) (q (w 0x1062016c24d0c06 0xbe2e6821b0772 0xfe410082030a9e 0x192c0b680808067) (w 0x10e30185430073 0x10c01680390051 0x84014402d8c06 0x180c01683ad06b6)))))) (q (q (q (q (q (w 0xbe428540298066 0x1b4c01083110436 0xfac1cc85d3074e 0x80c2a8402180e2) (w 0x16e4014836f0042 0x3c03e801704da 0xbe4289402d87be 0xe642e980338622)) (q (w 0x804017403987f2 0xbb4038859b0072 0xa02021c3f90d7a 0x174c188828b05f2) (w 0x62a027c3f90732 0x804029c5cd0436 0xfe4021836f009e 0x1af403882ed0b42))) (q (q (w 0x5e1ef8017018a 0x10e126811301f5 0x8041fc802f0b59 0x15ca026c3eb009a) (w 0x8040268043005e 0xa4062803903ce 0x14a014c3f900e2 0xdbc010820107f2)) (q (w 0x5c2dc802904da 0x14ec1ef800f005a 0xabc2854007800e 0x164200bc3f90832) (w 0x13ec0de4007800e 0x862c180750382 0x7040de83650c29 0x861f580210b06)))) (q (q (q (w 0x84014c1fd0b05 0xec2c1402187be 0xff40d68698805b 0xb42c1869b02be) (w 0xfac12182470306 0xf7c35e80a90052 0x1c00780210a76 0xf5405d40078b22)) (q (w 0x1a1c003402187ae 0xa621a86d4800f 0x28401482f10d79 0x15d2014c33b000e) (w 0x1c007802d83a6 0x56c0a181c8805f 0xec094850d000a 0x10d40fe81ab0d56))) (q (q (w 0xbc41cf8583000b 0xa401783ed07d6 0x1c050800f0676 0xe7c0024029886a) (w 0xfb42bf82f10daa 0xb41ba843507d6 0x1c050800f0052 0xfaa002c59107be)) (q (w 0x16440028383086a 0xbe4146400587be 0x3e06e8486800f 0x1401840298402) (w 0xbe0b580dc805b 0xc6080808b09c1 0xbe121802f048d 0x173406e86410279))))) (q (q (q (q (w 0xbe1ab802f0402 0x57c135813f06f9 0xee00285b68073 0x1141f2813901a1) (w 0x964092836a8087 0x3740ce8240809b 0x7542ba404f8016 0x16e1c7857480a7)) (q (w 0xea02ec49b0add 0x6c413d405f80a6 0x4e40aa825b0472 0x8c2032c38303de) (w 0x2c1ae81b307ca 0xf4020838d0012 0x2e2058065008a 0x17a01ec10d03dd))) (q (q (w 0xb401d853b0016 0x10612d81548017 0x1672032c10d005d 0x4d40208071808a) (w 0x17c005820103e6 0x2e29d802d0706 0x169402fc4210c15 0xac4008810d0a9e)) (q (w 0x14c03c85630656 0x2e29d803b0016 0x342858017000d 0xf842e986030536) (w 0xda2003c05b0b72 0x16e400685cd0772 0x272003c00700b6 0x12cc2e082cf04ba)))) (q (q (q (w 0x15442b28663063e 0x1bdc08685a7071a 0x5e03c85b90182 0x174c28582f9037d) (w 0x16e4006c3e1001a 0x169a03ac0790676 0x16aa03bc5b9082e 0x434006403d807a)) (q (w 0x1d401e80790dee 0xdea00bc017001b 0xd5c2d083e10772 0x5440aa812b008a) (w 0x173412d81350026 0x1c00b820103e6 0x2c2d981b50706 0x2e01d802d0a76))) (q (q (w 0x38c009c0730c59 0x1084181831d005e 0xc42a8805b0706 0x5c03285a6802f) (w 0x14ec2c1805b0706 0x5e005803b005a 0xbe1ab8061009d 0x154418180e90025)) (q (w 0xc7421080138aca 0x12c03c80310b4e 0x2c01d85830a76 0x16ca00bc5b3002e) (w 0x28c3014007800e 0xc42dc85e1014e 0x16b2018c5830096 0x166c2c0806d0992))))))) (q (q (q (q (q (w 0x15f40228154807b 0x7cc0fe825b026a 0x1c01e80310402 0xe0c0058017008e) (w 0xe32003c03b005a 0x2e2058383005e 0x2c1c6800d0a75 0x9b41c985750cd6)) (q (w 0x2c014866a8017 0x1e01d802d000e 0xf3c0d680390011 0x172a005c5bf098a) (w 0xc7400580130432 0x16e421b841f0b4e 0x1740268123085a 0x160c1c1805b06ae))) (q (q (w 0xffc00c400b80a6 0xd5c005820103fa 0xe0c02d853b0b66 0x2e003803b005a) (w 0x14cc003842d004d 0x10c1c6400d8016 0x18400740138706 0xe0c009800f86ae)) (q (w 0x2c003803b001a 0x15d2003c5b3005a 0xe4c335838d001e 0xe0c01d800704da) (w 0x17c2d34007805a 0xac4008810d0aa2 0x1594036832b0b06 0x2e03c859d0b5e)))) (q (q (q (w 0x180c2e9829b0065 0x1dc1fc80c10676 0x14ec2ba800b0b72 0x30c05e80928017) (w 0x6c402c81c70056 0x189c12d81a107fa 0x11407c8025043e 0x4040d4400d80da)) (q (w 0x342b2860b0aa2 0x1b418e858301e6 0x15d429d85af0b4e 0x107c21b86ad0b3a) (w 0xe0c1c583850016 0x1c002803b0002 0x1140988040800b 0x7cc2e6859d0aea))) (q (q (w 0x1429d80010706 0x1c01d80010716 0xec1c48000800b 0x9ea002c007000a) (w 0x6ac09c86f301ba 0x2e0eb8582800f 0x1c006c4c90b5d 0x2c0008575058a)) (q (w 0x1e002803b03be 0x8042e680490ae9 0x1401d800703be 0x167c0af40058b22) (w 0x2e0318538800f 0x1a007c227090d 0x1e20383ad044e 0x462c186890009))))) (q (q (q (w 0x1a009c2d70069 0x19dc260400783ee 0x660ec8004802f 0x1a5411483ad0d65) (w 0xf7c21481c702e6 0x442dc80258356 0xa60fd80e4804f 0x14a431a866f02b9)) (q (w 0xae0d583df0026 0x1542016c0130a91 0x1429d86430026 0x1adc2d3402f8032) (w 0xf7c01780190ba2 0xbe2ba80270022 0xa636581470051 0x502018c0850b4d))) (q (q (w 0x3c0fc81c90d16 0xac29a400f8356 0x154418e86c08057 0xce205817b0b4e) (w 0xc7407683030bf1 0x5ec2d385510b66 0x98433d40358816 0x16ba014c24d0052)) (q (w 0x9342d740318062 0x44403380308073 0x143c20883c10c66 0x5ec11980e50966) (w 0xe42d780050816 0x63 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,991336),(1,1106912743459221716996),(2,720960),(3,9224403482127400951965),(5,1121522757898338328),(6,126459139006569),(7,76775866384050296880095385),(8,12080971864),(9,572010483352313876),(10,136900539842632),(11,16712007806),(12,5905915929),(13,1144051207436148884),(14,139654688727209),(15,92915712589889),(16,1022404537124814995),(18,140204444131496),(19,136900472979544),(20,31435871794171488485318676),(21,5050891987313940085640752317792276),(22,60452046936892939937783828),(23,9187235219421358784532),(24,310374740687272842623244740592588340838420),(25,8264843976388643397652),(26,69521499471817566189068353),(27,140754199248920),(31,136901345747101),(40,15503630505),(42,6235715655576512004231),(43,5192913403756156674559746998083637),(48,1044961022799356073),(52,1044961019779424392),(56,92919001325640),(63,42540448213701857782451774804990328856),(65,136900539645976),(67,136904298799273),(68,9445854428023646388248),(92,136900741767327),(100,17114243220),(103,4259921471762197755013164362426084992282435615),(138,136902687924377),(189,139653010169921),(202,1819489987478298665),(237,11275280449),(252,1144049558168707220),(265,14093889002891697938463),(286,222652312633348),(431,17114800360),(435,761196308493181061),(442,1843368),(456,125351372595241),(545,572010485164589076),(548,3514711),(551,38689205319407381657157654),(583,3547457),(586,12080840725),(608,17181909224),(613,12080586817),(634,1585336894332870685),(635,136904701681880),(647,3383679),(706,16711663797),(736,3383639),(744,977347096280104984),(747,54407307126829604659429416),(753,38690312137562603112677408),(760,3416405),(776,16712007896),(782,1121531560635736217),(801,12147990681),(812,1540300898059354182),(821,126451958227017),(827,17249017982),(850,1540287703718494281),(861,16711950489),(862,136905708208321),(863,38689205319405178875781140),(865,106390194929467784755159071),(878,17114800344),(886,1153058409375604889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s801070,get4 s801070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s801070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0xc74195800f0abd 0x82c2c2400f8816 0xac00780318062 0xe4400c823307ba) (w 0x168a007c00506ea 0xc2005c00b0052 0x3c29d800b063a 0x2e1ba80190722)) (q (w 0xbc400286430065 0x2c1ba826d09ee 0x1432180348017 0x641ba800b0a76) (w 0x44013802f0aea 0x3e05080828017 0x130400cc383003d 0xff4030815e804f))) (q (q (w 0x12003c00707a2 0x10cc2604029839e 0x1c0ad80b88057 0xa60148582800f) (w 0xbe1ef861d0a75 0x1842014c0290105 0xa400540318ba2 0x1400c80168053)) (q (w 0xfc35f8550802f 0x3bc0028425063a 0x5600b8015000a 0xce2d081150a7d) (w 0xbc29986430059 0xd7c00a80310066 0x2c01480050032 0x5e00b800a802b)))) (q (q (q (w 0xe1c014c01d0b65 0x1c2b2402d8816 0x134c16682710d86 0x12fc2e082fb0be2) (w 0x16cc13086a50886 0xc740098551003a 0x102c0bd80190b4e 0xac01685af000a)) (q (w 0x1400f80050032 0x1e0058015002e 0xdd4005c2d70b4d 0x21c29a4013800e) (w 0xe9401840158a66 0x4c16e8597002f 0x4e00382d705b2 0xb6400984330111))) (q (q (w 0x1e00382dd05ae 0x16da009c0870b4d 0x76429e4007800e 0xb7416b8534803b) (w 0x6e035801a8057 0x4401580050466 0x42015c0070056 0x1af4003806b03f2)) (q (w 0x2c01582ed07be 0x4411981f88057 0xf7c003806b000a 0xb5c16c8596805b) (w 0xae015802d005f 0xb5c002801d0aed 0xb616b8010803b 0x84410981950469))))) (q (q (q (q (w 0x143c0118003047a 0x134c2f1844f091e 0x3b418181e709ba 0x6f403d806f09ea) (w 0x1ac32181ab0aa6 0x14212831d000e 0x7401680a105ae 0xac2bb85a90b76)) (q (w 0x1c03580c88007 0x7600182d70022 0x742d480250021 0xe1ba800b0006) (w 0x2e00180270009 0x454008c495000d 0x15c01b401d8006 0x284260800f0706))) (q (q (w 0x3e00180110cee 0xa200ec01d0b39 0x8e00780030816 0x2e4004802100c1) (w 0x26078805506ce 0x242b28211019d 0x170422484d30a2e 0x169c2a8831d0cb2)) (q (w 0x8c13083870b5e 0x14008800300d6 0x107c007800700fa 0x7c1c1801d0016) (w 0x262c180050006 0x2421980190dd9 0x260018011000a 0x1fc2198017005d)))) (q (q (q (w 0xb6436e85d700fa 0x28400482d505ae 0xc0a280070022 0x8cc00d80068013) (w 0x64004835f000a 0xba003c003000a 0xb6400a80130d76 0xc00382dd05ae)) (q (w 0x76c00240038b6e 0x12003c00305b6 0x2600182db0996 0x34005c00700a2) (w 0x14ea006c0030002 0x1403481dd00e2 0x34003838305b6 0xc000866b0012))) (w 0x16 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h42 h43 h56 h58 h59 h62 h75 h81 h91 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u126 := (R (R (R Z4163 u56 56) u62 62) u120 120)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801070 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z1541 126),(R u126 (R Z3205 u122 122) 126),(R u1 Z5 1)⟩,⟨Z480,Z1869,Z3564,Z480⟩,⟨Z815,(R u42 Z2340 42),Z3859,Z815⟩,⟨(R u85 Z1156 85),Z2646,Z4043,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1586 91),Z3270,(R u1 Z102 1)⟩,⟨Z565,Z1957,Z3656,Z565⟩,⟨Z925,Z2392,Z3910,Z925⟩,⟨Z1219,Z2688,Z4113,Z1219⟩⟩,⟨⟨Z181,(R Z1654 u92 92),Z3321,Z181⟩,⟨Z654,Z2046,Z3719,Z654⟩,⟨(R u91 Z982 91),Z2460,Z3940,(R u91 Z982 91)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u57 Z2923 57),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z420 1),(R u43 Z1773 43),Z3432,(R u1 Z420 1)⟩,⟨(R Z775 u75 75),(R u43 Z2229 43),Z3775,(R Z775 u75 75)⟩,⟨Z1076,(R Z2565 u58 58),Z3973,Z1076⟩,⟨(R u85 Z1475 85),(R u121 Z3036 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u126 Z1546 126),(R u126 (R Z3210 u122 122) 126),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z496,(R u101 Z1891 101),Z3614,Z496⟩,⟨Z820,(R u126 Z2358 126),Z3866,Z820⟩,⟨(R u85 Z1167 85),Z2655,Z4067,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1592 91),(R u126 Z3291 126),(R u65 Z130 65)⟩,⟨Z604,(R u37 Z1970 37),Z3665,Z604⟩,⟨(R Z932 u81 81),(R u43 Z2400 43),Z3918,(R Z932 u81 81)⟩,⟨(R u57 Z1245 57),Z2753,Z4138,(R u57 Z1245 57)⟩⟩,⟨⟨Z288,Z1712,Z3328,Z288⟩,⟨Z702,(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3733,Z702⟩,⟨Z1021,Z2474,Z3949,Z1021⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u121 Z2935 121),(R (R u91 (R Z1391 u75 75) 91) u92 92),(R (R u91 (R Z1391 u75 75) 91) u92 92)⟩⟩,⟨⟨(R Z455 u75 75),(R Z1788 u33 33),Z3449,(R Z455 u75 75)⟩,⟨Z781,Z2267,Z3786,Z781⟩,⟨(R u21 Z1085 21),(R Z2589 u122 122),Z3980,(R u21 Z1085 21)⟩,⟨Z1511,(R (R Z3073 u58 58) u59 59),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1563,(R Z3234 u59 59),(R u65 Z63 65)⟩,⟨(R Z507 u106 106),(R u37 Z1907 37),Z3620,(R Z507 u106 106)⟩,⟨Z883,(R Z2377 u106 106),Z3881,Z883⟩,⟨(R u85 Z1171 85),Z2663,(R (R Z4075 u56 56) u120 120),(R u85 Z1171 85)⟩⟩,⟨⟨Z151,Z1603,Z3300,Z151⟩,⟨(R (R Z616 u75 75) u92 92),(R u101 Z2000 101),Z3690,(R (R Z616 u75 75) u92 92)⟩,⟨(R u91 Z967 91),Z2416,Z3925,(R u91 Z967 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2823,Z4147,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R Z349 u69 69),(R u42 Z1729 42),Z3385,(R Z349 u69 69)⟩,⟨Z723,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3756,Z723⟩,⟨(R Z1037 u92 92),Z2487,(R (R Z3957 u56 56) u120 120),(R Z1037 u92 92)⟩,⟨(R u28 Z1407 28),(R u121 Z2939 121),(R u28 Z1407 28),(R u28 Z1407 28)⟩⟩,⟨⟨(R u42 Z469 42),Z1830,Z3501,(R u42 Z469 42)⟩,⟨Z804,(R (R Z2271 u106 106) u107 107),Z3821,Z804⟩,⟨(R u85 Z1108 85),(R Z2615 u59 59),Z4025,(R u85 Z1108 85)⟩,⟨Z1529,(R (R Z3104 u92 92) u122 122),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1582,Z3259,(R u65 Z71 65)⟩,⟨(R u43 Z521 43),(R u101 Z1937 101),Z3645,(R u43 Z521 43)⟩,⟨Z920,Z2386,Z3886,Z920⟩,⟨Z1196,Z2681,Z4106,Z1196⟩⟩,⟨⟨Z160,Z1640,Z3309,Z160⟩,⟨(R Z643 u5 5),Z2022,Z3713,(R Z643 u5 5)⟩,⟨(R u91 Z971 91),(R Z2434 u107 107),Z3933,(R u91 Z971 91)⟩,⟨(R Z1313 u58 58),Z2850,(R (R Z4164 u56 56) u120 120),(R Z1313 u58 58)⟩⟩,⟨⟨Z402,Z1754,Z3424,Z402⟩,⟨Z747,(R u43 (R u42 Z2225 42) 43),Z3762,Z747⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3964,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u28 Z1411 28),(R (R u121 Z2945 121) u122 122),(R u28 Z1411 28),(R u28 Z1411 28)⟩⟩,⟨⟨Z476,Z1844,Z3524,Z476⟩,⟨Z809,(R u101 Z2304 101),Z3833,Z809⟩,⟨(R u85 Z1112 85),Z2627,Z4033,(R u85 Z1112 85)⟩,⟨Z1537,(R u126 (R u121 Z3132 121) 126),Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u126 Z1542 126),(R u126 (R Z3206 u122 122) 126),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z486,(R u37 Z1875 37),Z3569,Z486⟩,⟨Z816,(R u42 Z2342 42),Z3861,Z816⟩,⟨(R u85 Z1157 85),Z2647,(R (R Z4046 u56 56) u120 120),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1587,Z3271,(R u1 Z103 1)⟩,⟨Z566,(R u37 Z1959 37),Z3658,Z566⟩,⟨Z927,(R u43 Z2394 43),Z3911,Z927⟩,⟨Z1222,Z2689,Z4133,Z1222⟩⟩,⟨⟨Z184,(R Z1655 u92 92),Z3322,Z184⟩,⟨Z656,Z2052,Z3721,Z656⟩,⟨(R Z985 u81 81),Z2465,Z3943,(R Z985 u81 81)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u57 Z2925 57),(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R u91 (R Z1388 u75 75) 91) u92 92)⟩⟩,⟨⟨(R Z429 u41 41),(R u43 Z1774 43),Z3433,(R Z429 u41 41)⟩,⟨Z777,(R u43 Z2231 43),Z3776,Z777⟩,⟨(R u21 Z1077 21),(R Z2567 u58 58),Z3974,(R u21 Z1077 21)⟩,⟨(R u85 Z1488 85),(R u121 (R u91 Z3038 91) 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1553,Z3211,(R u1 Z37 1)⟩,⟨Z497,(R u101 Z1895 101),Z3615,Z497⟩,⟨Z821,(R u126 Z2369 126),Z3868,Z821⟩,⟨(R u85 Z1168 85),Z2656,Z4070,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z139 u75 75),(R u91 Z1596 91),(R u126 Z3293 126),(R Z139 u75 75)⟩,⟨(R (R Z612 u75 75) u92 92),(R u37 Z1972 37),Z3668,(R (R Z612 u75 75) u92 92)⟩,⟨(R Z934 u81 81),(R u43 Z2401 43),Z3919,(R Z934 u81 81)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z2777 u53 53) u56 56) u62 62),Z4140,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R Z296 u69 69),(R u42 Z1723 42),Z3331,(R Z296 u69 69)⟩,⟨Z710,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3742,Z710⟩,⟨Z1022,Z2482,Z3952,Z1022⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u121 Z2936 121),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R (R u91 (R Z1392 u75 75) 91) u92 92)⟩⟩,⟨⟨Z459,Z1801,Z3460,Z459⟩,⟨Z787,Z2268,Z3789,Z787⟩,⟨(R u85 Z1103 85),(R Z2591 u122 122),Z4017,(R u85 Z1103 85)⟩,⟨Z1514,(R (R Z3100 u92 92) u122 122),Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1569,(R Z3236 u59 59),(R u65 Z64 65)⟩,⟨(R Z510 u106 106),(R u37 Z1910 37),Z3632,(R Z510 u106 106)⟩,⟨Z898,Z2382,Z3882,Z898⟩,⟨Z1182,Z2667,Z4076,Z1182⟩⟩,⟨⟨Z152,Z1606,(R u126 Z3302 126),Z152⟩,⟨(R Z617 u92 92),Z2011,Z3707,(R Z617 u92 92)⟩,⟨Z968,Z2418,Z3928,Z968⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2824,(R (R Z4150 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R Z350 u69 69),(R u42 Z1732 42),Z3410,(R Z350 u69 69)⟩,⟨Z724,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3758,Z724⟩,⟨(R Z1039 u92 92),(R u57 Z2490 57),Z3958,(R Z1039 u92 92)⟩,⟨(R u28 Z1408 28),(R u121 Z2941 121),(R u28 Z1408 28),(R u28 Z1408 28)⟩⟩,⟨⟨(R u42 Z472 42),Z1839,Z3505,(R u42 Z472 42)⟩,⟨Z806,(R (R Z2272 u106 106) u107 107),Z3822,Z806⟩,⟨(R u85 Z1109 85),(R Z2616 u59 59),Z4027,(R u85 Z1109 85)⟩,⟨(R u126 Z1530 126),Z3105,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨Z88,Z1583,Z3260,Z88⟩,⟨(R u43 Z525 43),(R u101 Z1939 101),Z3652,(R u43 Z525 43)⟩,⟨Z922,(R u43 Z2387 43),Z3903,Z922⟩,⟨(R Z1205 u56 56),Z2682,Z4107,(R Z1205 u56 56)⟩⟩,⟨⟨Z161,Z1641,Z3317,Z161⟩,⟨Z645,Z2029,Z3715,Z645⟩,⟨(R u91 Z979 91),Z2435,(R (R Z3936 u56 56) u120 120),(R u91 Z979 91)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z2854 u117 117) u120 120),Z4166,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z406,(R (R Z1763 u97 97) u106 106),Z3425,Z406⟩,⟨Z748,(R u43 (R u42 Z2226 42) 43),Z3763,Z748⟩,⟨(R u85 Z1060 85),Z2541,Z3966,(R u85 Z1060 85)⟩,⟨(R u28 Z1412 28),(R u121 Z3026 121),(R u28 Z1412 28),(R u28 Z1412 28)⟩⟩,⟨⟨(R u42 Z477 42),Z1865,Z3525,(R u42 Z477 42)⟩,⟨Z810,Z2329,Z3835,Z810⟩,⟨(R u21 Z1133 21),Z2642,Z4035,(R u21 Z1133 21)⟩,⟨Z1538,(R u126 (R u121 Z3137 121) 126),Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z1544 126),(R u126 (R Z3207 u122 122) 126),(R u65 Z19 65)⟩,⟨Z488,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3570,Z488⟩,⟨Z817,(R u42 Z2347 42),Z3863,Z817⟩,⟨(R u85 Z1159 85),Z2649,Z4047,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1588,Z3274,(R u65 Z117 65)⟩,⟨Z587,(R u37 Z1961 37),Z3661,Z587⟩,⟨Z929,(R u43 Z2395 43),(R (R Z3914 u56 56) u120 120),Z929⟩,⟨Z1225,Z2693,Z4134,Z1225⟩⟩,⟨⟨Z187,(R Z1657 u92 92),Z3325,Z187⟩,⟨Z671,Z2055,Z3722,Z671⟩,⟨Z989,Z2468,Z3944,Z989⟩,⟨(R (R u91 Z1389 91) u92 92),(R u57 Z2927 57),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R u43 Z1782 43),Z3439,(R u65 Z437 65)⟩,⟨Z778,(R u42 Z2234 42),Z3780,Z778⟩,⟨(R u21 Z1080 21),Z2580,(R (R Z3977 u56 56) u120 120),(R u21 Z1080 21)⟩,⟨Z1496,(R u121 (R u91 Z3040 91) 121),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1557,Z3226,(R u1 Z43 1)⟩,⟨Z499,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3618,Z499⟩,⟨Z822,(R u126 Z2371 126),Z3875,Z822⟩,⟨(R u85 Z1169 85),Z2661,Z4071,(R u85 Z1169 85)⟩⟩,⟨⟨Z141,(R u91 Z1597 91),(R u126 Z3294 126),Z141⟩,⟨(R (R Z614 u75 75) u92 92),(R u101 Z1996 101),Z3670,(R (R Z614 u75 75) u92 92)⟩,⟨Z936,Z2406,Z3922,Z936⟩,⟨(R u121 Z1268 121),(R u126 Z2797 126),Z4141,(R u121 Z1268 121)⟩⟩,⟨⟨Z300,(R u42 Z1726 42),Z3339,Z300⟩,⟨Z718,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3746,Z718⟩,⟨Z1031,Z2483,Z3953,Z1031⟩,⟨(R u28 Z1405 28),(R u121 Z2937 121),(R u28 Z1405 28),(R u28 Z1405 28)⟩⟩,⟨⟨Z465,Z1818,Z3463,Z465⟩,⟨Z793,Z2269,Z3810,Z793⟩,⟨(R u85 Z1106 85),(R Z2592 u122 122),Z4019,(R u85 Z1106 85)⟩,⟨Z1517,(R (R Z3101 u92 92) u122 122),Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1573,(R Z3237 u59 59),(R u65 Z65 65)⟩,⟨(R u43 Z516 43),(R u37 Z1913 37),Z3635,(R u43 Z516 43)⟩,⟨Z901,(R u43 Z2383 43),Z3883,Z901⟩,⟨Z1187,Z2675,Z4078,Z1187⟩⟩,⟨⟨Z158,Z1630,(R u126 Z3303 126),Z158⟩,⟨Z619,Z2016,Z3708,Z619⟩,⟨Z969,Z2428,Z3931,Z969⟩,⟨Z1288,(R (R Z2829 u53 53) u56 56),Z4153,Z1288⟩⟩,⟨⟨Z363,(R Z1735 u33 33),Z3412,Z363⟩,⟨Z730,Z2223,Z3759,Z730⟩,⟨(R Z1040 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3960,(R Z1040 u92 92)⟩,⟨(R u28 Z1409 28),(R u121 Z2942 121),(R u28 Z1409 28),(R u28 Z1409 28)⟩⟩,⟨⟨(R u42 Z474 42),Z1842,Z3519,(R u42 Z474 42)⟩,⟨Z807,(R u37 Z2278 37),Z3823,Z807⟩,⟨(R u85 Z1110 85),(R Z2618 u59 59),(R (R Z4030 u56 56) u120 120),(R u85 Z1110 85)⟩,⟨(R u126 Z1533 126),(R u57 Z3117 57),(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u91 Z1584 91),Z3263,(R u1 Z90 1)⟩,⟨(R u43 Z530 43),(R u101 Z1940 101),Z3653,(R u43 Z530 43)⟩,⟨Z923,(R u43 Z2388 43),Z3906,Z923⟩,⟨Z1213,Z2683,(R (R Z4110 u56 56) u120 120),Z1213⟩⟩,⟨⟨Z175,Z1647,Z3318,Z175⟩,⟨Z647,(R Z2034 u56 56),Z3716,Z647⟩,⟨(R u91 Z980 91),Z2457,Z3937,(R u91 Z980 91)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2855 u117 117) u120 120),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),Z1765,Z3427,(R u1 Z408 1)⟩,⟨Z749,(R u43 (R u42 Z2227 42) 43),Z3764,Z749⟩,⟨(R u85 Z1062 85),(R Z2562 u58 58),Z3969,(R u85 Z1062 85)⟩,⟨(R u28 Z1413 28),(R u121 Z3027 121),(R u28 Z1413 28),(R u28 Z1413 28)⟩⟩,⟨⟨(R u42 Z478 42),Z1866,Z3546,(R u42 Z478 42)⟩,⟨Z812,(R u42 Z2330 42),Z3854,Z812⟩,⟨(R u21 Z1142 21),Z2644,Z4038,(R u21 Z1142 21)⟩,⟨(R u126 Z1539 126),(R u126 (R u121 Z3138 121) 126),(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z1545 126),(R u126 (R Z3209 u122 122) 126),(R u65 Z25 65)⟩,⟨Z491,(R u101 Z1889 101),Z3613,Z491⟩,⟨Z819,(R Z2353 u62 62),Z3864,Z819⟩,⟨(R u85 Z1166 85),Z2650,Z4049,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1591 91),Z3283,(R u65 Z126 65)⟩,⟨Z602,(R u37 Z1969 37),Z3663,Z602⟩,⟨(R Z930 u81 81),(R u43 Z2399 43),Z3915,(R Z930 u81 81)⟩,⟨(R Z1231 u120 120),(R Z2696 u120 120),(R (R Z4137 u56 56) u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z287,(R Z1658 u92 92),Z3327,Z287⟩,⟨Z678,(R u42 Z2135 42),Z3724,Z678⟩,⟨Z992,Z2470,Z3946,Z992⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R u91 (R Z1390 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u65 Z441 65),(R u43 Z1785 43),Z3445,(R u65 Z441 65)⟩,⟨Z780,Z2266,Z3784,Z780⟩,⟨(R u21 Z1081 21),(R Z2588 u122 122),Z3978,(R u21 Z1081 21)⟩,⟨Z1500,Z3052,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1562,(R Z3232 u59 59),(R u1 Z44 1)⟩,⟨Z502,Z1905,Z3619,Z502⟩,⟨Z823,(R u126 Z2375 126),Z3880,Z823⟩,⟨(R u85 Z1170 85),Z2662,Z4072,(R u85 Z1170 85)⟩⟩,⟨⟨Z146,(R u91 Z1598 91),Z3297,Z146⟩,⟨(R (R Z615 u75 75) u92 92),(R u101 Z1998 101),Z3689,(R (R Z615 u75 75) u92 92)⟩,⟨(R (R Z957 u17 17) u27 27),Z2411,Z3923,(R (R Z957 u17 17) u27 27)⟩,⟨(R u121 Z1271 121),(R (R Z2802 u117 117) u120 120),(R (R Z4144 u56 56) u120 120),(R u121 Z1271 121)⟩⟩,⟨⟨(R Z323 u5 5),(R u42 Z1727 42),Z3341,(R Z323 u5 5)⟩,⟨Z720,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3752,Z720⟩,⟨(R Z1036 u92 92),Z2485,Z3954,(R Z1036 u92 92)⟩,⟨(R u28 Z1406 28),(R u121 Z2938 121),(R u28 Z1406 28),(R u28 Z1406 28)⟩⟩,⟨⟨(R u42 Z466 42),Z1819,Z3467,(R u42 Z466 42)⟩,⟨Z796,(R (R Z2270 u106 106) u107 107),Z3820,Z796⟩,⟨(R u85 Z1107 85),Z2594,Z4022,(R u85 Z1107 85)⟩,⟨Z1527,(R (R Z3102 u92 92) u122 122),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u91 Z1580 91),Z3258,(R u65 Z69 65)⟩,⟨(R u43 Z519 43),(R u101 Z1934 101),Z3637,(R u43 Z519 43)⟩,⟨Z903,Z2385,Z3885,Z903⟩,⟨Z1193,Z2677,Z4105,Z1193⟩⟩,⟨⟨Z159,Z1634,(R u126 Z3306 126),Z159⟩,⟨Z622,Z2020,Z3712,Z622⟩,⟨(R u91 Z970 91),(R Z2430 u107 107),Z3932,(R u91 Z970 91)⟩,⟨Z1296,Z2849,(R (R Z4162 u56 56) u120 120),Z1296⟩⟩,⟨⟨Z401,Z1751,Z3422,Z401⟩,⟨Z736,(R u43 (R u42 Z2224 42) 43),Z3760,Z736⟩,⟨(R Z1041 u92 92),(R u121 Z2516 121),Z3963,(R Z1041 u92 92)⟩,⟨(R u28 Z1410 28),(R u121 Z2943 121),(R u28 Z1410 28),(R u28 Z1410 28)⟩⟩,⟨⟨(R u42 Z475 42),Z1843,Z3521,(R u42 Z475 42)⟩,⟨Z808,(R Z2299 u41 41),Z3830,Z808⟩,⟨(R u85 Z1111 85),(R Z2619 u59 59),Z4031,(R u85 Z1111 85)⟩,⟨(R u126 Z1536 126),(R u57 Z3118 57),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u91 Z1585 91),Z3264,(R u1 Z99 1)⟩,⟨(R Z533 u27 27),(R u101 Z1941 101),Z3654,(R Z533 u27 27)⟩,⟨Z924,(R u43 Z2389 43),Z3909,Z924⟩,⟨Z1216,Z2687,Z4111,Z1216⟩⟩,⟨⟨Z177,(R Z1653 u92 92),Z3319,Z177⟩,⟨Z650,Z2042,Z3718,Z650⟩,⟨Z981,Z2458,Z3939,Z981⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z2856 u117 117) u120 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z417 1),(R u43 Z1770 43),Z3430,(R u1 Z417 1)⟩,⟨(R Z773 u75 75),(R u43 Z2228 43),Z3774,(R Z773 u75 75)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2563 u58 58),Z3972,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u28 Z1414 28),(R u121 (R u91 Z3029 91) 121),(R u28 Z1414 28),(R u28 Z1414 28)⟩⟩,⟨⟨(R u42 Z479 42),Z1868,Z3563,(R u42 Z479 42)⟩,⟨Z813,(R u42 Z2336 42),Z3858,Z813⟩,⟨(R u21 Z1144 21),Z2645,Z4041,(R u21 Z1144 21)⟩,⟨Z1540,(R u126 Z3199 126),Z1540,Z1540⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
