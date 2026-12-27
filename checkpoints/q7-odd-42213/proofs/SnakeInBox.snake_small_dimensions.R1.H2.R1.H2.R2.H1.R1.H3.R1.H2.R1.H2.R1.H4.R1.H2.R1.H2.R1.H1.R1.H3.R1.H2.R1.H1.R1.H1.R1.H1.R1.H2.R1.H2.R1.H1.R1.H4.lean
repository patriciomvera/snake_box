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
private def s1652298 : Store4 := (node (node (node (node (node (lf 57349) (lf 35738221977645) (lf 13208364209916567142438) (lf 3408231)) (node (lf 10537312389) (lf 918844288368394372) (lf 69826572574799) (lf 286750)) (node (lf 95119098552453) (lf 14027448463) (lf 1139548160517701820) (lf 12885819456)) (node (lf 91277957943850287122137102) (lf 12839366271999406604316) (lf 3244331) (lf 139654620758136))) (node (node (lf 11074183301) (lf 103915996946589) (lf 62129454243913) (lf 3375481)) (node (lf 17044376608787) (lf 57729796874311) (lf 62129454063665) (lf 11274616867)) (node (lf 11745435815) (lf 62128917192721) (lf 70927023808625) (lf 16643981379)) (node (lf 91882494582086001678942224) (lf 8523604059) (lf 3350935) (lf 91882494582086001678942224))) (node (node (lf 13490004101) (lf 12953575599) (lf 128108608659657) (lf 3506559)) (node (lf 10551816850933027127310) (lf 1679555) (lf 1126035161941164210) (lf 13087604776)) (node (lf 368675) (lf 186923151294484) (lf 141304224751841) (lf 126458870415456)) (node (lf 3557187605) (lf 106390194929469984315408416) (lf 3162443) (lf 3557187605))) (node (node (lf 43432789811215) (lf 1597507) (lf 1958123) (lf 10469269532)) (node (lf 106113677893777) (lf 15906480325) (lf 8523833435) (lf 125356405981236)) (node (lf 7315365933) (lf 136904298930377) (lf 3293449) (lf 15435956326)) (node (lf 135252682358950) (lf 13134568226422340206660) (lf 3473751) (lf 135252682358950)))) (node (node (node (lf 548871) (lf 106115557187765) (lf 127008828350631) (lf 3178861)) (node (lf 98966516703364) (lf 5302198343) (lf 110620845065368920025317422) (lf 548894)) (node (lf 125905424130181) (lf 16040845519) (lf 14093889002893577404510) (lf 13422362691)) (node (lf 12819226791) (lf 139103322218653) (lf 3359023) (lf 12819226791))) (node (node (lf 4764803079) (lf 7084401006900703232156) (lf 57731273269289) (lf 3473785)) (node (lf 120409073885339) (lf 99135754527527676485877768) (lf 111225898279995991730552880) (lf 13422362659)) (node (lf 126455515512999) (lf 123709085556881) (lf 70927023743041) (lf 17046683715)) (node (lf 106114751766697) (lf 8523603999) (lf 3506497) (lf 106114751766697))) (node (node (lf 110512261177481) (lf 17114325167) (lf 128108608430249) (lf 92368640737296)) (node (lf 1318945) (lf 1794255) (lf 17114783975) (lf 126455112319016)) (node (lf 876603) (lf 22951952454) (lf 1157564759124213952) (lf 136354475212896)) (node (lf 11363464594523139899412) (lf 141302345490593) (lf 3342667) (lf 11363464594523139899412))) (node (node (lf 7674566190327676371080) (lf 1614019) (lf 62129722662989) (lf 10469531676)) (node (lf 1008911880453062800) (lf 1695823) (lf 16980599003) (lf 12080513076)) (node (lf 11879686285) (lf 136354476007624) (lf 3326235) (lf 917611)) (node (lf 8120705065) (lf 130307766132901) (lf 3318163) (lf 8120705065)))) (node (node (node (lf 1089541) (lf 139100906021045) (lf 9076870068535266164902) (lf 3309935)) (node (lf 1319049) (lf 6912794631) (lf 131407143362735) (lf 15301640222)) (node (lf 810742502202318980) (lf 62127843434569) (lf 14093884496544365527102) (lf 15301640259)) (node (lf 16040583343) (lf 1826911) (lf 3375413) (lf 16040583343))) (node (node (lf 40134925950983) (lf 1564735) (lf 66527500738633) (lf 3219847)) (node (lf 51131384569883) (lf 7969930299079227113608) (lf 811059) (lf 1925155)) (node (lf 2751782921) (lf 14631461058) (lf 70926620958785) (lf 126457259802696)) (node (lf 1466419) (lf 139652943790286) (lf 3260741) (lf 1466419))) (node (node (lf 42333143965709) (lf 106115691323553) (lf 136904835670185) (lf 123154966773776)) (node (lf 35736342749201) (lf 1053962173398220994) (lf 1693423836756508760) (lf 136350717116456)) (node (lf 1925293) (lf 729161) (lf 3227907) (lf 15301697636)) (node (lf 99517749035156) (lf 9445746397715736690848) (lf 3391829) (lf 99517749035156))) (node (node (lf 3422724115) (lf 1613893) (lf 139104127590605) (lf 125354795368476)) (node (lf 811043) (lf 6375989319) (lf 141304224768221) (lf 12885450816)) (node (lf 15906218149) (lf 6241869851) (lf 3473695) (lf 2064491)) (node (lf 12685107379) (lf 1062977070778040484) (lf 3473761) (lf 12685107379)))) (node (node (node (lf 10000343173) (lf 139101174472885) (lf 66527500755045) (lf 3539313)) (node (lf 14563942549) (lf 126457663250626) (lf 62129856946257) (lf 917534)) (node (lf 1368103) (lf 62128917192781) (lf 9445881521099197104318) (lf 1925187)) (node (lf 62126769446957) (lf 6510338127) (lf 3522869) (lf 62126769446957))) (node (node (lf 9740061023700435124228) (lf 69823216705567) (lf 66528037642281) (lf 3383707)) (node (lf 8117288054694580748428) (lf 8560262142083443753096) (lf 2023603) (lf 17046683683)) (node (lf 1044931881915957412) (lf 186923151458372) (lf 141304359002305) (lf 136352864600136)) (node (lf 1482931) (lf 106389051217826615441096736) (lf 3408201) (lf 1482931))) (node (node (lf 112710479093893) (lf 1153027620231151792) (lf 909419) (lf 136349106503696)) (node (lf 53330676293649) (lf 7315497029) (lf 140754200477912) (lf 12080144436)) (node (lf 1417261) (lf 8120901705) (lf 3416479) (lf 16913301604)) (node (lf 1466535) (lf 15504023779) (lf 3539285) (lf 1466535))) (node (node (lf 1946329107) (lf 6778626117) (lf 1135037413930401964) (lf 10469900316)) (node (lf 55528894341157) (lf 100949364644900102929432590) (lf 139104127525053) (lf 125357211287616)) (node (lf 1433647) (lf 6510321755) (lf 3227943) (lf 16643981424)) (node (lf 9224227824150620029082) (lf 1892455) (lf 3375461) (lf 9224227824150620029082))))) (node (node (node (node (lf 286725) (lf 35738221977629) (lf 131407277777095) (lf 3424615)) (node (lf 12147990677) (lf 1026930679425286276) (lf 69826572574767) (lf 11274616862)) (node (lf 125905692598437) (lf 14966972615) (lf 1153060608667254972) (lf 136352327729216)) (node (lf 11879702695) (lf 139103322218715) (lf 3309867) (lf 17047715966))) (node (node (lf 13221666949) (lf 139100905971885) (lf 62129454243881) (lf 3408249)) (node (lf 32437673631771) (lf 57729796874309) (lf 111225898279995991999184976) (lf 12080021539)) (node (lf 127005338443943) (lf 101553901283135817486237712) (lf 70927023808609) (lf 16644595832)) (node (lf 106114751783081) (lf 6376087583) (lf 3375425) (lf 106114751783081))) (node (node (lf 110512261111941) (lf 17114341567) (lf 128108608659625) (lf 3539327)) (node (lf 10551960966121102983182) (lf 1794253) (lf 17114800375) (lf 109962437656616)) (node (lf 876589) (lf 188022797303878) (lf 141304224751809) (lf 15033262176)) (node (lf 29140480991253) (lf 123710025212121) (lf 3195211) (lf 29140480991253))) (node (node (lf 13825851535) (lf 565315) (lf 1925347) (lf 92369446043676)) (node (lf 12953329809) (lf 15906611405) (lf 8523833403) (lf 126455917625396)) (node (lf 90673421238059478307602444) (lf 15101272265) (lf 3375377) (lf 136354877866086)) (node (lf 4362510377) (lf 13134568226422340206628) (lf 3490135) (lf 4362510377)))) (node (node (node (lf 9518817198302440767492) (lf 106115557187741) (lf 9076870068535266394310) (lf 3309933)) (node (lf 1319061) (lf 6912811079) (lf 110621361574202983892762670) (lf 1597470)) (node (lf 99517413499013) (lf 16040714383) (lf 14093889002893577404478) (lf 13423370312)) (node (lf 11745419407) (lf 139103053652125) (lf 3211569) (lf 11745419407))) (node (node (lf 4765048839) (lf 9298023808194401697964) (lf 66528037642341) (lf 3506553)) (node (lf 14631256219) (lf 99135754527527676485861384) (lf 111225898279994892218925104) (lf 15033172003)) (node (lf 1384489) (lf 123709085524113) (lf 70927023611969) (lf 17047249022)) (node (lf 106114751766673) (lf 140202833862875) (lf 3522881) (lf 106114751766673))) (node (node (lf 13490266249) (lf 1581121) (lf 136904835899593) (lf 98965710602256)) (node (lf 18144022470673) (lf 1925327) (lf 2089207) (lf 11275165736)) (node (lf 10994736881380318609442) (lf 22952001606) (lf 1157564758855778496) (lf 16913268832)) (node (lf 103915996881045) (lf 9445746397716005191888) (lf 3359055) (lf 103915996881045))) (node (node (lf 7674638247921714299016) (lf 1630403) (lf 62129722662957) (lf 13087506460)) (node (lf 303139) (lf 6376005711) (lf 16980598971) (lf 136351522422836)) (node (lf 15906250925) (lf 1794139) (lf 3440925) (lf 1925232)) (node (lf 171531867521064) (lf 128108474179749) (lf 3375457) (lf 171531867521064)))) (node (node (node (lf 4630683653) (lf 139100906021021) (lf 9076870067985174806694) (lf 3375473)) (node (lf 1777825) (lf 98531217785703672605851654) (lf 1144045712696983726) (lf 15435874334)) (node (lf 1026919682631073957) (lf 62128917192783) (lf 9445881521099734106334) (lf 15302418532)) (node (lf 1450033) (lf 6510338139) (lf 3391797) (lf 1450033))) (node (node (lf 40133315338245) (lf 69823350956091) (lf 66527500738601) (lf 3309947)) (node (lf 51129505521685) (lf 8560226109437932765320) (lf 203417839222834) (lf 917539)) (node (lf 2751766537) (lf 6241853509) (lf 70926084087873) (lf 13422649416)) (node (lf 3959857203) (lf 1843297) (lf 3260743) (lf 3959857203))) (node (node (lf 86321394720901) (lf 141300197744817) (lf 1117020816129425576) (lf 125353990062096)) (node (lf 53328528793617) (lf 5436448837) (lf 141303956185305) (lf 16912810024)) (node (lf 1532079) (lf 991321) (lf 3252619) (lf 15772450916)) (node (lf 846776247694688404) (lf 9445746396616225063072) (lf 3424597) (lf 846776247694688404))) (node (node (lf 1234013787435204627) (lf 5167980613) (lf 139104127590573) (lf 126454307012636)) (node (lf 1351717) (lf 7449731143) (lf 141304224768189) (lf 13087801408)) (node (lf 12684992653) (lf 14967087323) (lf 3522847) (lf 2064619)) (node (lf 12685107355) (lf 1044961022799544484) (lf 3490145) (lf 12685107355)))) (node (node (node (lf 11074084997) (lf 106115557073053) (lf 57731273498697) (lf 3359091)) (node (lf 14563844233) (lf 1646665) (lf 62129856913489) (lf 16643981342)) (node (lf 56627600613383) (lf 62128917192777) (lf 9445881518900173848766) (lf 1925315)) (node (lf 35737416572945) (lf 8523620447) (lf 3211577) (lf 35737416572945))) (node (node (lf 9731907717) (lf 69823216607263) (lf 62129453998121) (lf 3408255)) (node (lf 8117414157133615939732) (lf 876623) (lf 2056419) (lf 98967321215016)) (node (lf 1044928033423917192) (lf 1531274456746983444) (lf 141304358969569) (lf 16913072200)) (node (lf 12550840499) (lf 106390194929471084095537184) (lf 3424585) (lf 12550840499))) (node (node (lf 918828892453732493) (lf 1153027620231151776) (lf 876643) (lf 16912613392)) (node (lf 10805813393) (lf 7315628109) (lf 136905708339416) (lf 13087703092)) (node (lf 3288703013) (lf 6510288969) (lf 3547567) (lf 139653278580836)) (node (lf 1564839) (lf 1053968771944571074) (lf 3359063) (lf 1564839))) (node (node (lf 3556941843) (lf 97926681079912863791333380) (lf 1957999) (lf 136349911810076)) (node (lf 55528894275589) (lf 14027448519) (lf 1153060609606910172) (lf 126456722931776)) (node (lf 7449485359) (lf 6510321741) (lf 3260711) (lf 2064496)) (node (lf 1548349) (lf 13208364209916567371846) (lf 3391845) (lf 1548349))))) (node (node (node (node (lf 548869) (lf 35738221912093) (lf 131407277777063) (lf 3457383)) (node (lf 12147925125) (lf 1026932878448541828) (lf 69826438291535) (lf 12080021534)) (node (lf 99517145063557) (lf 16040714439) (lf 2089087) (lf 16913006656)) (node (lf 12819243183) (lf 139103053766813) (lf 3326251) (lf 12819243183))) (node (node (lf 13221798021) (lf 139100905971869) (lf 66527500755017) (lf 3424633)) (node (lf 50029859676187) (lf 99135754527527676485877828) (lf 111225898279995991999184944) (lf 12885426211)) (node (lf 15503532199) (lf 123709085573321) (lf 70927023808577) (lf 2064451)) (node (lf 97318524493969) (lf 8523604047) (lf 3408193) (lf 97318524493969))) (node (node (lf 11342585993) (lf 140200686117039) (lf 136904835915977) (lf 85771570872336)) (node (lf 10551960982613844549658) (lf 1925325) (lf 16712130791) (lf 123156577386536)) (node (lf 876591) (lf 188022797303878) (lf 141304224555201) (lf 15772418144)) (node (lf 4094074901) (lf 123710025212065) (lf 3244363) (lf 4094074901))) (node (node (lf 82209907429036952849055752) (lf 581699) (lf 2056427) (lf 98966515908636)) (node (lf 15100813457) (lf 15906480269) (lf 13946306040904549089338) (lf 12080472116)) (node (lf 11879686309) (lf 16711950553) (lf 3522833) (lf 16913317990)) (node (lf 8120705077) (lf 13134550210374361710628) (lf 3539287) (lf 8120705077)))) (node (node (node (lf 1597573) (lf 139101174472891) (lf 9076870068535266394278) (lf 3211631)) (node (lf 1220745) (lf 4899528711) (lf 140203773452495) (lf 13422362654)) (node (lf 125906229502117) (lf 1712209) (lf 14093889002893577273406) (lf 15033172035)) (node (lf 16040452263) (lf 1135030266232520908) (lf 3277107) (lf 16040452263))) (node (node (lf 1122313) (lf 9298023808194401632412) (lf 62129454227529) (lf 3539321)) (node (lf 1286173) (lf 128107132035271) (lf 1007715) (lf 15301640227)) (node (lf 22542605918217) (lf 1008921229322191048) (lf 70926621089889) (lf 123158724870216)) (node (lf 106114751733905) (lf 140202833862863) (lf 3547567) (lf 106114751733905))) (node (node (lf 1155085) (lf 96718788228421268288176160) (lf 136904835899561) (lf 105562780467216)) (node (lf 35736342749213) (lf 1794243) (lf 2023655) (lf 15771959336)) (node (lf 1433773) (lf 1777753) (lf 3162371) (lf 139653010145376)) (node (lf 103366241173668) (lf 9445746397716005191840) (lf 3211601) (lf 103366241173668))) (node (node (lf 7674638256168252833928) (lf 1728707) (lf 13429734148749316948012) (lf 109961632350236)) (node (lf 319523) (lf 7449747535) (lf 17114816699) (lf 16912908340)) (node (lf 12684992677) (lf 6376104027) (lf 3359007) (lf 16643981419)) (node (lf 4228358203) (lf 130307497435301) (lf 3408225) (lf 4228358203)))) (node (node (node (lf 4630814725) (lf 106115557138605) (lf 1908841) (lf 3457393)) (node (lf 1777801) (lf 127007486189767) (lf 1076488969238724782) (lf 876574)) (node (lf 1026915284316102788) (lf 53331750412305) (lf 9445881521099734106302) (lf 15435874371)) (node (lf 62126769446959) (lf 69825498701915) (lf 3473717) (lf 62126769446959))) (node (node (lf 40134925950981) (lf 35738356146207) (lf 57731139051561) (lf 3416479)) (node (lf 51131384602653) (lf 8560262138234951729288) (lf 2056439) (lf 16643981347)) (node (lf 128104447402149) (lf 5973254165) (lf 141304359002361) (lf 15772221512)) (node (lf 3557187603) (lf 53332555735073) (lf 3342663) (lf 3557187603))) (node (node (lf 112709673787525) (lf 141300197728433) (lf 1049465172316979368) (lf 126453501706256)) (node (lf 53330676293663) (lf 6241787981) (lf 1153058410315186392) (lf 139649252048936)) (node (lf 1925295) (lf 6510288969) (lf 3326211) (lf 15301738596)) (node (lf 103366241058964) (lf 1859683) (lf 3473749) (lf 103366241058964))) (node (node (lf 1220629) (lf 6778593349) (lf 1135037413930598572) (lf 10469859356)) (node (lf 29140078370853) (lf 5302181903) (lf 141304224653533) (lf 109964048269376)) (node (lf 15906349229) (lf 14698569883) (lf 3260709) (lf 17046683755)) (node (lf 16845873339) (lf 1062975421309026468) (lf 3514795) (lf 16845873339)))) (node (node (node (lf 13221568645) (lf 139101174472877) (lf 57731273498665) (lf 3391859)) (node (lf 118757994430600) (lf 44535120453701) (lf 62129856716849) (lf 2064414)) (node (lf 56628003266567) (lf 53331750363153) (lf 9408965512754617893054) (lf 917571)) (node (lf 62126769446953) (lf 6510338079) (lf 3277117) (lf 62126769446953))) (node (node (lf 110510650499205) (lf 12953575611) (lf 66527500509225) (lf 3441023)) (node (lf 8117414157133615939724) (lf 12175328519692063703106) (lf 2056371) (lf 105564391079976)) (node (lf 1044931881915957384) (lf 186923151458324) (lf 141304358969537) (lf 139651399532616)) (node (lf 1532083) (lf 106390194929471084095471648) (lf 3457353) (lf 1532083))) (node (node (lf 17043571204103) (lf 1153027620231053472) (lf 1007723) (lf 139647641436176)) (node (lf 12953329821) (lf 14027432133) (lf 140754200363224) (lf 109963242962996)) (node (lf 7315267629) (lf 8120967257) (lf 3383707) (lf 15435915366)) (node (lf 2023615) (lf 1876069) (lf 3408215) (lf 2023615))) (node (node (lf 3557007381) (lf 125907571875973) (lf 69826572574823) (lf 16912711708)) (node (lf 88253503491431971867082756) (lf 14966989007) (lf 1153060609606910140) (lf 12885778496)) (node (lf 4228243495) (lf 6510321693) (lf 3309863) (lf 17046683760)) (node (lf 35738222026805) (lf 13208364209916567371814) (lf 3457381) (lf 35738222026805))))) (node (node (node (node (lf 155655) (lf 11658630518499585654812) (lf 128108608413863) (lf 3506535)) (node (lf 99516339626117) (lf 1630279) (lf 69826438291503) (lf 12885426206)) (node (lf 125906229469349) (lf 13893165199) (lf 70927023726655) (lf 139650862661696)) (node (lf 16040468655) (lf 139103322218701) (lf 3391789) (lf 16040468655))) (node (node (lf 7231862348606289805445) (lf 139100905906333) (lf 66527500754985) (lf 3449251)) (node (lf 10404369013426366930962) (lf 99135754527523827993837576) (lf 111225344864161882050265136) (lf 1597475)) (node (lf 15503581351) (lf 123709085556937) (lf 70927023743073) (lf 2064579)) (node (lf 106114751783057) (lf 6375989279) (lf 3473729) (lf 106114751783057))) (node (node (lf 13490069641) (lf 17114325179) (lf 136904835915945) (lf 9663963152)) (node (lf 10551960982613844549646) (lf 1695939) (lf 2040055) (lf 125355600674856)) (node (lf 483363) (lf 22952001624) (lf 141303956119745) (lf 15033303136)) (node (lf 3557072917) (lf 123710025113761) (lf 3293515) (lf 3557072917))) (node (node (lf 6493974569610265067656) (lf 811075) (lf 1941613) (lf 105563585773596)) (node (lf 15101075617) (lf 8707854109071898083468) (lf 17114833147) (lf 15772057652)) (node (lf 12685025453) (lf 16711885001) (lf 3358995) (lf 139653412798566)) (node (lf 8120606761) (lf 13134568226422339960868) (lf 3178845) (lf 8120606761)))) (node (node (node (lf 1589380) (lf 103916399665309) (lf 9076843046387410583718) (lf 3285391)) (node (lf 1777813) (lf 6912860231) (lf 140203773452463) (lf 15033171998)) (node (lf 125906229436549) (lf 53331750412361) (lf 14093889002892771967038) (lf 15033983072)) (node (lf 12819226767) (lf 1008927827197264028) (lf 3309875) (lf 12819226767))) (node (node (lf 40133315338247) (lf 9298010295745849426076) (lf 62129454227497) (lf 3187075)) (node (lf 51129237069845) (lf 119310502125705) (lf 1007667) (lf 15435874339)) (node (lf 26940786663433) (lf 1008921229322190992) (lf 70926621089857) (lf 125357748158536)) (node (lf 797232803100295312) (lf 123160269373646) (lf 3227973) (lf 797232803100295312))) (node (node (lf 24740957921293) (lf 106115691421873) (lf 128108474212521) (lf 109960827043856)) (node (lf 53328528793629) (lf 1925339) (lf 2039929) (lf 11275206696)) (node (lf 1532077) (lf 794713) (lf 3187075) (lf 126459138850916)) (node (lf 103366241173652) (lf 9445746397716005126304) (lf 3375445) (lf 103366241173652))) (node (node (lf 1812111379) (lf 1859779) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 417827) (lf 5436465167) (lf 9372081034554964132026) (lf 139650057355316)) (node (lf 11611185293) (lf 8255152219) (lf 3440927) (lf 16644923512)) (node (lf 12819341499) (lf 1062977070778040516) (lf 3440993) (lf 12819341499)))) (node (node (node (lf 9463472261) (lf 106115557138589) (lf 62129454243941) (lf 3482023)) (node (lf 10805747849) (lf 113263121064130) (lf 1144045712696787118) (lf 1925150)) (node (lf 1026919682631049348) (lf 53331750395977) (lf 9445881521099733975230) (lf 15436636262)) (node (lf 35737416605713) (lf 53332690034719) (lf 3506485) (lf 35737416605713))) (node (node (lf 40134926016521) (lf 69823350956063) (lf 66528037642313) (lf 3359103)) (node (lf 85837127663781805736230924) (lf 8560262142083443769480) (lf 2023651) (lf 2064419)) (node (lf 792726454291169416) (lf 6241689621) (lf 141304359002337) (lf 13422690376)) (node (lf 11289668610479358230546) (lf 106390194929471084095537232) (lf 3375433) (lf 11289668610479358230546))) (node (node (lf 95118293082253) (lf 869299194305052832) (lf 893035) (lf 9664593936)) (node (lf 53330676293661) (lf 6241755205) (lf 140754200477928) (lf 105565196386356)) (node (lf 128655344124076) (lf 8120967257) (lf 3350935) (lf 136354743648356)) (node (lf 1564851) (lf 6913040483) (lf 3490133) (lf 1564851))) (node (node (lf 29139004465171) (lf 4899512325) (lf 1067481769849749676) (lf 15771861020)) (node (lf 55528894308389) (lf 7449862223) (lf 141304224653501) (lf 123158187999296)) (node (lf 15906218125) (lf 1810525) (lf 3211559) (lf 17047576702)) (node (lf 16845856923) (lf 1062977070777794724) (lf 3539297) (lf 16845856923)))) (node (node (node (lf 11074117765) (lf 139101174472861) (lf 66528037642343) (lf 3252619)) (node (lf 1269787) (lf 57729259987013) (lf 62129722499121) (lf 17046683678)) (node (lf 10846892702916925472774) (lf 62127843385361) (lf 2105473) (lf 1597552)) (node (lf 62126769446929) (lf 69825498701855) (lf 3326269) (lf 62126769446929))) (node (node (lf 11342520453) (lf 140200686117051) (lf 136904835916005) (lf 3473791)) (node (lf 8117414157133615890572) (lf 1695949) (lf 1859763) (lf 11274838056)) (node (lf 1044931881915941000) (lf 186922882859028) (lf 141304358772929) (lf 125359358771296)) (node (lf 1482805) (lf 106390194929471083827036192) (lf 3490121) (lf 1482805))) (node (node (lf 25840603766799) (lf 1153027620096835744) (lf 1941739) (lf 10469228572)) (node (lf 15100813469) (lf 15906513101) (lf 2056315) (lf 123157382692916)) (node (lf 4094009381) (lf 8120901705) (lf 3178761) (lf 15772467302)) (node (lf 2023591) (lf 59930162520133) (lf 3424599) (lf 2023591))) (node (node (lf 3556941829) (lf 125907840311429) (lf 62129856897071) (lf 139648446742556)) (node (lf 99517413531813) (lf 16040730831) (lf 1153060609606779068) (lf 15772155968)) (node (lf 7449468943) (lf 6241755165) (lf 3195179) (lf 16913465464)) (node (lf 35738222026781) (lf 13208337187768711561254) (lf 3359079) (lf 35738222026781))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a272c45d09c9 0x3a3c2c28b06aa 0x4140ea47878076 0x9140ab4789810e) (w 0x104007423f847e 0x17ee31a85fa8f17 0x176a3c6c217039d 0x1e462db878f8c72)) (q (w 0x1e4e25c84bf0819 0x2e405f81f30155 0xeb41d582d083e7 0x1e5e27384fa8f2b) (w 0x3a3ccc3510679 0x18e431b479b810a 0x15ee307857a8f3b 0x1bbc3cbc5350f2d))) (q (q (w 0x1bda3cfc6eb0dda 0x1c123d0c5430a82 0x1e8e3d0874b0a8e 0x151427d47a589ba) (w 0x1e9e3a4877f0e06 0x1cb23d4c3d707f5 0x1ce23d5c36706ca 0x1eae3d5874906c6)) (q (w 0x1eb6273853909fd 0x15043d7c45109b9 0x1b7436f86bb0dda 0x18e42e747b18dd6) (w 0x13f43c147b38bb6 0x1ed626c84b50986 0x1ede29e85350e09 0x1edc3c185430e0d)))) (q (q (q (w 0x1eee073868e8f73 0x1eb23dec4e709fd 0x18e42f547bf8432 0xefc3e1c6370f83) (w 0xd0c3d9833e8f8b 0x186c25947c786a6 0x88c27f461b8aba 0x1c0a3e4c53709ce)) (q (w 0x1ee43bf87810a72 0x1f3630b85e08f97 0x18d42e847cf8c0a 0xcec3e9c5ed0fa3) (w 0x176a19dc34f0772 0x1f561dc87c18f82 0x17ca3ebc7c10685 0xefc2d485f38bea))) (q (q (w 0x189c2e947d9849a 0x2de05b83410ad6 0x1bda2b5c7d30771 0x1a3a2e9c6f506c6) (w 0x13f23edc68d06c6 0x18e42d147dd89ce 0x1f8629b87bc8fbf 0x55a3f1c0dd0cbd)) (q (w 0xd9c37547e58352 0x18e430947e78dba 0x1fae26384da8fd3 0x12f427e47ed88a2) (w 0x1fc62f583be8fdf 0x160e2c185e90b8d 0x13623f9c14b057a 0xbd41a147f5898e))))) (q (q (q (q (w 0x1fde22884da85eb 0x13fa3fcc0ff03a9 0x1ff627387fb8432 0x16160a585570b09) (w 0x1ffe06e80830dad 0xd3c1df87d3067d 0x19f43fe867e9003 0x1ff63ff86670cca)) (q (w 0x86407f823f04b1 0x200e27581568fff 0xade15a82dd056d 0x164a16ec16502ad) (w 0x1c8c00745938c6a 0x175c2fa8596900b 0x17f430b85d4900f 0x202e1f2833f1013))) (q (q (w 0x1042406c7d30781 0x73a208c125099a 0x91c0ab480f844a 0x1f7e3ef86369023) (w 0x135a2ebc5f50bad 0x39c36b48138a6a 0x37437b48158dbe 0xf2427f481781be)) (q (w 0x206606f868e8793 0x188a40dc6270c49 0x18e42ff481d8fa2 0x1432410c5f9103f) (w 0x14a43bc482389c2 0x1362413c781104b 0x1fa431b48298986 0x6a407f813e8c6f)))) (q (q (q (w 0x15742ed83468fd3 0xefc416c5eb1057 0x20c6345800e905f 0x203a419c39d1001) (w 0x1cac007480f8372 0x37410f825e8e57 0x20de040800e906b 0x27241cc35b0d85)) (q (w 0x189c2ef483b8102 0x20fe1a1863d107b 0x17bc2ddc6270b75 0x210e27385129083) (w 0x8ee11c823b0295 0x1604422c61f0aa1 0x5c409f45818016 0x1302423c47902d6))) (q (q (w 0x88c0ab484989de 0x15742ed83429097 0x212e108884a8abb 0x21142e2484d839e) (w 0x742422c2bd0016 0x187c2e2484f8216 0x214e0dc81d090a3 0x16e242ac39b0685)) (q (w 0xfc242bc5d10c6a 0x89c0ab485988e2 0x3dc1f2485b8426 0xefc3e1850c90bb) (w 0x155242fc237073e 0x174419c45558aae 0x6f426045578ab2 0x178e2fa85e290c3)))))) (q (q (q (q (q (w 0x218e11884df0a19 0xcf2043c087101d 0x135a432c37d00fa 0x8f412d4867898a) (w 0x1f5e3eb83ba90d3 0x21ae37c82750de9 0xeea436c7d30775 0x13b40ab486f8f82)) (q (w 0x16fe2fa85be90e3 0xce22fac321077d 0x1544005487384ea 0x1ecc42a45518aa6) (w 0x174419e4553867a 0x1b7413a86e090eb 0x21e6012828290ef 0x55a43dc1b90399))) (q (q (w 0x10ec154487d8246 0x156c2cc487f8636 0x16062c0814a8ab7 0x1d522ccc31b0549) (w 0x171415e4881886a 0x220e10481568b8b 0x83e110820f02ad 0x17c4110c6170c29)) (q (w 0x221e1e084ab110b 0x222613a842d0549 0x222e3ac85350eb5 0x1df4446c5350ef5) (w 0x22462fd85b8911f 0x73a449c021039d 0x185c2de489582da 0x226642b833e912f)))) (q (q (q (w 0x2fa44dc3210c9d 0xcb4036489d80a6 0x227e23983f0865b 0x2112450c4af0a19) (w 0x1534005484586f2 0x156443a454d8a9e 0x15661be833c8a9f 0x145243ac37d0775)) (q (w 0x119443848a38486 0x2296043800e90e3 0x21be1cd886f10a9 0x2152453c4e70a29) (w 0x2132454c34f050e 0x1f041df484d8372 0xe6c36a48ab868a 0x22be19884c0915b))) (q (q (w 0x73c0b6815703ea 0x22c60dc812710a6 0x17ac1df80d50d09 0xe6c42a85db0c72) (w 0x1ba436b86ef0636 0x1f9c37685430a6a 0x147c1a78287099e 0x101c26284db09ae)) (q (w 0x22cc3cd88b09167 0xd9c14b82cb0592 0x101c13584c509b6 0xdf42a948b18812) (w 0x19f445ac07d1167 0x7dc1c687830176 0xecc27581f509da 0x13bc0f187b683ef))))) (q (q (q (q (w 0x33c455438d8da6 0x1c04333839b0636 0x147c3dc86f50d0e 0x3541be886e89df) (w 0x78c34186d50cc6 0x2ea277c51f09de 0x14d427884ef09e6 0x7dc055838d0a86)) (q (w 0x76404983310982 0x154c3dc41f789ae 0x1b4c33e81e306fa 0x1ee40f186d4871b) (w 0x199c0f1866289df 0x150c29a84ef1166 0x7dc03a8837071a 0xafc16484db09ae))) (q (q (w 0x7de1358287052e 0x1a0a1c6c03b00d1 0x10240fb44ef81aa 0x13141a788b1024a) (w 0xd9c26d41f7880e 0x101e26284070813 0x101c0fb82cb052d 0x203443241f784d6)) (q (w 0x5c05f440786fa 0x13c63e083b6802f 0x2723e0c0530719 0x22c61b388378096) (w 0x73c441c2151105 0x22de0b6822c9167 0x17e245cc36509b5 0x8dc28648bb8c72)))) (q (q (q (w 0x62c03148bd8752 0x23060b28114917f 0x230e1fd84ad0a21 0x1c6c45748c588fa) (w 0x22be23282cf08c6 0x732463c7a10e09 0x12e4464c4fd07d2 0x232e26e84d9096a)) (q (w 0x13f412d8473047d 0x732466c4e70432 0x5ac27e84bd02ca 0x234618f82a8919f) (w 0x6e4449c89310f5 0x235623e850891a7 0x1fca46bc5450efd 0x12a2052c0a3014a))) (q (q (w 0x114c15a48d98c6e 0xaf42c1823a91b7 0xac211dc051009e 0x189c31e4583864a) (w 0x10fc1ec840e91bb 0x6e40e748df898a 0x61c0b381ae91c3 0xaaa471c25d04b6)) (q (w 0x9d419f48e590ae 0x97c0b281d491cf 0xd1c3d9833c91d3 0x8643b9888291d7) (w 0x82c10d815691db 0xea428b86ee8417 0x9c41fa48ef8722 0x23ce435833e91e3))))))) (q (q (q (q (q (q (w 0x73247ac28b0691 0x23de0a781bb022a 0x16f62de87cd0691 0x125a3e6c6350c01) (w 0x121c3f948f9860a 0x1e441534487890a 0x23f61ec840c91f7 0x23fe1b0844509b5)) (q (w 0x231a480c6130951 0x1ecc1a448c78766 0xa2c1a887991207 0xd9446384d8920b) (w 0x27400d81d0918f 0x131c4634907810a 0x242626384d6918f 0x97412f82410415))) (q (q (w 0xe1c19383d29217 0x243e40483e0921b 0x180a488c46709f9 0x185c30248dd91ba) (w 0x17463e685d08c0b 0xa6c43b8351067d 0x244e020883a8f9b 0x160248ac05f0149)) (q (w 0x28c050805d00be 0x17e06580c5018e 0x151c051c3650fe9 0x10140f04581918e) (w 0x1a72463c2430a2a 0xd1a48bc7830752 0x18f448cc6270bbe 0x17f630b85fc9237)))) (q (q (q (w 0x2476262843f09b5 0x7440e781ef116d 0x247e04181d4916f 0x73a490c18304b9) (w 0x1d427f8923897a 0x249619c833f06ee 0x3cc25e891107cd 0x1882488c1d5039e)) (q (w 0x13441a289278f1e 0xd1a494c3590516 0xd4c493c4d1124e 0x24b611e81569257) (w 0x24be265824303c1 0x2076268881d0679 0x73c498c7270f35 0x39c12d85450372))) (q (q (w 0x9bc16688489267 0x109c398484984da 0x24a439d4935887a 0xd8c49a89170eca) (w 0x147c424800f120e 0x5540c1812704ba 0x24a60ef81b901ce 0x77c49488af1105)) (q (w 0x24a60dc82090432 0x220c43884610a29 0x24a429f825d0306 0x1dfc10a80e703be) (w 0x1dca0efc9330432 0x55c232845f09fa 0x23b443d825f02ca 0x77e0ed81de9107))))) (q (q (q (q (w 0xd241f288bb0bb5 0x22ee1eb828b04ea 0x3a494c34d0e76 0x24de08789338e4e) (w 0x24d43b289290eb2 0x74410c877f01e6 0x6e41b1808f039e 0x23c45788b29253)) (q (w 0x24a426681e10482 0xb72457c1df0372 0x7540dd82dd830a 0x220a459c25f039e) (w 0x24a6120823d0a8a 0x3c0ee871b1091 0x241c497823d1252 0x1c9a49ac0e70372))) (q (q (w 0x24ac28f825b0432 0x1a2c38b83a9084e 0x784395800f099a 0x6e44978907126a) (w 0xea4495468b81ce 0x24d625f81cc8e4f 0x74249cc31f0555 0x61c12e493b897e)) (q (w 0x9740c38514927b 0x1554005493f847e 0x90449081e08017 0x16040ef868a8aab) (w 0x1c9c34b41df8496 0x10e421987548d17 0x864494825a9243 0x16040ef877f0a8a)))) (q (q (q (w 0x160445780e70496 0x245c49541df8496 0x1e6c3c3809c915f 0x204612488108f0f) (w 0x312494c10f03a1 0x15bc19f8339015e 0x177c31c86270b9e 0xd4413a83470bb6)) (q (w 0x11ac0278162815f 0x18d42b6858700be 0x9342d185a50c72 0x8dc1d487790a52) (w 0x13e35a87210eda 0x14540b1c18d03c1 0x161e26584e70492 0x24a4079804f0ead))) (q (q (w 0x22c00781d10022 0x1a6c06481b90e46 0x39432c80df0cf6 0x9343ef850e9283) (w 0x1e023efc52908fa 0x8440ab85871282 0x6e43b781fb0446 0x25063bf81df0e06)) (q (w 0x25044a1c08b039d 0x241c00749418372 0x25060dc87231282 0x66c32c80e50f0d) (w 0x77c38187231282 0x24ac29087008f0f 0x24a437c84331283 0x1e524a2c3a90372)))))) (q (q (q (q (q (w 0x11d41e383c505ce 0x8b412381f50a2e 0x161c0ab42478996 0x7c01282470422) (w 0x1bfc37981d1109e 0x73c0f481b91252 0xf5c1fe42478372 0x91c4a2870685cf)) (q (w 0x1e6c007868701be 0x1e1c0f481df0de6 0x6e4379800f120e 0x91e0ef878703d2) (w 0x74223ac4390e01 0x188c2684787912a 0x22560ce87de909f 0x1f7a4a2c899054d))) (q (q (w 0x91a4a3c3a9046e 0x10cc49542478fea 0x1e6c49483a90df2 0x6e428f800f0d0e) (w 0x1c12219c7030de6 0x10ce21987070a6e 0x19ec32c819b009d 0x37c07280f303f6)) (q (w 0x241c0e881cf0192 0x6e449487570022 0x1a6c391879b001e 0x14dc3bf404f8866) (w 0x10cc0f4804f0f02 0x1604027c24703be 0x1cec11b80ae8337 0x19f448b869d0eb2)))) (q (q (q (w 0x784094843f11fe 0x37c116815303de 0x150429d812b0192 0x73c3c384c709b6) (w 0x7d426044338372 0x1c6c136826f1092 0x73c2198907001e 0x131c2a0853b0372)) (q (w 0x66c3c185411262 0x91c2a0853b03be 0x16b42d5404f809e 0x7d611881e08337) (w 0x1bec05784cd024e 0x23cc19c88bb0166 0x199c2e780f31096 0x229431c81d1039e))) (q (q (w 0x21ac1a387050bb6 0x1a1c49483a90df2 0x6e41a6808f001e 0x174c21e86ff0de6) (w 0xd8c1b287030766 0x73a059c1df009e 0x14dc2c3884b011e 0xf5c1ff42478372)) (q (w 0x91c38244338516 0x13c37f80b30e0e 0x33405740b383be 0xea411b867b0eae) (w 0x3c34d88a51252 0x77e39181b9011e 0x13f22c0c0cd128d 0x77c3c045ab89be))))) (q (q (q (q (w 0x1eac3b7877f048e 0xe320efc3650766 0x1e541d68055117e 0x15626581e10a2e) (w 0x13c05981e903bd 0x6e42c3884a809f 0x77e2a387f48167 0xd1a1c6c8dd0a1d)) (q (w 0x189c30145d386a2 0x23bc290892a8c07 0x78445384bd0dde 0x1484393479b8d0a) (w 0x1e6c26586ef0e4f 0x60c37484390d0a 0x55c120825d030e 0x1b5c2a2821d041a))) (q (q (w 0x1b9c0f483b3102a 0x79c376804f03ce 0x8340ab479b809e 0x15143764849843a) (w 0x18f42d5850c914b 0x134431286ed0c4e 0x14841d4816b06a6 0x1bbc34281570872)) (q (w 0x90c11e82410dd2 0x1b5c12f825b0462 0x1b9c0f483b3102a 0x22943cd804f03ce) (w 0x13c0f381e90dae 0xa2c20987628b57 0x18e42db82a9050e 0xd442e9831f0bb6)))) (q (q (q (w 0x189601680410e72 0xc342558507094d 0x17c27d83d308ce 0x72419e80f506ee) (w 0x16442e786130ade 0x176c2ef86390c4e 0x141e03e83a9068e 0x236c16882fb0571)) (q (w 0x1e9c1fa838308a6 0x1dfc391876f0766 0x19411d805e88a7 0x724147813301ea) (w 0x15c42ca85650696 0xdac30b85ad0bc2 0x129c1d886150c32 0xf341e9830d05fa))) (q (q (w 0x11f4229846709f2 0xea4282812b0ec6 0x1ce448680cb00fa 0x19ec3bc850706a2) (w 0x7ec0f18703043e 0x1ad402786eb0d36 0x3d63bf876d0e42 0xf4c1e883830761)) (q (w 0x104c20682ad052a 0x141c1a8873901ea 0x1db404e80210046 0x4407386b50e42) (w 0x87c33d81fb0a0a 0x1bac0f187030efe 0xea43bc8625009e 0x9c401342958d36)))))))) (q (q (q (q (q (q (q (w 0x724155804d01e6 0x158c2c885b700ca 0xdc18f85db0c72 0xd343d5808f068e) (w 0x19640658625052a 0x64c0c381a70ef2 0x6c425e84bf03b2 0x9042aa807d04ba)) (q (w 0x1dfc10f88490cf6 0x1c0c073876f0766 0x1bac391800f03c6 0x16ac34d83a9009e) (w 0x54c117404d83f6 0x108c3b14295829a 0x7640c38779081a 0x9042aa825d097e))) (q (q (w 0x21243bf41d9882a 0x1dbc02681d9055b 0x1bac0f1870301ce 0x160a026c5ab009e) (w 0x1ce413882870f16 0x1e641a0834b069a 0x189c2e785df067a 0x17c2b6856f0c72)) (q (w 0xe0c33d82d100fa 0x140c1bb8389070e 0x1c84391876f0eda 0x5ac32c877f0d6a) (w 0x9040ab81590356 0x97c12d8231047a 0x39c3b783a9009a 0x13c37581e30e06)))) (q (q (q (w 0x1c8c00780110d36 0x61c453404d8b56 0x12f428a405f9092 0x9742aa818703b3) (w 0xca43ca43418486 0x6bc0de80550a2e 0x59c1a0815710e2 0x1e04121825b04ba)) (q (w 0x39c3b7812b009a 0x13c37581e30e06 0x235c2d58723001e 0x13c37581e30e06) (w 0x4c4032404d8b56 0x14441fe828f0476 0x18fc2b285ff0696 0x185c2d686390bc2))) (q (q (w 0x185430c861306d6 0xc3417e84a705a2 0x119c27c83cd07a6 0x3d422984af0962) (w 0x243404e80210046 0x1dbc3b6812b0f16 0x39c35a87210e46 0x13c37581e30e06)) (q (w 0x108c3bf83a90022 0x32c3b1877908fa 0x1e4415440558d36 0xa2c2e9831f006e) (w 0x108c02a873906a2 0x21240d387790cb2 0x78c381876f0efe 0xea43b1804f0dd6))))) (q (q (q (q (w 0x12d433d81930d36 0x13342658781096e 0x96c12e8723001e 0x7740f1870301ce) (w 0x13c2d586eb009a 0x15410f877e80ab 0x78c38180e704b6 0x7742d5804f0dd6)) (q (w 0x78c38188d7009a 0x1562d5804f0dd6 0x2342032c28b0685 0x69c3bc8659006e) (w 0x176c31c85b7055a 0x7741a4825b04ba 0x1d8c14584290ede 0xd343d588d7099a))) (q (q (w 0x39c1d9804d00aa 0x13c37581e30e06 0x78c382404d8b56 0x32e051804c80ab) (w 0x15ca027c04f0dd9 0x150402740f58b5a 0x151c02a804d0196 0x13602680cb0a82)) (q (w 0x16ba027c2870561 0x15613d82bd10a2 0x1cda065c52f0ef5 0xfd2098c43d0872) (w 0x13f20eec4fb0976 0x73c45984bd08be 0x1e0a11dc21904b6 0x12d428d42a98a42)))) (q (q (q (w 0x9d43ac42ad8a32 0x5bc08a43298e76 0x9ac14c4341803e 0xd2e23084948533) (w 0xf6a1b5c4610925 0x9ac14b43db84de 0xcc61368330852f 0xa02142c2690509)) (q (w 0x9a4141428184d2 0x114e23084968507 0x11e223bc45f08ed 0x9a443c447988be) (w 0x125623088f88927 0x11ba24bc0830f19 0x115c236446f88ae 0x47e076811e88db))) (q (q (w 0x9ea0dbc0ef036d 0x994149427b84c6 0x3f607580fc8527 0x1222245c4590915) (w 0xd3c42a448988b2 0x13e606d87c0895f 0x233a219c41b0865 0x1eac3d845078446)) (q (w 0x14661a785528a23 0x101a28dc45f108d 0xe9417a4407869e 0x154e295885e85eb) (w 0x231a02fc25500bd 0x116424345638996 0x1ce2b38072890f 0x6020a5c57f0295)))))) (q (q (q (q (q (w 0x16340db41818b12 0x6de2c781b68acb 0xaf22b3c5c10579 0x171c15e456d8b86) (w 0xaf62e482bc8ae3 0x12ca17cc5cb05f1 0x18cc27244b38c3a 0x1ce31c807289cb)) (q (w 0xbe20c0c6390301 0x18d425942f98c72 0x159e31785668967 0x15b20a5c6310295) (w 0x187c2bc456d8c62 0x15e630f85ae8ae7 0x16c22bac60f0ae9 0x183c2d9457f8c1e))) (q (q (w 0x15862f485608b07 0x15a22b8c5e90ae1 0x16842cf45698b42 0x163638d800e8b13) (w 0x3a163c2c7001d 0x9a4007426d84da 0x163e353800e84d3 0x3a130c261001d)) (q (w 0x9bc007426b84d6 0xb06160800e84df 0x3a166c2cd001d 0x1c4c00745958d82) (w 0x1686385800e8b3f 0x3a2d5c6f3001d 0x1c5c00745ad8e3e 0x16c6387800e8b5f)))) (q (q (q (w 0x3a2d9c6db001d 0x34168400f8cd6 0xb461a788b4801b 0x17a2a9c0d50aa5) (w 0x14e4466405f849e 0x170620d88ba849f 0x4522e1c0f707cd 0x171e0e887870036)) (q (w 0x17263b7800d1009 0x172e09284cd081d 0x13fa2edc8b703c1 0x73a2efc47702ea) (w 0x12f42768787045a 0x1b7414586e2845b 0x17fe0f286ec8bd3 0x183e1d383a30ae1))) (q (q (w 0x1856374847d0dc5 0x185e3ad82750e79 0x1866134826b0569 0x6e430ec10503a1) (w 0x1ba421586e08c3f 0x1d6c215877c8c4b 0x10ac21b872e8c4f 0x1d64215877a8c5f)) (q (w 0x18ce1a983468c63 0x18d620c842b0ec1 0x1b822efc5df09f5 0x1ca31cc6dd0862) (w 0x31a039c1b50142 0x31c03080c5122a 0x1cdc0cf864e80c3 0x17c122825c8143))))) (q (q (q (q (w 0x6ac496405f9092 0x6d612f825b034e 0x96a335c24104b9 0x840e6405f80be) (w 0x55c353c8f70376 0x97c12d8507030a 0xd0405f46c18476 0xc6c155434183aa)) (q (w 0xb8c0b884768db7 0x13f427f81cd0de7 0xcfa385c4b50972 0x5ac401470f8fa2) (w 0x145a389c50309fe 0x864360471789ce 0x840b881148d83 0x13fc25e81cd039e))) (q (q (w 0x1a9c0e7471b8a06 0x69c0ab46a78376 0xe54411471f8356 0xc4c18c82bc8e47) (w 0xe5e1cb83ba8f17 0x19623c6c3790579 0x11ba3cac76f0e3e 0xeea237c5710c16)) (q (w 0xde41ca87230f86 0x182e03a833e872b 0x1e6e21c842f0ead 0xe5a3d3c2430d3d) (w 0x153c2f6439786f2 0xb9a3d8c3bb0a9f 0xb8c27f47c188fa 0x200e00685aa8f87)))) (q (q (q (w 0x1204271837b0fe5 0x1c8c287850d076e 0x1ddc006872a9047 0x14c01e806c908f) (w 0x214629c8716807b 0x217e1eb847d07f5 0x143218cc3190781 0xf8c35642398472)) (q (w 0x2f243cc0eb01e2 0x98c19c40ab8156 0x229629c87dc817b 0x115c2b3860908d9) (w 0x49c425415d82ba 0x182622d83e288db 0x11b63bb846d0ecd 0x22ce10c82170cf9))) (q (q (w 0x21ea45ac21911c1 0xb6c1f348b78432 0x116428448bb85ae 0x14e438048c788ba) (w 0xf82466c77b0efa 0x29c06248cf85b6 0x234623384fa814f 0x9a2304c4570c11)) (q (w 0x16fc31548d7804a 0x200e37f880291b7 0x237622b845b07c1 0xaaa477c6050c51) (w 0x1432420c3bf1082 0x1fcc11988f789c6 0x23e627585008467 0x21c112811510f5))))))) (q (q (q (q (q (q (w 0x21ec469811491ff 0x245e2fd88dc922b 0x2202496c5350fb9 0x5c443d48818876) (w 0x13fc1bb85569293 0x1bcc27e455789ce 0x17b41dc46f3897a 0x208e24188229297)) (q (w 0xade15b82850569 0x1dea1edc46307b5 0xd2a4a6c7050a66 0x1f0c496494f8322) (w 0x254605989148f87 0x2cc4a8894909f9 0x7424a4c53509ce 0xa94384495181e6))) (q (q (w 0x7824a9c26504c6 0xc0c14b49558242 0x25661ce868292af 0x203a4adc5f30c55) (w 0xd7443a495d8106 0x257e19283d090eb 0x1b4c4b0c54109b1 0x25961b18963898e)) (q (w 0x1b4a4b3c53b1051 0xd4c40e49698432 0xe24331807d103b 0x10ac290850306ee) (w 0x1b5412f86cf02d6 0x8f4121884902ae 0x1b3436086bb0482 0x25ae4b286d10d8e)))) (q (q (q (w 0x1aec0dc89070b29 0x9f42ca496d83ca 0x59427e84bb07ea 0x21240ab825f08e6) (w 0x15144b58241047a 0xd8c366896d0d7a 0x16524b5c9650da2 0x21404e496f9226)) (q (w 0x85447449718082 0x1b4a474c53f047e 0x133447e496b92d6 0x107c21586c90d8e) (w 0x132c4534973882a 0x25cc39386d512eb 0x21240c181870d9e 0x1af42a2825b04ba))) (q (q (w 0x1a0c4b586d312da 0x259436883630d9a 0x1b5429b858692cb 0x212c367842b0e4e) (w 0x1a0c4b186d10d9a 0x24a436381cf06c6 0x1b4c04581b90b2a 0xf161e283c892d7)) (q (w 0x1b440f2896b0d75 0x259407386bd12c6 0x6e44a143c986c6 0xea41ac83469287) (w 0x67c12685a30f1e 0x1b4436a86cf046e 0x32428f85410a6e 0x1af407286490d06))))) (q (q (q (q (w 0x258e4a181fb01ce 0x1b1c4b2c3a9015d 0x6e404585951252 0x2cc36a82370192) (w 0x198c35e894312c6 0x1b3406f80e70d06 0x33411b89649287 0x198c36386bd0daa)) (q (w 0x21c49488b5048e 0x16543418085120e 0x1b0c36681b91286 0x131c4b042478792) (w 0x5ac0d7494386ca 0x90c265805e92c7 0x258e4b1850280bf 0x1b5436784370e4d))) (q (q (w 0x151434186cd00be 0x1b440f286bd01ce 0x1b0c12386bb1286 0x88425142478792) (w 0x25ae320850e8793 0x1342123c2470da5 0x14f4414435f86be 0x25b641683ba9053)) (q (w 0x22aa3ebc28b0fad 0x256c1df4973863a 0x10ac367495b89a2 0x17a4bcc6c712ef) (w 0x14e4453497b8a72 0x17b43e8886492fb 0x374331887512ff 0x2606362895906ba)))) (q (q (q (w 0x206c361843709a1 0xefc33185ef12de 0x1b3c1ae8321080e 0x91c36289591302) (w 0x10dc18d895a9303 0x260e1be88ea92b7 0x25bc04e866300ea 0x1b3c4ad86c3008e)) (q (w 0x1924071835d12b2 0x256e12386c51302 0x1924040803b0139 0x1a0c06780d30cc6) (w 0x1b3a4c0c0c90b2a 0x26044ad89858a5a 0x25b24adc2470d8a 0x13624c3c8ad069e))) (q (q (w 0x131c36989898a86 0x21124adc95b0da2 0x200419c807b06f6 0x1b2448e86c704ea) (w 0xa2c144828d0fa2 0x1a841df88ab0bda 0x20061a786cb0d7e 0x20ca422c51f09b1)) (q (w 0x2006400807f04ee 0x1b3a419c82b0b9d 0x1e12400c8010636 0x2114400498b8f1e) (w 0x3540f286d1098e 0x256c35e82470d8a 0x25bc06d86489003 0x21941df86630642)))))) (q (q (q (q (q (w 0x19043e885f3069e 0x8dc23e850f0c76 0x111429a86c90daa 0x1b4c26d84d90d9e) (w 0x131c42288010d86 0x1b1406a81e50da2 0xe744ad86bd048e 0x200634182470d8a)) (q (w 0x86e10d893f0415 0x2604341839d12d9 0x203c369493f86ba 0x1b524adc6bb0106) (w 0x211629588450986 0x261a4adc80112b5 0xe742e9496f8986 0xc6c1e085eb0f1e))) (q (q (w 0x112c36188390d9e 0x35c1be896f09b6 0x112c3f548398d06 0x260623e850e92df) (w 0x1b4a4c3c237073e 0x1e744c386d50a6a 0x111436486cf0bd6 0x9d426d84d90d86)) (q (w 0x17b43e88339098e 0xdf41a7839d0776 0x198c41c86c701ae 0x1a0c12386c512b6) (w 0x2636456896c9073 0x1b14331837d127d 0x256c12388390da2 0x14c442286d09073)))) (q (q (q (w 0x20e612386c51072 0x20a436a85270d9d 0x20a44c286d09053 0xab40c381ae9053) (w 0x93c11f80e304b2 0x86445286cd08e6 0xf242f848458a72 0xc8428983c108f6)) (q (w 0x139c367870b0856 0x32407186490d8e 0xe3c1b988450d82 0x14e43df846705c6) (w 0xdf43668219114a 0xf26362835d0cc6 0x1b4a2f8c0cf0d05 0x1af436288290792))) (q (q (w 0x200435d895b1072 0xdf41ae898d048e 0x17c441c86bd1052 0x91c362895b0cc6) (w 0x864465870a8793 0x1b4436985431312 0x1aec41c86bd0792 0xfac08a43c99002)) (q (w 0x256436243eb804a 0x24aa400c2470be3 0x96c28f882992ee 0x20a241cc6cd047e) (w 0x1b1c41c86d50a46 0x14c4277896c9053 0x1b441a682470d8a 0x20a2277c3c906ce))))) (q (q (q (q (w 0x42e4b481d50216 0x42c087893b07e5 0xce4138892b082a 0x26141a385dd0fa2) (w 0x1b1440084ef0d7a 0xd9c368834d048e 0x24a44bc410b8792 0x17bc40d84d10372)) (q (w 0x1b444c2834d0776 0x91c36283c906ce 0x1b144ac810b0192 0x203c331410b848e) (w 0x1b14085837d0da6 0xf240478595048e 0x69c18380628217 0xc34034806d0566))) (q (q (w 0xce41db805304e2 0x1f442f586630c92 0x1e3c03e841501a6 0x25b449586830bba) (w 0x1654020834711d6 0x1aec1b386d1069a 0xeec4bf866280c7 0x17c403180c901ba)) (q (w 0x18e35d834d0d8a 0x1a62f5878f0c65 0x374047889d0b29 0xefc069868289df) (w 0x1924190898500d2 0x87c1a684ef0d9e 0x37412d8539115a 0x138c3f94069843e)))) (q (q (q (w 0x143c28682f30906 0x13be3c7879d0686 0x5bc138860b017d 0x11cc1ec889f07de) (w 0x107c21586c90d8e 0x173c31084d1082a 0x1b2c35f86a109de 0x1b5445686cf02b2)) (q (w 0x90411e824302ae 0x37410f80690462 0xdf41bc86d30cc6 0x2614031837706f6) (w 0x42c35d81e50d7a 0x1b1436683670da2 0x18e1e4834d048e 0x1e742f988230a1d))) (q (q (w 0x149c26886210c56 0x1afc3508069886e 0x564118831b0d96 0x904366823d02ae) (w 0x90c36a8683073e 0x150c389890a8217 0x1b34120810b0da2 0xda2085c21f01ba)) (q (w 0x37410f825b0a86 0xd34362810b02df 0xc6c034410b8d86 0x166c47b814a80d3) (w 0x143c241806903d6 0x149c1db85eb0f3a 0x55c36a839f02b2 0x90411e82430d06))))))))) (q (q (q (q (q (q (q (q (w 0x42c1bb816f0462 0x1b2c35f86a10d9a 0xc6c12583c9069a 0x91c36280630d86) (w 0x22d404c88828217 0x219436886bb0a86 0x1b2c35f86a100d2 0x1b3411e815702b2)) (q (w 0xefc2f687d10482 0xe7c1a6831b019e 0x1b5411885270d06 0x133c1b440698486) (w 0x32402f86d482df 0x1b341db83b90a4e 0x165604788b483d7 0x7ac1c887171159))) (q (q (w 0x1aec43287d10bda 0x1b442a184c70b2a 0x198c034837d02de 0xc6c1e4834d0216) (w 0x91c36280630d86 0x23aa034c6cf0da6 0x5be1be810b80fa 0x1ec20f5c78f0ba5)) (q (w 0x71c1f2459586ee 0x3543f8459b867e 0x17c61a386830f1e 0x7de20581f70819) (w 0x1e1423e85e312d5 0x1f442fd859a8c93 0x3541ce83be8b37 0xd344ac85f08d07)))) (q (q (q (w 0x1a435e85330792 0x1b1403186c30636 0x58a031c6cf048e 0xdf44b640698322) (w 0x1014184834a82c7 0x90c4be87170b0e 0x10ca1e4c92f0996 0x76449745f1903e)) (q (w 0x7da0ecc127091e 0x2006262843f07b2 0x206e262843f09ad 0xbe2411c31b105d) (w 0x1e3c240828905ea 0xbe63e783fa85eb 0x1c7c12f4829868a 0x18dc25140e181c2))) (q (q (w 0x20e626187168c6f 0xab428b806910e1 0x9d440548459022 0x232e1eb841b115b) (w 0xab247bc78f0691 0x8f416e493f830e 0x2c4062495990f6 0x243e487833e8163)) (q (w 0x256e1eb841707c5 0xeea41dc03f1075 0xe6c295837d01ae 0x1e3c42a4969869e) (w 0xe74067896c92d7 0x16602c81f292ef 0x140a46dc8db054d 0xdf405e497f843e))))) (q (q (q (q (w 0x1c34334835d130b 0x1f1a1aec0e701ba 0x87427e498d80ea 0x9a4c7c47309ce) (w 0x9941a4499180b6 0x26561a7870c9327 0x166241cc5351071 0x1666131826506b6)) (q (w 0x130c289894f0a2d 0x265e02686be929f 0xeea3fbc3670fed 0x39c1e649998192) (w 0xf641f9499b8a8a 0x99446d84d0933b 0x181442f48db84c6 0x26861a88872933f))) (q (q (w 0x227a4d1c44709b5 0x67425449a582ca 0x10843c88952934f 0x1c2418d83550f0a) (w 0x26ae1ff87149353 0x26124d6c03f04c1 0x14b438e49858fa2 0x26c61ce8688935f)) (q (w 0x1afc083898d03a1 0x1b640dc89b103d2 0x2636131826503ca 0x19a41a189850bb9) (w 0x9940dc84971362 0x240c43249858e1a 0x5a481c35704ca 0xddc3928261043e)))) (q (q (q (w 0x1f1c03a809d0672 0x98c481866901ba 0x17743e889850db2 0x263437889b10686) (w 0x5e386835704ca 0x49438a841f0e39 0x91c3e3c1090276 0x1e3c31084d1009a)) (q (w 0x5c132834904c2 0x182e131860a9207 0x5c48189ad132d 0x2616092813a9207) (w 0x109435f87150212 0x4944d5498d887a 0x91c084813b0232 0x91e1338265009a))) (q (q (w 0x1ca439280e700bd 0x1c6429785210de2 0x26ae38e89978a3e 0x5c4d583531205) (w 0x5c3f58720802f 0x1ca41cd89a8802f 0x1c944a185350e1a 0x1c7438a84c709b2)) (q (w 0x240e00b891d0896 0x265e29689970e19 0x23de26888f70c41 0x99438e899706a6) (w 0x240c3908017082a 0x240e4cb871c802f 0x1f1c35f49ab89a2 0x19a440786d903ce)))))) (q (q (q (q (q (w 0x1c3405e837d0e4a 0x23c4c6870906c6 0xd242ee87d1012a 0x2f61308265069a) (w 0x134412389af0e19 0x17843028095017a 0xd341a4878f0c42 0x26aa05ec26104ca)) (q (w 0x1e3c31080bd082a 0x2f6132834d0692 0x1afc1ec810907e5 0x26a420a843b0e2a) (w 0x1c241ce871d0b32 0x1c841b283670e1a 0xd242f08897017a 0x98400b834d04ca))) (q (q (w 0x15842be40178d12 0x166438e42478072 0x15f6210871c8ac3 0xddc23387970e51) (w 0x1e3c43983e110aa 0x16dc39287d10bf6 0x99421685990b72 0xd3c388826704c6)) (q (w 0x1e5e29a84d88b33 0x215438a899f0bc1 0x1e5c26d8729088a 0x131c38882650e4a) (w 0x1f1e2cc8709069e 0x1f1c4c6c41509b5 0x131c2cc870906ce 0x14b447b4599802e)))) (q (q (q (w 0x1c841ab88f78856 0x5c38882650b32 0xf841bb88d086af 0x23460e184b28b33) (w 0x13421abc3570e39 0x250c39248ef91de 0x26a61ab870d133f 0x5c388842b0e39)) (q (w 0x1ca24d5c9a90e42 0x151402f871d0e4e 0x1c640f286f101ce 0x26a439083570e1a) (w 0xd5e34489ab0e4a 0x1a264d489030e41 0x17ec305895107c9 0x1c4413382630fa2))) (q (q (w 0xd5c36c81b9002e 0x1a244d48721109e 0x26a41a98720802f 0xd5c4d5801686af) (w 0x1c844cf8994802f 0x182e4c9835786a6 0x225c4cf85610e19 0x1586384860b0bc2)) (q (w 0x15841b387c70e39 0x25ba305c99f0e1a 0x1584305868986ce 0x182e263898d0ac3) (w 0x1c7421d89850d7d 0x9a420a801d004a 0xd9c384857d0e2a 0x158600b85610c16))))) (q (q (q (q (w 0x15f62068305052d 0xd74378460b881e 0x7a404e835d8fa2 0x1afc1a480bd0bba) (w 0x740118025130a 0xd5c00b826504c2 0xd72130c5610e42 0x2741a485dd03d2)) (q (w 0x9a405e801d0046 0x1c841ab801704ca 0x240c1af40bd8ac2 0xffc40f862106bb) (w 0x1c2409d84250232 0x99400e827d004a 0x1584390801704ce 0x98438a80bd0d7e))) (q (q (w 0x91a130c01704d2 0x254c23f811f063e 0x207c2df83fb07fe 0xd7c46d86210c56) (w 0x1c743848715132e 0x994095844f0886 0xd5c1338009000a 0x98420a85610e42)) (q (w 0x1405e86be800b 0x99447b871c800b 0x1c442b0872106ae 0x214c36c4009800a) (w 0x1f44334833f00fa 0xd2404e85dd01be 0x9a446b801d0046 0xd5c00b826304ca)))) (q (q (q (w 0x26004870d06c6 0xa0c011849310a5 0x5e00b80050012 0x24384843106b9) (w 0x1438885610e42 0x2f42cd8622817b 0x99c13180170db2 0x1c84384843106ae)) (q (w 0x1400487110ac2 0x260838852800b 0x114a00bc3510e75 0x6ec0e640bd830e) (w 0xa3c2574247820e 0x98e0d187e484c3 0x1022132c4cd03c1 0x33c4364267898a))) (q (q (w 0xa9a141c37d10ca 0xd5e219828b025a 0x17d21aec4cd10c1 0x894333435f8a4e) (w 0x11fe1ec85ca8813 0x124e0ab885b11f1 0x158603d807f0015 0x17d621284370ec1)) (q (w 0x55a334c81112e9 0x13fc27d817503de 0x1dac00685ac83df 0x8400c81368d7f) (w 0xc7406983be8de3 0x11fe221847e8e13 0x1c3625d821f09f9 0x86c388c4bd0aa9))))))) (q (q (q (q (q (q (w 0x90c29f825b0416 0x25c42c7421b8996 0x208c354471586ce 0x3541cf834d06ce) (w 0x10cc3e783448e33 0x234c2c743458516 0x484393c84b0e3b 0x131c0dc86b103c2)) (q (w 0x163c378861e8e53 0x11141ad86a88de3 0x1c740fd88950d5e 0x1aac35980d5073e) (w 0x131c1a684db12c2 0x214494471d8d42 0x1f960dc858f0f8f 0x25841b089650d51))) (q (q (w 0xc7438a86a89047 0x7c035864701d2 0x21418688530b8e 0x14ac1cf858f105e) (w 0x198406688230d56 0x1c743f286ad11fe 0x1a9434086b90de2 0x6240c781850492)) (q (w 0x131c0dc814d0482 0x62635887270462 0x60c00f830d00d5 0x171c41780e90316) (w 0x1c74483884b10a6 0x1c644698085010e 0x163c11b80d5073e 0x1aac35286b30d02)))) (q (q (q (w 0x78428f85410a86 0x252435c84c70372 0x62439486b10fca 0x1ac1b384d880d7) (w 0xe7c1a240e9898e 0x3b44a186810d56 0x49c35780e90d52 0x1ab40dc81e1109a)) (q (w 0x1ac43f289490d72 0x13641a681890e52 0x136404784c700d6 0x4da035c4c700d6) (w 0x9044aa40e982ce 0x3b414583fe8313 0xd944b3418b81e2 0x1ae03586b6831f))) (q (q (w 0xf921a2c47d07f9 0xffe07880eb04ea 0x1bc626886230bf6 0xf2238ac0850b1d) (w 0xffc35443c98a72 0x21430f47198d5a 0x1ada393c58f0e3b 0x6409d4729916a)) (q (w 0x7a43524019820a 0x1ad439386a10e52 0xe44493406b80d6 0x1c9e28a851d0a3e) (w 0x1aa394c12711f9 0xe74340406b8e2a 0xe7c06787b08e2b 0x11dc27e47e586fa))))) (q (q (q (q (w 0x43444f4823870e 0xe361c683fc909f 0x135a170c2e10501 0xd12430c4c30a76) (w 0x135a076c0f101da 0x82412343458a7a 0x34c1ce89728413 0x163c27c86810c8e)) (q (w 0xa1c14b830705f6 0x23bc0c543078536 0x172a323c359084a 0x10fc357457d8afa) (w 0xffe41083fe90db 0x1372410c1bd03c1 0xa1c23f489586ca 0x23de06e825a91b7))) (q (q (w 0x374434c86904c5 0x97a47cc6b1106a 0x1aac073886990d2 0x23e419e866106fa) (w 0x1a8c35881fb038a 0x148435c48fd80d6 0x147c358805f0d66 0x1ac35181e50d4a)) (q (w 0x1aac432866080bf 0x1a9402f80e701ba 0x23fe03586a303ca 0x1bc2481c3530d6e) (w 0x79435246f18862 0x1ac35180e7120f 0xcf403e8660924f 0x1ac35183770712)))) (q (q (q (w 0x13fc0fd81c892a3 0x10dc268862d0ab6 0x1ac35180eb01de 0xf341c8834692a7) (w 0x249c4a986a906c6 0x1f435b84df0d66 0x249e03586a306a6 0x249c483c545120d)) (q (w 0x3c4077861b0f1e 0x2544481806b0d46 0x23e2481c6b706a6 0x79435086a5043e) (w 0x23e603586a303ce 0x5de172817708ed 0x23e2172c363106d 0x1adc4818661120e))) (q (q (w 0x1ab241bc06b0d46 0xc1c481c6af08fe 0xc1e1a986470de2 0x1aac35a87150c65) (w 0xc661bd83188c8f 0x1ad441b878f0c8d 0x9ec2bf859c8c8f 0x219421b842b040e)) (q (w 0x23f42a286ab0d66 0xcf419f81c905ae 0x504075800301de 0x1a8435286b7028e) (w 0xe03586a303ce 0x12c4c281090b1d 0x10ac35486af0d5a 0x1aac3598307083e)))))) (q (q (q (q (q (w 0x1f433088f90a8a 0x105435286a10006 0x1adc26881e503ce 0x23fc1a9806b0d46) (w 0x1adc32385910c42 0x1aca001c6b506a6 0x1a9407386ab0a5a 0x1ac35181e500be)) (q (w 0x1a041ce887480bf 0x21a406480e70d56 0x1a8435888f90cc2 0x50603586a303ce) (w 0x107c21582871205 0x1aac35c86b3095e 0x7220a3c5450a72 0x50433081fb00fa))) (q (q (w 0x1a94350814711f2 0x17c26881e503ce 0x156c3c785ed0c46 0xc2ec85cf0fa2) (w 0x3ac07786b506a6 0xe03586a30d6e 0x219402fc9430d55 0x1f40e485970bae)) (q (w 0x3bc0fd821f0cc2 0x3ae03586a301d6 0xe7406487a704b5 0xc6c1db83c10736) (w 0x250c1b386ab0d52 0x1acc4c484ff06ee 0x1c620a0c4c701d6 0x3b43578445087e)))) (q (q (q (w 0x186c35c86010bf2 0x3bc26f84e70966 0x21e2076c41501e2 0x21ca077c18b10da) (w 0x3bc35440f19012 0x17ac1b385fb103e 0x13f423381410bda 0x105435980eb01da)) (q (w 0xc26384d71312 0xffc0c540ef8d6e 0x114435786ad0d52 0x135c20a8447089a) (w 0x78c3504141898e 0x1a8c07786a50282 0x1a8a077c00300d6 0xd1a035c06b03c6))) (q (q (w 0x1a0c34041478736 0xc6c0a3878f0bd6 0x1a8426387f70d52 0x1a9435c86b300d6) (w 0x15042a185350d56 0x1ae35b800301de 0x17a077c38909fd 0x17e35b8003069e)) (q (w 0x5ac0c380e1035d 0x20e40de8373071e 0x13f43e1897d04b2 0x3ac12183c909fe) (w 0x149c07686a50d72 0xecc26b86b30a66 0x147c0a084c70d62 0xc35b805f00d6))))) (q (q (q (q (w 0x38402686aa81c3 0x1ac28f81410d42 0xf4a001c00300be 0x1334394405f85fa) (w 0x38601f809c80d7 0x263a075c0250501 0x130c3cb40ed8a72 0x51e26183448283)) (q (w 0x7da0c5c41905cd 0x111413341f7898a 0x1ce03b807284cf 0x8b203bc41710bd) (w 0x14a44c3422d89ce 0xc1e27387c285fb 0x17021a2c5390ffd 0x115c23743c986a2))) (q (q (w 0x76626681d887ff 0x192210dc0dd0435 0xe9417a446f8a4e 0x15fe265884485eb) (w 0x155a2c7c39b105d 0x7a403145578a6a 0xc1e29a830683d3 0x7622cec35311d5)) (q (w 0xe6c23741d98492 0xbd618882f488df 0xada2c7c52b0b1d 0x196215bc2b50046) (w 0xce2024c6d10092 0xc3c01885610f1a 0xc15282a7062e 0xde41bd82bc854f)))) (q (q (q (w 0x17061eb885c862f 0x2fa2ebc8d1067d 0xce20bbc50302ee 0xd4413a864791ca) (w 0x198629b88428c93 0xf92340c3890ccd 0x207c44b85fd06ae 0xd4443985cf0baa)) (q (w 0xf4a1abc37707ae 0x158418b432b8656 0x1a860018873067e 0xfea351c0850b55) (w 0x1a961eb83fb8516 0x1302154c2a90ef5 0x1a7a354c4e70996 0x1cda355c39d0736))) (q (q (w 0x18be31787550862 0x1cda356c52d0ef5 0xf32357c321063a 0x14d4421405f80be) (w 0xc941d683ce8d63 0x1ad6092892e8d67 0x143a35bc7c511a9 0x11ac3f946b991b2)) (q (w 0xc1f283e305b2 0x13841d085088de3 0x16d62da82928e2b 0xeea38cc47309f5) (w 0x292394c3bf05aa 0xc24340a58006 0x1536001854c890f 0x1542005c0030015)))))))) (q (q (q (q (q (q (q (w 0xc03045518006 0x1616001858480c3 0x8ca0a5c0030295 0xc3f942338006) (w 0x13be00184ee8f1b 0xeba001c0030ac1 0x1e14244456186e6 0x173430681970646)) (q (w 0x1274176856d0f1a 0x1422c83bf0e52 0x1694126834f02f6 0x165c2c9878f0be6) (w 0x1c8c28780d50b22 0x14ac1cf850d09c6 0x11432a4197846e 0x18c0cf82fd024a))) (q (q (w 0x25ac2f5432383c6 0xc5417983bf0adb 0xbce1cf850f0912 0x121418ac3170f61) (w 0x4e419181a105e6 0x18c00280d5027e 0x162c2c2819303c6 0x11640bd814b0c1a)) (q (w 0xe7c28684e30a1e 0x1d820d0c2370a56 0x111c18a8481090a 0x56c2c2834f0342) (w 0x138c287845902f6 0x65c0e480f3000a 0x228406a81e300c6 0x8dc295839f0a1a)))) (q (q (q (w 0x1cdc14e84ae82b7 0xd343ec833f06ce 0x16943e885a30f1e 0x5ee3f5852b049a) (w 0x542bc80f904f5 0xcfc18d85c50f1a 0x1fac1a687d90e52 0x11640bd84830902)) (q (w 0x1427187230a1e 0x17cc2d287d10a1a 0x56295824d0b52 0x5ee3ef831b0e61) (w 0x1d843aa80f9090d 0x17cc3ec872902f6 0x5ee295824d0b52 0xd6c39b87df0e61))) (q (q (w 0x111c226845102f6 0x1c8c287815b002a 0x65c0e4800509c6 0x228406a81e300c6) (w 0x8dc295839f0a1a 0x12ac16d878c802b 0x1d5c18d80f9077a 0x1d8c22484430e72)) (q (w 0x11643ef84830902 0x17cc2d38221082a 0x1de4295824d0b52 0x56e4c585ea81f3) (w 0x1d8c0228125026d 0x1de40cf82fd0cb2 0x1c8c28780f90326 0x724079800509c6))))) (q (q (q (q (w 0x540f18063032e 0xe7c450850d03ca 0x3e611b852b01aa 0x20120bdc0811009) (w 0x1de20d0c985007e 0x3e40d0876308fa 0x65c0e480f3002a 0x22840f281e300c6)) (q (w 0x8dc295839f0a1e 0x3e60f18062802b 0x29a037c06f0189 0x1042053c2bd0ad2) (w 0x1e1442a8761050e 0x1ca417680a6832f 0x1e3c07a85eb077e 0x1ec03e84590bca))) (q (q (w 0xd9c0cb8736814f 0x29c1a341978fd6 0x1c8c28684e3000a 0x14ac1cf80d50a1e) (w 0x561a78015046e 0xf6409284430819 0x68608c8136814f 0xe5c13a815d07c1)) (q (w 0xc6c3aa876107ae 0xd6c1df8729061e 0x17cc31d85fb073e 0x1054002824d0c82) (w 0x66c07c844d088e 0x35411b80150c86 0xcdc0e4415d8a56 0x52c24f81b3077a)))) (q (q (q (w 0x3cc2bb83e307ca 0x4640158137023e 0x66423e804505ce 0x2841eb8077032a) (w 0x1ccc398872f0e6e 0x17ec2ad839f02ba 0x17cc31e86030c76 0x78c12681930c82)) (q (w 0x11442268447082a 0x54321819b01f2 0xae29580d5046e 0x16820a5c4c70fed) (w 0x52c1b581970636 0x4f409081250a0a 0xf5c1c6415d8326 0x127425087310e5e))) (q (q (w 0xdac0cb41958636 0x57408481950a0a 0x4f408c81250242 0x52c31e883d027e) (w 0xe7c32085f3077e 0x9340c980f90056 0x8dc00a86430336 0x195a015c52b01aa)) (q (w 0x11435780a10636 0x17cc1df814b0056 0x93407c839f0c82 0x8dc00a86430336) (w 0xae1a7852b01aa 0xaf2050c35b0e71 0x984148833f0006 0xacc1388395095e)))))) (q (q (q (q (q (w 0x1d8c3b680050532 0x1dfc249867a82bb 0xa141be810307da 0xddc3b782b3004a) (w 0x57415f88a90096 0x4fc09e81250242 0xc6c3bc415d8096 0x5740cbc739032b)) (q (w 0xeec1df8729061a 0x18ec3e8839f069e 0x19042f9863d107a 0xac07c824d0326) (w 0x54321819b03ca 0x57629580d5046e 0x256a0d9c44f032d 0x11243b18779093e))) (q (q (w 0x18ec2fd81950e72 0x1f020cac1b30eae 0x1d8c09b87790232 0x98620a84490096) (w 0x1d5c0ca80f3032e 0x64c31e86030366 0x3cc19983e4832b 0x1d5c3b1826107ae)) (q (w 0xef4050844f0892 0x57420a8195077e 0x64c0f280f90056 0x17ec30185f3049a) (w 0x18ec31e86410336 0x14ac11b80150c86 0xe3200ac0d5073e 0xae1eb847d082e)))) (q (q (q (w 0x1802050c31b0951 0xf5c35282750b36 0xe4c1bc87b082bb 0x65e41d8804832b) (w 0x1d9a0d9c3d71159 0x1df2130c4c3098a 0x1d1a13dc74d0a66 0x9ee13d85290a56)) (q (w 0xa163a2800d0b61 0xa9214ec00b0579 0x4e2159c30f0512 0xd0a00dc13d0036) (w 0x12f427d42e786b2 0x5340a9822885db 0xe641c985c482a7 0xbce408851c8453))) (q (q (w 0x13f217ec1250825 0xfc218ac45f08ca 0x117c16283ef01d6 0x133405340eb88c6) (w 0xcce20f876a8647 0x13ea1acc5430ee5 0x1dcc18a821f071e 0xb3c16284650766)) (q (w 0xb141c7436b88be 0x117c27d804d059e 0x1dcc18a821f08ca 0x4a40f0438d8d9a) (w 0x1dcc47683148727 0x131c4c4415582aa 0xfb614582a4877b 0x1daa208c00b0b69))))) (q (q (q (q (w 0xd944c444858a42 0x118c266840c8913 0x1d7c24ec12508c2 0x1286264897c893f) (w 0x1dba25ec04d00c5 0x794373456983d2 0x118426682fc8aef 0x79437f42fd88c6)) (q (w 0x57c0b083e28af3 0xf8e38e858c82bf 0x4ea2c5c4c31025 0x1a5a2c6c03f020a) (w 0x14d43b9459181aa 0x222424c86a48b2f 0xd8c14587348933 0x16a63c888888b4f))) (q (q (w 0xc6c14587850ea6 0x3ae1a7873501d6 0x3ac2dac3670fd5 0x118c23081f70ebe) (w 0x14d43bb839b0ed6 0x3ae48485410e8a 0x17ac256881f07f5 0xc6c21083bf0d6e)) (q (w 0x1dca0fbc39b08fa 0xd941c740eb81d6 0x87c4c482cf058a 0x11943b9831509f6) (w 0xb161ac84c508be 0x1ddc23e835102b9 0x1dcc0aa81410dce 0x1dac162875f082a)))) (q (q (q (w 0x114439a844d0ea6 0xdac3a2836501d6 0x22220aac359071a 0x1d4c223875f0516) (w 0x1dac2288735089a 0xedc2f785bb01d6 0xf0c3a285330636 0x253c0a08391069a)) (q (w 0x111c0aa86ff0596 0x3ac3b584510e6a 0x119422f84fb06ee 0xd541cd83b6858b) (w 0x1f444d043158636 0x11f41bb86a50c02 0x119427d82c50eee 0x111c3af841508be))) (q (q (w 0x114439a844d0ea6 0xb163b980eb0ed6 0xd661f088910549 0xb1426981410ee5) (w 0x7da1b5c0eb0d9a 0x1d142c881f786aa 0x1d7c0aa86ff0a82 0x1dac2288735088e)) (q (w 0x3ac36682c50a3e 0xb163b9836b0eee 0x1fd21b5c4bd0e89 0xf0e2cb838d86ce) (w 0x1a5a231c39b12d9 0xddc28081fb128e 0x1ddc2a4859108c6 0x117c232838d0786))))))) (q (q (q (q (q (w 0x14cc1d982c5033a 0x1d7c3b581550dfe 0xf0e1a780eb088a 0x8c41c881fb0fb1) (w 0x14d445386b10fba 0xb140ce845f08c2 0xc6c0aa86ff0a66 0x130c3b583c30e6a)) (q (w 0xf0c39a835b0ee6 0x165e0aa86ff0b22 0x55437f82370d2d 0x1d7a2e6c5970eee) (w 0x55437f853303ee 0x1ddc3b583c30e6a 0x17343ec41f78b2e 0x1cd418d8533033a))) (q (q (w 0x24540fd876b0786 0x7dc21f81e30dce 0x5440aa86ff01d6 0x1ddc1cd82c50256) (w 0x11a43c640eb8b2e 0xd6c075415188d6 0x1bfc2c883c30e6a 0xb14095836b02aa)) (q (w 0x55641f88d481d7 0x221405041f78516 0x119426588a28143 0x15419f42c588c2) (w 0x14fc162435b8006 0xb1629c82c486d7 0x12aa17ec2fd0ebd 0xe244bf43c385aa)))) (q (q (q (w 0x1a2c3b744618a8a 0xf8c25e446b81d6 0x1e641bb84fa8b23 0x119417385dd0fa2) (w 0xb9e075876f08be 0xbf614385a705f9 0x1a5c03e83a905cd 0x117c2a284610cee)) (q (w 0x1dcc17e83630e6a 0x121440e42e78dce 0xec403e899b06ee 0xb3c16584610cee) (w 0x1bfc173850508be 0x3ac3b786e703ca 0x1d143b984bd0b22 0xb3e2c887448597))) (q (q (w 0x1dbc16785790dcd 0x1ddc3a2836b01d6 0x10e43b542cb8596 0xb2c075876f059f) (w 0x3ac199876e85cf 0xb9c366849f0596 0xff2165c2cb082a 0xb9e23e88d5095a)) (q (w 0x3ac3b7852308d5 0x15a2165c2cb0eee 0x15dc1f186ff01d6 0xbf637f80eb0ede) (w 0xb2c17e82c50ee5 0x7600e8280858b 0x3ac3b782cf0589 0x1274199875e8503))))) (q (q (q (q (w 0xa0436682c5082a 0xe02075c0eb0ede 0x12a2140c5670bce 0xce2162c2f705d6) (w 0x186a165c279119e 0x116c22e81490aca 0xb3e13c83388293 0x1c6a175c2190811)) (q (w 0x1a3a17bc2190a8a 0xbf610c825f0a8a 0x1d62199c4e50c35 0x85c1a0436b916a) (w 0xa2414e42178106 0x151412f427784ee 0x257433343818432 0x257433f43e38e0a))) (q (q (w 0x85e06e82168813 0x85c33e87bf0cfd 0x86444985b088bf 0x1d1a230c1b90e96) (w 0x1bda232c74d0a42 0x24aa230c6df08c2 0x117c1f1446b8a46 0x90c10f88f688bf)) (q (w 0x3a24ec539090b 0x22cc0dc84971126 0x7a4230837d07c6 0x218c12d449f809a) (w 0x11ac37744e589fe 0x1bb4332821f0f5a 0xddc1be849f0dae 0x167402681e908c2)))) (w 0x8c3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008535035191302),(2,67),(4,125906229469332),(5,1842008532686258180),(6,1053962173398220933),(7,10470064156),(10,4685909879624235917343),(11,16913072217),(12,8560104494653659848837),(13,1044931881915957381),(14,112163609419913),(21,316951037621258201802096492582),(30,62871559003799854209179781),(36,9150490359409638965264),(38,1843241),(39,7969930299079092404295),(42,2150183033198643116711202311913476),(44,66498963782546637051822213),(47,9445746396616225054880),(48,389300641935232441916208542080817074249745),(49,1376296),(50,1540287703718494281),(52,135255970693295),(53,1071984270167023791),(55,86441664369572614550757395),(57,1860015785242763283),(59,13208440776058035019846),(67,139100368904325),(80,874024357531165756010856521776),(81,17181909217),(82,2150128559605231334346751075393563),(83,1108016365720871081),(85,66498963705999737239085196),(87,30528845261952103863279645),(88,708130115659372115452030607389),(89,9445881522748195840181),(91,27807802878564067291856908),(94,139654017433777),(101,138547123134529),(112,972870438983204997),(116,6973648475517619568776),(117,235),(118,1148557008569901229),(119,9445872513899069669533),(120,1607840598483206217),(122,3547423),(124,11274821685),(126,10773132750418941878276),(133,423388948413718557),(143,1324083581899038726),(152,109959283810345),(160,140204713124056),(163,140204444549313),(164,1860206555610644498),(165,16711753897),(168,2292182188181463838263381710028846),(169,864795044384989340),(170,316951037953344632224653967430),(173,1589827299820945481),(174,33249297426095926753697845),(175,13134550210374361653293),(177,4722803383716452499485),(183,436900846807457821),(187,633901773084911518938060529812),(189,136349979156600),(192,124825649438156246720233486),(196,1107991623152033961),(197,13208413752811003355174),(199,17114800353),(202,4722803382067185057812),(203,9150557930998920880248),(205,3547457),(208,792726454156722215),(217,31435871794171488485277716),(218,9445786914167584981137),(219,1819486138784964626),(236,1153061707843117231),(238,77380587570812985120686244),(239,136904298922177),(244,11275280449),(245,27716730953),(247,77380587633866128682901678),(249,8117549265122437005452),(250,135251876954175),(251,316951037953344632224653967433),(260,1031430430090764457),(261,1053948428361777309),(263,1053946228801650845),(267,8412706195644597207197),(269,1148546562941001885),(272,3481969),(276,14610298741271156064322),(278,9408969986663605567636),(281,4259616578594857141790073091914923799635935276),(284,115457138711704185023717407),(285,9445872482560035258516),(287,1148546560793501868),(291,1031427681311695017),(295,77078356106902126760206496),(304,136905774579814),(305,1053948428160475305),(306,127006345150630),(307,16711999689),(308,1613956),(309,1630340),(310,1728644),(311,1859716),(315,2150158270166432550494117516427270),(317,139653010169921),(320,262472305979671133941301526556),(321,38689205319405180285083677),(322,1008926177124515936),(329,12027736546106405347334),(330,1135011022027219100),(331,13826064583),(332,15436726471),(334,262470492037476332790507159556),(339,31060567259791251540058258034441628011458411700245),(340,139654889218169),(342,1153061708313116862),(345,99135754568064471581401156),(347,70126110225834137407889544),(350,15053020595190753755202),(352,1679492),(354,111225898279992692591681584),(355,1695876),(357,107606942200102012205072461),(358,1794180),(359,1531279404817907789),(360,572010483688054813),(366,1053947328648847525),(368,130305551278212),(370,1013420428419661972),(371,7748766872353378643851472991404070),(373,1139514621720789020),(374,1153060608667254963),(377,77078245480485830585467052),(378,15237582624165078884425),(379,76472970819353782246613160),(380,12654961887705280823366),(382,76471679349086047502598174),(387,1148557009912176828),(394,106390195064589518612693065),(395,15053020599040051101762),(396,106390195001530327132381216),(401,130857387729065),(404,138553767559237),(405,77379554481080115246923921),(406,4543769844176756042334519537270920),(408,1786067),(409,124836496411929454764834866),(413,29319919527915765629190164),(416,564567155771003225575670390932),(418,631425893227580086235621040293),(421,131407076245678),(427,66796988920401885345120297),(428,2190757759251544668352068463411268),(429,37363426875251296802575739917720743014302249697284),(430,1126026915603955899),(431,871548175221081539510446325777),(437,1026926830060470372),(448,9335065917328211706016),(454,17181909193),(457,9076834016644946051240),(458,38690312137562053356797984),(459,106390194929469434559201311),(478,139104932790465),(481,911162558709718157058307104816),(482,9335178524913900683425),(484,56631627423780),(493,15436906723),(497,105565263495196),(501,1049447026616762533),(502,99135754595086069412732996),(509,13208364209916567371849),(511,32946918338680239438708780),(515,4722803376017522294813),(516,1144053405720756252),(520,252563344724350999821138575364),(537,1612345298226061350),(553,139654017433774),(559,68916889100670195147997212),(560,50779349004306304832184340),(561,4722938493354809950240),(562,1144037459312451680),(565,572023680109650014),(566,76776124449310096210509926),(567,4685981958111477964862),(570,864757655955570729),(571,130307430383788),(572,138554371571884),(575,127008962560169),(578,1153061709319512221),(579,314470321470415540720478142508),(580,1139547611433017537),(581,13503584176538181550126),(585,76473266007791356970631325),(586,139654017376430),(587,106115020243101),(588,59489605721532379004811555042629328966),(590,140204712665245),(592,9408979019154983493822),(599,188025011970118),(601,229256362475570),(606,1843368),(626,63475829722052425678556518479635144798),(631,4605278129172223807062872598278588722674384940),(632,103670111835338168452448336),(636,936835043887792261),(643,1153060604975915181),(648,6641368351272113438760),(652,572010485164589076),(653,9298226493818341236872),(678,1751936540138848260),(679,194069977038868),(680,1787965337157812228),(681,38387896215216009163317279),(682,9445840957362442461344),(683,126039925673850290874024004),(684,1531277205525733396),(685,3547445),(686,227055460089926),(688,123160269398222),(689,77380661420841874503508146),(693,103064505213886385210654752),(694,1589840493960429638),(696,14942340130748496445506),(697,3252519),(698,3285285),(701,3285287),(702,74357498236005667636060326),(703,9445881512302029979820),(704,314470925933212749247080030237),(705,3285319),(706,1842030525603495980),(707,1153061709319389359),(708,3350845),(709,140204713124072),(710,1044934630695026821),(711,4685909892269961912352),(713,3416373),(714,66797874337091978355015700),(716,7221171720673890716718013046562884),(717,126034354072509867390173237),(718,66526762467348),(719,15301902436),(720,13422854216),(724,103669558451027056335069254),(725,12885983296),(726,1081456),(727,15436120166),(728,15033466976),(729,12080676916),(730,16712007881),(733,3449161),(734,22079537222),(735,3514697),(736,107598235332395619655786537),(737,107598382910851808959569961),(738,14610298737421724516418),(739,8412530547011919970441),(740,1117012568181407864),(741,1044962122311188649),(744,2941269),(745,22952001609),(747,1032544755960121347877407989797),(749,623996135822102931948101140628),(751,9445872513899271258316),(753,3514711),(756,1035937877538168884),(760,1860043277731438630),(762,126451958227017),(765,3416421),(766,3481957),(767,138550545686593),(770,3481959),(772,1603340298196131876),(773,9076843046387410600102),(775,14942340133497141215263),(778,1035926878865449012),(779,1144039663100477509),(780,1044953874295750788),(781,227057339220018),(782,815249400431542405),(783,99517144924293),(786,1026919679208005684),(787,1144039658134380649),(791,125357748330601),(792,138553766912105),(793,22952222814),(794,126451958227045),(795,115759370103550851404333136),(796,8412616116501197168692),(803,31435465907250673673076744),(804,3837377681476855341064),(816,9408979023553500029150),(820,9445881522748464644268),(821,1153027619291521184),(832,9335065932722111774748),(833,106390194929467784755159071),(836,16711983305),(848,462801633332184017381191570540257448730630),(849,105565264191552),(850,13208364209916567396425),(851,1026924081684324520),(852,1148557008368713906),(853,17046446175),(854,138547123134561),(855,109957673000977),(857,77380661308244735383117984),(858,1148544911525953705),(860,2596462900193605457090606491222064),(863,119860593524848),(864,633901773306308479369782558880),(877,812122821762973238486863740936),(888,3969686470582679748221268326546125840978395172),(889,77380587534779787907588261),(900,871548476862227118710610714641),(901,9445872512250003554485),(902,9445872506202622533789),(903,229254080528404),(904,9445863504498644082848),(905,77380587561800835915980974),(906,1720445434923434075),(907,9445881522749001416894),(908,9445872513899338367149),(909,77380587534779238151790760),(910,12148088965),(911,1053948428160475281),(913,14093889002891899527230),(915,631424986976139899960111726680),(916,106390194929471083827011616),(917,17046732926),(962,1540287703919870025),(963,99517749108884),(964,846776247090651269),(965,123314603042287727034376258),(966,262470492037476332793191841836),(967,3383639),(968,2810185),(969,1071984270166614182),(970,9150454357554480742416),(973,1117018059497611305),(974,3383679),(975,8707854093673433071668),(976,1157564209166024768),(977,141303955062848),(978,1121523865060376640),(979,106115690905630),(980,13208364209916567396422),(981,119305065463880),(982,1148557007965921468),(983,1153058408301666473),(984,38689205319407381657157652),(985,2810197),(986,9445854491803374813310),(987,141304358969408),(988,141303955308608),(989,106113677393950),(990,1153061709319733436),(991,1148557007965921461),(995,125906229543045),(996,9408979012007419617453),(997,141295700869184),(998,12544812889798481444884),(999,2941271),(1000,3416405),(1001,2892117),(1002,103668968123693699798007840),(1003,316943783476004166323491381280),(1004,21269615559049534883946869228933873696),(1005,119303454654494),(1006,1153061709319864508),(1008,1148557008301686972),(1009,106113676853276),(1010,38690312137560400263880724),(1011,977380083239551028),(1012,8560158544446727987336),(1013,16712007896),(1014,136903694819497),(1015,1153060608666992819),(1016,124524082223690521447628832),(1018,17181909208),(1019,136905708085417),(1020,846776247359185044),(1021,9445872513898734166197),(1022,633891796974716202705442209820),(1024,1121527164602982497),(1025,981897982156210240),(1026,16644079736),(1027,2793781),(1028,2924885),(1029,31435797993684394429415444),(1030,103065648925529754084966432),(1031,139100368904340),(1032,140203437580460),(1034,810736450055700532),(1035,88521222914112),(1036,88521222914078),(1037,140754200355045),(1038,576527279736979476),(1039,3383655),(1040,135252682432678),(1041,633901773896604307323358773420),(1042,1116963634611683393),(1043,1144050653451976769),(1044,33249297426094277889032262),(1045,27716730968),(1046,23690199128),(1047,4722803383716452892704),(1048,1081374),(1049,22884892760),(1050,1153060605781213341),(1052,1148557009912316094),(1053,972870438983278725),(1055,210562785673286),(1056,21269757543346214365297005674463756296),(1057,9445881522749001547998),(1059,1144034165945630846),(1060,1139539361538744494),(1061,1139539361270243502),(1062,1139539360733315220),(1063,9335097462319832539309),(1064,9408979023552426025150),(1065,12148048020),(1066,1540300898059354182),(1067,2793801),(1068,9335097462319832735908),(1069,1139539361270186141),(1072,140204444549345),(1074,1531277205525930013),(1075,140754200363239),(1077,1026930679088717888),(1079,38690312137562603112677408),(1080,140204578291884),(1081,1531279404817907785),(1083,1026930678283411508),(1085,12617949348),(1086,8634116660276118233255),(1087,812122821504678280811744927752),(1088,125351372595241),(1089,9445602262734102446240),(1090,3023201),(1091,21269940112270350741253668589885849632),(1092,99136086627472196929921094),(1093,1157562008733728868),(1094,141304358969456),(1095,141303955308656),(1097,103366241173637),(1098,140754200363233),(1099,3481929),(1100,180875568906260),(1101,7379346209959079190600),(1102,66497856775238581375606917),(1103,9335097462319832473764),(1104,14093889002891697963059),(1106,1148557009039663292),(1107,9445881522749001547966),(1109,38689205319405182097342496),(1111,1144052852408131688),(1112,1121506819476553876),(1114,139101174407316),(1115,139101174407332),(1116,136905708339425),(1117,13134550210374026240036),(1118,14093889002893577035807),(1119,13825794191),(1120,1026918033095172228),(1121,7748766872050519959116362566647870),(1122,7748766872050630639580804823957566),(1123,1720445434923409502),(1124,633901773896626827518304231602),(1125,3800484191129942917140),(1126,141295700803648),(1129,12617949317),(1131,1613989),(1133,127008962322503),(1134,1603340298196131908),(1135,1121523316177813670),(1136,12617949332),(1137,77380070868302693309612176),(1139,1531279404549349396),(1140,631420150497895528918162866324),(1141,51683221241876),(1142,106115557138606),(1143,1616862643091210328),(1144,1062975421308764229),(1145,102767107283366575902031892),(1146,188023401283657),(1149,103669226351078687398985736),(1152,124524082295756912652320816),(1154,56631023443988),(1156,17181909224),(1157,9445786914166779674781),(1158,77380587521266241387438240),(1159,32644834507279763644121108),(1160,7221171720671603667255883295662148),(1161,972888031169323141),(1163,1878059875465732164),(1164,28253601880),(1165,25703465048),(1166,136904701681880),(1167,103366241058973),(1168,125352446599209),(1169,138001327235220),(1170,102768140539723291105624132),(1172,1031423832416747653),(1173,70376865202270),(1174,1148557009912430780),(1175,140200686010534),(1176,16912916629),(1177,2064516),(1178,124807187701924),(1179,138553834512549),(1180,812122821762932697843544236040),(1181,124806717800596),(1182,9445809432165856174240),(1183,9445881505702812721327),(1184,7084121747984577445952),(1185,16980582625),(1186,31435318265738591692029960),(1187,314470925933212749247080038431),(1188,77078356174458872298643624),(1189,125731864331660682236395552),(1190,138551351058529),(1191,77380661420850670529659086),(1194,1107989973884592297),(1195,14966915271),(1196,8633945526240131063985),(1198,16980025501),(1199,77379554490087314904653984),(1200,1139547611433017560),(1201,633901772789619492524257509520),(1204,1585336894332870685),(1206,4722803383716721393696),(1208,972888032578633861),(1211,4722803382616940863517),(1212,1026913082138239016),(1213,1148557008905445536),(1214,9408979023553499766974),(1216,115457138711699237825658942),(1217,436900846807261204),(1218,1044962118485704840),(1220,1139547611432943809),(1224,4138096883630202113681146359382149),(1228,106391412554193186776121432),(1229,9335065933273747882177),(1230,1044962122512498852),(1233,1121531562649387177),(1234,9335097462319832506541),(1235,911162558709727164256689332265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127e22e845b0c35 0x1bdc2b2c8b50e95 0x118403a804d03d2 0x138c11c4567837e) (w 0x5860b082068473 0x159c02681e70dbd 0xf8e1f186d6840f 0x7b627181ed0a19)) (q (w 0x19a22b3c46b040d 0x3ac408456981d6 0x1cb41c4866c8aef 0x164634086f68af3) (w 0x1bdc2cbc5650dbd 0x1d40f381e9009a 0x1b7c3df874a8b4f 0x1efc20445cd8e9a))) (q (q (w 0x17ce45a86e88bcf 0x22d437746038ef6 0x1d6449b88528c1b 0x1c042f9861b8dda) (w 0x6e405988928be7 0x1b5c38387050b56 0x180e466860301d6 0x159c301852d1255)) (q (w 0x79c2308075040e 0xe2433a420783d2 0xa3413b44618e86 0xb64255427784e6) (w 0xa0416d83c285b3 0xaf2162c2c506da 0x214216cc78b05b2 0x1be416dc4cb0486)))) (q (q (q (w 0x1dc4073897a86db 0x3ac3a187750dfa 0x159e2a2874c8787 0x1c143a5821b0cf9) (w 0x1bda10dc0eb0f06 0x1c1a301c5390a6e 0x21422b3c6030ace 0x18ee34387a70996)) (q (w 0x18f626582430a2d 0xc15e82f10691 0x22dc36f42f1800a 0x1bba321c74b0dee) (w 0x1a741f185e70c76 0xe441ce839b06fa 0xddc0f481e7040e 0x4342bf84648bcf))) (q (q (w 0x147c39f86df0c86 0x179c2d8446581d6 0x11943e3881d009a 0x81c1c8873f0dbe) (w 0x11960f4804d03ce 0x1b7a31dc28d0691 0x79c02684650372 0x864045825a88cb)) (q (w 0x1c042f987a70dd2 0x179c40e851f0a5a 0xe741cd869d03d2 0x11960f3820708ca) (w 0x1bbc36b84e70c79 0x169e2d384648bcf 0x179a2f9c8b50d0d 0x179e37786d70a72))))) (q (q (q (q (w 0xe6c34e81e90be6 0x119403a85a7073a 0x11960f382070722 0x9de00982770821) (w 0x3ac07388e904b5 0x44623981108823 0x55a11fc0eb047d 0x3ac1a2415781d6)) (q (w 0x169e075885a868b 0x82a107c0eb041d 0x3ac127420b81d6 0x17ce075884c849f) (w 0xb72334c0eb1215 0x3ac42442dd81d6 0x1a06075884a8cef 0x32059c0eb0165))) (q (q (w 0x3ac360400d81d6 0x6d607581b48d17 0x1c7a34bc0eb0e25 0x3ac47446b181d6) (w 0x1b0607589488d6f 0x15fa366c0eb12f5 0x3ac4ac457f81d6 0x7be07581ee8dcf)) (q (w 0x124a131c0eb04c5 0x3ac179449381d6 0x3ae075887c85e7 0x752232c12b08c9) (w 0x61c47646ff91da 0x14fc073841104ba 0x1447a80548823 0x39c33740138026)))) (q (q (q (w 0x1044156405581ba 0x67425542ad8d6e 0x1ade03482f28823 0x86438587170d55) (w 0x1a742f386870f4e 0x1c4e1c8839d0736 0x183238fc3a90e99 0x207434380750a72)) (q (w 0xe6c389869d0a3e 0x4ac10381e7073a 0x1eea306c46507ba 0x147c44188a50e3e) (w 0x45440e814d02e2 0x86401080750d4e 0x1d2c32186df0b2e 0x81c026860d0dee))) (q (q (w 0x11941ee812b03ce 0x1a7422f85e6822b 0xe441ce839b06fa 0x173437b445f86ee) (w 0x179e2f386ec8b9b 0x117c1bb84bd0b99 0x79c23283dd022a 0x23022e6c12b040e)) (q (w 0xbdc32182fd0042 0x1a143dd869d116a 0xbdc25e86f685ef 0x79c22f85cd0752) (w 0x11941ee812b040e 0x1a0208ac11506ee 0x1e1c0e782f300d2 0x81e0dc84cb09ce)))))) (q (q (q (q (q (w 0x15dc28b42f78e9a 0x1f2422fc4cb05fb 0x452232c53709ce 0x1bfa08ac12b03d2) (w 0x85443d45cd820a 0x18360dc857f01fe 0x18a321c1150da5 0x39c1564713822a)) (q (w 0xab603a874b0a7e 0x97412f8215047d 0x1c7e11f825a842b 0x8540d181a911da) (w 0x147c3a580e7042b 0xab638982ad103a 0x8ba39ac7b311e9 0x96c276c4ed0352))) (q (q (w 0x90c31e80ad04ba 0x1d2c29f80e70436 0xe741c882ad0c86 0xd22156c7830d3a) (w 0xab43824643850e 0x97c0d4823e855b 0x1f402a474584b6 0xe7434e4753902a)) (q (w 0xab41c882da8ebf 0x1dbe296877c8ed7 0x73c1a281bb04c5 0x9721a2c21903aa) (w 0x874106823f04c6 0x4da3b9c5390e8a 0x3fc3f4834b080a 0x11dc289814d0352)))) (q (q (q (w 0x25c1c782c90e16 0x20c3a282e301ce 0x8643df8345114a 0x1dca04bc53909ce) (w 0x39c3b9414d902a 0x98c11f8258880b 0x86404b820901da 0x13ac41140978a72)) (q (w 0x141c13186970412 0xe0610c83810346 0x97c12d823d04c5 0x19dc131866a8eef) (w 0x1e5e3bb866b841a 0x159c3a6879981ce 0x1dac36a87c18d56 0x4ea3b5c2ad022a))) (q (q (w 0xe7434347c38212 0x23823e4c76b0f8b 0x1fce03a87df8166 0x16443de822708bd) (w 0x1fcc36b807d0cce 0x1f7a22fc4e70722 0x1c1c3e485670d46 0x4da3ffc2ad0ed6)) (q (w 0x62c37a81190096 0x1be424686fb02ba 0x11cc0b8816b1006 0x7bc3ee8383070e) (w 0x139c08a86bd06a6 0x4da0c8c19108f6 0x1bd4025881183b6 0x173c40f81909027))))) (q (q (q (q (w 0x145c2bb86f70cc2 0xcf41c884e70996 0x1bea0c8c35308be 0xe1c401848d120a) (w 0x1af440984fb0706 0x19842738517022a 0x5d40b686f70996 0x145c2bb819102ce)) (q (w 0x117c3ff86d70996 0x159c38384e70722 0x5b63b587c9055a 0x24ca0c8c4431339) (w 0x236c37142ad801a 0x1b841a980130692 0x24cc10787888027 0x4941a5445f8242))) (q (q (w 0x16c0f08069057e 0x7540b9857705e6 0x8b44998105004e 0x132c17280e501be) (w 0x20720b9c04b0372 0x5cc2b3c0750196 0x1b4c12582710652 0x32c2684173822a)) (q (w 0x5cc19c87d10c46 0x5b41c8835307ba 0x32e3af874b0f06 0x32c3ac85670011) (w 0x17fc08a86d302da 0x132c35b40cb82da 0x1a04355856789ce 0x207403a81cf0f0e)))) (q (q (q (w 0x17fe0dc83910a62 0xbde17b85370fbd 0xe0c198826f0d51 0x2074297874708ca) (w 0x1c740dc82f700ea 0x1c4c38e872b0e26 0x32c0b683910bfe 0x17fe40c865e85ef)) (q (w 0x1a1235bc1e50dd1 0x1a923b5c39d03ca 0xbdc35b47c98ba2 0x6dc19946b782da) (w 0xffc1ef81ff0c1e 0x12a4252824d05a6 0x19943258079033e 0x1406480df01ca))) (q (q (w 0x18b40cd8621103a 0x1f4419c86290442 0x1adc29784d10c46 0x1a141d183a706a6) (w 0x564118866108f6 0x1b7c29b87170aee 0x32c265816d0ed6 0x4a03cc2f70722)) (q (w 0x21dc36e83dd04e6 0xe9c1d1807905ca 0x45435d86df0d0a 0x207403a82f70ed6) (w 0x1f4419c86210f1e 0x1adc29784d10c46 0x5b40f2835302da 0x1e60f286ee8027))))))) (q (q (q (q (q (q (w 0x4e0b682f70026 0x1a72065c5670d01 0xe741be865f12ba 0x41c0c8416d8026) (w 0x7fe29f8214836f 0x32a169c1050b61 0xb4c3a5887b0446 0x5b41c881150d8a)) (q (w 0x83c3fc40cb8372 0x7520b6c2490aee 0x15dc07f80e981d2 0x132c0dc81e10122) (w 0x3fc01f80e88447 0x45423286d281d3 0x147c477818a85ef 0x76c393851708f6))) (q (q (w 0x4943b281190996 0x8b41a982230317 0x22c30d80e701be 0xddc065846505ee) (w 0x782111c3910026 0x6e4041816d08be 0x3a449943338996 0x132c0dc81e10aee)) (q (w 0xd4c30d822d0316 0x88c0ff89310666 0xe4406582f708ca 0x1a12065c01306ee) (w 0x62e06580e9873a 0x145c0ffc24903dd 0x14dc17bc4e70447 0x1bb21efc4cb0667)))) (q (q (q (w 0x132c0c586df0666 0x4c1bb83910196 0x62e3f186868197 0x62c34e86cd0d0d) (w 0xe74009837d03ca 0x205c366418b8196 0x79437b445f8dee 0x1d2c065839105b6)) (q (w 0x37c333418b8316 0x13b412e44a581ce 0x14fc12187770c7a 0xe441ef821a89db) (w 0x62c1d9801306ee 0x1c122b3c0cb03ca 0x4c1bb839107be 0x32c0f2818b01ce))) (q (q (w 0x1b4c16d86bc8c1f 0x13b627687048c37 0x45430d84cb0666 0x62c0df83770722) (w 0x4c2b380cb015a 0x4e06581e50c1e 0x1d9a065c10710f5 0x1f04383418b88fe)) (q (w 0x1b5438e872a8667 0x1e40098567822a 0x1e0c08a86d50666 0xbac47040138026) (w 0x1bb2199c6e90d5a 0x14c4495460f8ee6 0x186e35a834a8a63 0x1ba2199c52d0665))))) (q (q (q (q (w 0x18b629686ad068a 0x1ad638287df0dad 0x1ad2307c2150c1d 0x167428f80750c5a) (w 0x183a316c7131256 0xf8c28f83330ffa 0x18b41bb837d1256 0x1dcc35643338e26)) (q (w 0x183e296867901ba 0xa6418183050a25 0x1f430787008607 0x24ac2ce80630a5a) (w 0xc241d74513822a 0x200a316c717114e 0x127433146ad870a 0x24aa24ec6bd0da6))) (q (q (w 0x127608a849d0c1e 0x36c1df83210c99 0x14b4380460f8192 0x144c1be849d1256) (w 0x21ea199c0130666 0x14c4199449d81fe 0xb4c37f43338026 0x24bc10a812101ce)) (q (w 0x53437642d38372 0x8520a6c7130dae 0x1ad210ac2d30116 0x24aa10ac2150d46) (w 0x1c4c0a682150a3e 0xae42248298829b 0x8561d683c70562 0xeb4169c3ab1005)))) (q (q (q (w 0xccc0a6451388e2 0x147c3f9414d8026 0x14c63a5892b0b3a 0x9c4194821502e5) (w 0x243ef80910126 0x243ef832882e7 0x1ad40b982e48d6b 0x177403a87d10672)) (q (w 0xd1c2ce81e90a3e 0x1a420b9c3531256 0x14c235ac68d10e6 0x4c199814d02e6) (w 0x24ac29786e882e7 0x4c0a681730a63 0x1ade38e85b082e7 0x24ca37fc1150d8a))) (q (q (w 0x1f7c393c1b90c3a 0x1dae495851f0e26 0x139c27d82df0d7d 0xf341e983ab1266) (w 0x22c042808f00be 0x14bc495851f0ed6 0x5cc37f83771256 0x14c40098333029a)) (q (w 0xac20a6c013029a 0xcbc15c4173865e 0x5ce0b982990892 0x1cfc07681091321) (w 0x9c40b9872d04ea 0x22c16482c3067e 0x18b43a980e30126 0xfc3a586cd08be)))))) (q (q (q (q (q (w 0x1f4426582430b62 0x24ac1a3851f0bba 0x1b1437b81bf06a6 0xccc00981e5022a) (w 0x1642d54173829a 0xf7c1d683ab1006 0x86c36685910cce 0x1d403e832f894a)) (q (w 0xf4e0b9814d0666 0x14fc12181a904b9 0x199c04085aa8353 0x1294197821b0d9a) (w 0x1b4c07386cc8437 0x854111432f8d7a 0x139c26580e70dea 0x16a111c0910126))) (q (q (w 0x16e013847108e6 0xa6c479810909f6 0x1f4419f82710446 0xd1c2ce85dd06ee) (w 0xd4c04885ab0116 0x24627380e501ce 0xc941e3834b1085 0x88e15a82b10892)) (q (w 0xcf447983770e31 0x1c143018090864b 0x24608a832f01ce 0xeb40de861b0a29) (w 0x13b414a822f10e2 0x1b343a282430352 0xb4c1e641a98996 0x8be1b186b3121a)))) (q (q (q (w 0x15dc38b851309f5 0x139c117832511e6 0xddc3e881a90e0a 0xd1c2ce851f0bba) (w 0xcbc26583531256 0x86c0568091022a 0x6fc199801307a6 0x5340f28173029a)) (q (w 0x53611e81568123 0x4c3a6876f1255 0x19ac3c141738122 0x1b54495851f0eee) (w 0x5cc0738707022a 0x4e04880130e0e 0xa6c145818b0c2d 0x2442b34173850e))) (q (q (w 0x4e048801300f2 0x1e62d784490b95 0xe02048c12504c9 0x464173418b8a8a) (w 0x62c154892a8353 0x86449187fa8437 0xa560fc8156845f 0x1eec347818b0d39)) (q (w 0x4c1d4839b0e26 0xc9623383e685a7 0xb4c00983a90d0d 0xb4e00983a90d0a) (w 0xcbe073846b0ac9 0x16c20a6c2410299 0x39c197808508d6 0x4a120c2d30026))))) (q (q (q (q (w 0x22d4499432f88d6 0xe060ea81050667 0xe0410c82a9115d 0xe0638980130a0a) (w 0x141410d832f0b61 0x9041c080850026 0x4a10dc2d30e26 0x86e10d82d31282)) (q (w 0x1ba2120c2d31255 0x4c10d82410a42 0x9bc03c85a08437 0x18843c7863a80f3) (w 0xea430f88308483 0x20c2169c7130026 0x4c1d482d3010a 0x4c10d85251256))) (q (q (w 0x1f441eb82ca85a7 0x1494495432f8bf6 0x11fc24a80a68703 0xea434240a7899a) (w 0xb4e1698013078f 0x86c16983810025 0x64c16286988437 0x1a4445d80f3026e)) (q (w 0xb4349812508fe 0xd2447a82ab050e 0xcfc03e82f105aa 0x17ec3c785bf0442) (w 0x18ac31482410fa2 0xd4c26886230c42 0xe841d4839b0436 0x1a62016c0050026)))) (q (q (q (w 0xea401682418a42 0xea434c402d8026 0x1f4431184d10a42 0x4c1a9802d0672) (w 0x17fc172868c805b 0x1342162c07500fa 0xcfc3e886230482 0xe6c10d8353058a)) (q (w 0x1a3c009802d0752 0x18c00983a90736 0x11fc349402d822a 0x1e3c1a488f5050e) (w 0x1a6429084d10c42 0xd4c13a8691058b 0x1a1a169c0130752 0xb4c3ed899b03ca))) (q (q (w 0xe4410d83770d3a 0xb400983a90736 0x1ad4162868c805b 0x1f42ff87d105ca) (w 0x134440e862300ea 0x86c1a9802d0482 0x1a3c00983a90736 0xb600983a90736)) (q (w 0x18a10dc5a7017d 0xb64958115005a 0x1c02120c8fb0685 0x902162c5210a4a) (w 0x148c3a342418516 0xaa2169c02d0a42 0xb1407387770cd6 0x4c282802d0a3e)))))))) (q (q (q (q (q (q (q (w 0xaa60b88156805b 0x4e01682d30025 0xb608f85730b89 0x4e08a801300c5) (w 0x142c3ae82310121 0x188440f879d07f6 0x116c22c845d09a2 0xb4e2908768858b)) (q (w 0xa443a8847f0eb9 0xbc61a48609050e 0x1e7428483a90d29 0x11741a984d10c42) (w 0x4c169801308b2 0x4941fe875c8703 0xe8622d84590232 0x11fc3a8827507c1))) (q (q (w 0x116422b83fb0eba 0x45400986cb08b6 0x47c1fe829287a7 0x1dc208fc57b0b06) (w 0x1c440e837708ca 0x1d0c1e9811f0292 0x1a541a4839d050e 0x17ec259878f103e)) (q (w 0xd4c26886230c42 0x11640a282bb08ba 0xe043ba811508b6 0x1c61c880130dca) (w 0x47e37e852f0ed1 0x5163ba851f0c1a 0x5242ba80fd05e1 0x1c00085fb0f1e)))) (q (q (q (w 0x134403886230c42 0x50c1a98391028a 0x1b941c081150d96 0x24bc08f40018026) (w 0x178c31940078372 0x24ac00383a10c0e 0x1b9408a86cb0002 0x600983810eea)) (q (w 0xb943ba82c50e65 0x1d0c23080df07be 0xe7434a40078cea 0x1d403e800700e3) (w 0x6c408a86cb0ee2 0x188c22d845d0966 0x4c1a9800109a2 0x190c1e940078722))) (q (q (w 0x207c311878f0bf6 0x3f61a984d10c42 0xc343ba85370795 0x1da434a84a30752) (w 0xe4422c845706c6 0x20741bb80710e86 0x18a41108771000e 0x3f4399835309a2)) (q (w 0xf7a003c92b0026 0x68c10540718712 0x3f606e87770cd2 0xf0a000c1e50001) (w 0x4c003800105a6 0x429687688003 0x176a000c013000e 0x1f3c21940078372))))) (q (q (q (q (w 0x182a009c6dd11ea 0xd8426d4115888e 0x250c376411f88a2 0x250c34e41438dd6) (w 0xe6c1d4868f0d36 0x83c47041458002 0x132c0b681e10242 0x16ca0a4c1b90f02)) (q (w 0x5b606f83651076 0x17a43d487cf11e9 0x1eba149c29b0dc6 0x113443042bb86c2) (w 0x1e0c29d857e858b 0x6e440781490f0e 0x139c1c481fe85a7 0x1bbc37688390a6e))) (q (q (w 0x7fe00082d30dd6 0x78412486ab0e99 0x131c0e7820f0242 0xd2a169c1b90292) (w 0x130428e83310592 0xe0644284a885e3 0xb4c1d0c0e90dbd 0x7fe1c8800103fe)) (q (w 0x78409b81670aed 0x187440242d38996 0x81c3bf43c38372 0xf4e03a80010f02) (w 0x1c09a88610e55 0x250c4298105098e 0xf4e125807507a6 0x1d241fec39d0d35)))) (q (q (q (w 0x4941ed82f08867 0x15dc179800700d2 0x414395822d040e 0x10cc26388530f0e) (w 0x40dc800907a6 0x81e1c8824b00ea 0x81c1d080010285 0x50e03a814503fe)) (q (w 0x40a2c71d1009 0xf943fb8328840f 0x8c42868759095a 0x203c107812103c2) (w 0x6e40e784c70012 0xbc603a885301e6 0x214c08289431265 0x25a434743a180ea))) (q (q (w 0x25a400743d38cbe 0x190417883a10b62 0x1e3c2f185fb0bd6 0x214c08283470bba) (w 0xbc60a18075040e 0x1b841a187cf00ed 0x111c22686e30bd2 0x47c2a086e91212)) (q (w 0x1bac26381430dda 0x1a0a1d0c00105e2 0x1fdc36e86850636 0xd1c3c785eb098e) (w 0x50c1d086df0dd2 0xbc600082f10dd6 0x4840f082490f05 0x52426381cf041e)))))) (q (q (q (q (q (w 0x5260dc8001101e 0xf6c107c26d0981 0x8b42bb81e1024a 0x214c3c381050e56) (w 0x240a48145098e 0x92c03a80010372 0x40c786ea8293 0x17a445543a18dde)) (q (w 0x1ba4484831b088e 0x1a1406a86ed0a6a 0x1bbc26387f70dba 0xe8436f80010dd6) (w 0x242429a86ec8743 0xe8222ec4510867 0x50e0a182f10292 0xd9409a81df000d))) (q (q (w 0x214c26389431172 0x4d645a877e800f 0x214c08283330b55 0x6a0efc0750293) (w 0x1b418084d3117e 0x6b402980670cd2 0x1e3c2f587090c96 0xd1c01f883b0d0a)) (q (w 0x5b436f80dd0b66 0xf1c06e88b10dba 0x16ca033c6d700ea 0x1b61b280e701c2) (w 0xbc64b680cf0d09 0xf1c03686df06fa 0x1bac36b80670cca 0x1732033c07503be)))) (q (q (q (w 0x1c0c49788050242 0x77e0dc80750f02 0x16ac180c18911d9 0x131c42981cf020a) (w 0x77e03a81b903be 0x1b5c377853d01f9 0xdf407482f08667 0xccc332806d0dbe)) (q (w 0x19c0ef86eb0dae 0x19e00080750286 0x1b64b4837d0a9d 0xdfc13c8051016d) (w 0x2de042880480a3 0x50e041895d0e4d 0x16c20efc5491211 0x1c418800f0fca))) (q (q (w 0x81c0a18853020a 0x1504156400780ce 0xb1c26c806d050a 0x23c00782cd0582) (w 0x19c00384c7010a 0x83a003c143040e 0x6e4395822d04de 0x3e2638853020a)) (q (w 0x21404682d30e55 0x15da042c1cb0372 0x234c43d872b01fe 0x131c0dc81e1010a) (w 0x4843408930810b 0x1c125800f010a 0x24ca007c2070286 0x1cac137826d0d52))))) (q (q (q (q (w 0x1c0dc800f11a6 0x3e3c48804800f 0x438180b70269 0x2363518148810b) (w 0x1e1c476814d12a9 0x3fe26381b9039e 0x24ca09ac1b90601 0x4d4469808f1312)) (q (w 0x214263808d01fe 0x89c3764007800e 0x35418d858e810b 0x1fdc0b686dd0dbe) (w 0x50e26386850dd2 0x50c37780850aed 0x50e00380010dd6 0x1b7c371823708dd))) (q (q (w 0x5b436e81150d0a 0x52637484c70fee 0x12fc00080070dd6 0x72e14986dc82db) (w 0x1bac263816d03c1 0x5b60a180070002 0x83e09085a70dd9 0x1b820b6c00702da)) (q (w 0x1134228847b0396 0x14d44848569088e 0x7840de80850456 0x21600086eb098e) (w 0xcfc162811f10ed 0x2120e5c7d10dbe 0x50c0b686ef041e 0x1b82042c24b000e)))) (q (q (q (w 0x4e22684510026 0x3540af81990499 0xc8c140878d0dc2 0x120424184ad06de) (w 0x8e416b847b0c2a 0x190419f850f0a1a 0x178c0cd87d10bf6 0x23ac1a385e50bba)) (q (w 0x1a1437486d90752 0x2b400380670462 0x78425f81488287 0x1c37584c70286) (w 0x14d43de41438002 0x52647583770dda 0x1bba0afc4470865 0x50c0a4c1ff0292))) (q (q (w 0x400386eb00ce 0x19041734143810a 0xd1c2f085e30c0a 0x150437486df0736) (w 0x1bac00986ed1212 0x49437181490002 0x1bac03381430232 0x4e0428001000e)) (q (w 0x16ca042c08f09b5 0x4e00380130102 0x1da077c54101dd 0x17a437087cd0ba2) (w 0x1b74223844d0dc6 0x150408f89090dd2 0x131c03686df0dda 0xdf40e585dc8287))))))) (q (q (q (q (q (q (w 0x52636e890511ea 0x1bac0a186ef098e 0x1bbc22e86e30002 0x437586650286) (w 0x57c03380070026 0x4c33281430dde 0x400386eb00ce 0x1bb42a180fc8027)) (q (w 0x1f2419f41438dae 0x114437088770dba 0x150c4848615089a 0x437586e30dda) (w 0x1b7c1cd898282bf 0x57c22389090a8e 0x57e36b80010dd6 0x111c22881490dc5))) (q (q (w 0x57c377853d1212 0x4c36b81430cca 0x19c00386eb098e 0x250c00b40078002) (w 0x131c26d84510e5a 0xd441a7834d040e 0x1c1a783510a22 0x2012003c12b0002)) (q (w 0x484004844f0032 0x6622388668027 0x1d6c26c808f0fbd 0x19e26387591116) (w 0x19c22680850011 0x4c3404009898e 0x1dfc3ab87390196 0x19e081889e8027)))) (q (q (q (w 0x73c07980751015 0x12409e4085839a 0x1260958193033e 0x40e1ce80d512d9) (w 0x50e439831b1019 0x247a0a4c73510e5 0x227c0ab415f844a 0x62e073818a82db)) (q (w 0x5b20ccc4490ec5 0x60c3408247126a 0x113c0b6c13b027e 0x25820c1c1070096) (w 0x35c0a141cb86ca 0x19cc37d81ff86fa 0x15742fc420f8ec2 0x119c4a783e10722))) (q (q (w 0x14d42ef84fb057e 0xb7c1d883ca8457 0x177c27d82bf0586 0x83e1078740845b) (w 0x91e48888091249 0x9b618384771259 0x25a4142c7d310e5 0xab633c870106fa)) (q (w 0x21cc160c7d30629 0xb362b68314858b 0x75449d84f707e1 0x5b6083816c85af) (w 0x181433c80770ce5 0x215443785e106fa 0xbc6112824685bf 0xb82180c4c51345))))) (q (q (q (q (w 0x8e1f983f10046 0x74625b84b903a2 0xce2170c5410575 0x21dc03b83770ba2) (w 0x1134374822d0dc2 0x63c26e84b50dde 0x17a437183650396 0xcce17085410032)) (q (w 0xaca1b7c4ad0de1 0xce21bfc2f50b6e 0x2dc3ef43a18b32 0x62c38188270763) (w 0x147c00087490efe 0x1d1c1b284d8878f 0x250c3c143cb898e 0x1ada1f0c52904f6))) (q (q (w 0x2643bb4433831e 0x1d2c2cb821908bb 0x131c26c83650dee 0x147c1e5843307c2) (w 0x2121e3c007078e 0x1cdc05983d704ea 0x6e43be877b0ec2 0x41c0e884d6810b)) (q (w 0x14cc3bc43e1889a 0x117e29387788867 0x14cc29580850011 0x147c00c890908a2) (w 0x4d422e4009869e 0x1364004808d01fe 0xf1c28f8207098e 0xeb42e44009800e)))) (q (q (q (w 0x20c17840858756 0xb8c1b9838e811b 0x4d61b387ae81ff 0x8641a280990e89) (w 0xbc604f80c4840f 0x5221a2c0090dd9 0x17a41eb822b06ee 0x437580190dc6)) (q (w 0x21dc37784e70dc2 0xa4a0a4c6dd06a2 0x1b740a483510c2a 0x1bac00c86e105c2) (w 0x16a43c241498002 0x114436e85e90636 0x149c377858b01d2 0x1b8c0a486df069e))) (q (q (w 0x1bac28f86e10032 0x24220a4c6e90002 0xd140a4822b889a 0x1c28f80090dd6) (w 0x1f442eb40078002 0xd4447a83c90bba 0xf920a4c3d704ea 0x17ec259833f0386)) (q (w 0x43bf41c38fa2 0xd1603a890e8527 0x11f40ae811f0e75 0x1e0c26383010eca) (w 0xa6208fc00706ca 0xad615a82b905f6 0xbee1d2828f1051 0xa4c29d811f0ef5)))))) (q (q (q (q (q (w 0x37c41d859e823f 0xe9603e867106ca 0x5a08fc11f0eb1 0xa4c08f834d0fda) (w 0xf1e2468296823f 0x113c084827d07ed 0x45609281148793 0x1faa1fbc4c707b2)) (q (w 0x47c149844d06ca 0x9f44c282b4823f 0x12c22788050212 0x111c2288730856b) (w 0x119606d88b088bb 0x1e12235c17f0f19 0x92c2a444958f66 0x119432d44a3823e))) (q (q (w 0xefc18d83210e76 0x19f43c780810bd6 0xe7406a8283068e 0x2222232c69d1266) (w 0x129618d828b0b7a 0x1c25184651119 0xa4c08f874b0a3e 0xacc3c8834688cb)) (q (w 0xc2a883170452 0x128e1bd807b00fe 0x131c3fb83f70d25 0x1ca410084868967) (w 0x143c06a80150472 0x56c34144b78e46 0xd3c3a5415b873a 0x4da08fc11f08ca)))) (q (q (q (w 0x110c4c241378212 0x82c090801a8887 0x1e8c3bf446584aa 0x134608f84b98002) (w 0xda4276c0dd032d 0xe7414184490cf6 0xecc402869b0036 0x13c43c244f7824a)) (q (w 0x47c38244f18636 0xddc44e865a8a17 0x119439d83150e12 0x20ec04084d306ce) (w 0x1dec28f89330d3a 0x219433e80dd0736 0x17743c787d10bd6 0xa4c2858007068e))) (q (q (w 0x408f87cb0736 0x12b417c446589a2 0x7dc145878505f3 0x20820fbc47d0736) (w 0x12e2129c26304a6 0x47e08f8465069e 0x1964432831d0ad5 0x32406e80e30cf6)) (q (w 0x12e61d585c888cb 0x452268c0f31309 0x47c0514115898e 0x113426b40a38526) (w 0x1d94252877a89a7 0x1d2c11580190eb2 0xa4c09a873b0146 0x82c3a240a3823e))))) (q (q (q (q (w 0x142e2238760894b 0x972252c0dd0949 0x91625282450346 0x4942e582af0279) (w 0x129607981c8855f 0x1cba289c0fd0ce1 0x113426e451d826a 0x912290c7ab0a3a)) (q (w 0xa3c14e424581ba 0x4d400b428f8522 0x28e08f82930146 0x138424082cb0501) (w 0x21cc45e850f095a 0x178c3e885fb0c82 0xea411b83470bba 0x1c84003807d0d36))) (q (q (w 0xea41a3411f8002 0xcfc2e7878f0d36 0x1ce413a851f023e 0x151438185370f02) (w 0x405187490ef2 0xf9425688bc823f 0x178c07985fb0c82 0x2542e989850bba)) (q (w 0x152a149c3a904ea 0xda414ec50509da 0xe74141867b0766 0x1c08f869b0a3e) (w 0xa3435042cb8002 0x1f442dd82b31112 0xc6c34185ed0bde 0x1a6c16587cb0ef2)))) (q (q (q (w 0x9d428f8721000e 0x47e08f80010e72 0x1d4159c8990db5 0x19044c087628597) (w 0xfc08485e30886 0xea411b88050ba6 0x1e0438187790d36 0x147c00085370a8a)) (q (w 0x1414125854a87cb 0xa0c14e867a89db 0x1d2428f839b0d36 0x439c83e506d2) (w 0xc8c1e3847e853b 0x1e3c3c28763078f 0x1a6c1ce86830bd6 0x1e043e587790636))) (q (q (w 0x147c1f28749053a 0x47c3ab80010e72 0x47e00080a3000e 0x120c22484d10de1) (w 0x1d8c25684e10902 0x260445e82390a1e 0x17742f185fb0c82 0xd1c11b83a90e42)) (q (w 0x1de4025869b0752 0x1514381829d8002 0xf9628f80a30002 0x143c177817f0465) (w 0x178c07a8641018e 0x40c1a382d50bca 0x3541ca839b0b1e 0xf94276417f846e))))))))) (q (q (q (q (q (q (q (q (w 0xa440be802c8467 0x260417382fb0e2a 0xf5c23e832f00ee 0x178430285dd0256) (w 0xb61a385e30c82 0x1334092825309ed 0x1c84003802d0ec6 0x43bc839b0a3e)) (q (w 0x8cc38183e50e92 0xc8425440778002 0x8ce1b182b482fb 0x110c09d81a90ec5) (w 0x19043bc88050212 0xd1c2f085e30c0a 0xe6c227804b0a3e 0x1d5c00082330e92))) (q (q (w 0x86a03bc00100ee 0x36c01e81a500a6 0x1a0c18683210cb2 0xd1c1bb878f0bd6) (w 0x19ec040839d0206 0x201434d839d0506 0x40518007007b 0x6a60008749034b)) (q (w 0x1de210dc4710b91 0x14dc3a4851f034a 0x28c03b87cb0f02 0x260203bc11f0002) (w 0x12aa08fc28b107e 0xe6c3a441a58442 0xa4638187cb0a8a 0x1a6a129c2530279)))) (q (q (q (w 0xbbe3c082d58752 0x19ec1c4839107be 0x1d24051800700fa 0x416a432f8002) (w 0x334038867a85ab 0x28c16a87810d36 0x7ba1efc3910002 0x924273833d06ee)) (q (w 0x7220f7c4cb0e2e 0x20121f2c80b0962 0x196402288110202 0x66c1268193033e) (w 0x19ec10181ef0bb2 0x1c5c118857700e2 0xf7c16a87810996 0x1dc05180070ef2))) (q (q (w 0xcbc00087490722 0x40626582f6808b 0xb561c183870b91 0x5743b1848d0202) (w 0x132c330847b0002 0xe0c17f85c88203 0x1eac48683cd07a2 0x1e020aec7490e72)) (q (w 0x57400085290202 0x14a43c084cb0cc2 0x2a080c0010e92 0x9d449c802f0066) (w 0x4740cc813a805f 0x30405281810232 0x3cc07d800b00ba 0xa1c11140338e42))))) (q (q (q (q (w 0xcc1f282710692 0xbc39c87ab0096 0x19640cf8051057a 0x225c0ac810101ca) (w 0x80c07a855b0f1e 0x11ec11882490aee 0x3341d183a700e6 0x19ec2ec85cf0baa)) (q (w 0x7bc34d86610e2e 0x14a43c084cb00e2 0x1c8405180070ef2 0x43a4839100ee) (w 0xbba017c32f008a 0xce38180e70ee6 0x11619f880707c9 0x28c3a4802f0065))) (q (q (w 0x41fe402f8002 0x71c45d402f805e 0x34406283710502 0x157c01c869b046e) (w 0xaac14682890a9a 0x17ec44b8873054a 0x17742f080f50fa2 0x4ac3c083470bca)) (q (w 0x1fc03d802f0e42 0x1eac13a83cf061a 0x37c0518389079a 0x1d24003807d0cf6) (w 0x28c038800100ee 0x1d24003807d0cf6 0x209428640338002 0x1774000859b095a)))) (q (q (q (w 0x9d41a385e30c82 0xb9439c869b046e 0x19ec06f80750f02 0x43a4800700fa) (w 0xe2402c88048073 0xeb41d585c901be 0x1f433d80330072 0xbc051800700ea)) (q (w 0xa72019c0010e92 0x9d439c87790a52 0xd1c2ee87d1067e 0x57201cc0010f02) (w 0x3341188661015e 0x1c5c34d80710cf6 0xe405180770996 0x401787490066))) (q (q (w 0x18448c856e80b3 0x164072865900a2 0x15dc10180cd02b2 0x1c438b867b0462) (w 0x132c03b8721000e 0xcc01c80a30d36 0x1460008749005e 0x1d2439c87ab1219)) (q (w 0x186419833e80b3 0x11244c2407384ea 0x1841388214814b 0x1ce43d580590096) (w 0xeb41d585c900e6 0xe403b80a300a2 0x401787490066 0xe2410f81768067)))))) (q (q (q (q (q (w 0x39c03a807d0cf6 0x1724274822c8073 0x9d43d5805900be 0xe4475833f06ee) (w 0x1dcc1a385dd0fa2 0x1c019870301ce 0xbc1ee80770146 0x5fa019c0010e92)) (q (w 0x1a6c01cc0150402 0x1e04295872100a3 0x306299803c80c3 0x65c1b480c58ef2) (w 0x1f433d80a30766 0xa9207dc001000e 0x128c014c2ab0052 0x9d4439831d0203))) (q (q (w 0x5760018316823b 0x1ce43bc85330351 0x17843e88897023a 0xecc39083470bba) (w 0x19ec07d80db0cb2 0x3ee000800700fa 0x403980c50e71 0x31607d80a3000e)) (q (w 0x1a6c07dc0d306bd 0x20d40d686590ef2 0x1f442f588650cf6 0x1e041a385dd0f1e) (w 0x5fe0b7867a823b 0x314381811d048a 0x403b80a3000e 0x52017c033005e)))) (q (q (q (w 0xc843bc4033838a 0x1f72062c5ed0772 0x75c0ed847305a6 0x1e0426587170aee) (w 0x1a6c01f81090752 0x1dc3ab8391100a 0x47600080a3005e 0x86a0c0c2371189)) (q (w 0x1c427d83ad0756 0x1de40c0878109ce 0x19ec3d583890516 0x1d2403a807d013a) (w 0x1c600084430ec6 0x60611b85291301 0x132c2bb80850e2d 0x11c423981810f02))) (q (q (w 0xddc13881dd0ef2 0x17743e888eb067e 0x2161a385e30c82 0x1f403880df0cf5) (w 0x178c3028641010a 0x110c3b183470bc2 0x201434d803f0212 0x1c08e80010e92)) (q (w 0x28c017875700ee 0x2d405840718002 0x1c43cc8702810b 0x403b80a30e92) (w 0x1e2c0bc858480e3 0x1de4239855302ae 0x13fc28184df09d6 0xddc4b640b18e42))))) (q (q (q (q (w 0x7ec10081fd0162 0x35400a8237072a 0x28c003852b0d36 0x1c4017875700ee) (w 0x4da058c001023a 0x4844028187007e 0x2d611385a70ad2 0xe1409bc5770c59)) (q (w 0x2d43ee84ff08e6 0xa0a05ac4cb09ce 0x1a6c05a867b0866 0x28c00380b10f02) (w 0x4017875700ee 0xbe08e80710766 0x19643e8839d0189 0x38c432837d0d36))) (q (q (w 0x3f43cb867b0192 0x1c401787030163 0x1dc00080a3000e 0xea416d8780805f) (w 0xea434740718722 0x150429a874d00ef 0x1cfa05ac02f0146 0x111c180829307ee)) (q (w 0x1cb411b811f0e82 0x1d3428f87f70d1e 0x14d43a387a3098e 0x2d401780a30a82) (w 0xbc29a86aa816b 0xd7a062c0b50146 0xf542cd40d981b2 0x12cc19b81150d22)))) (q (q (q (w 0x1a340fb83150d26 0x177428f84c70fee 0xd1c34c878f0bd6 0xbc05a8007018a) (w 0x1c05a81c5002a 0xc5419b8100822b 0x183c45886f50636 0x17ac08a87010cce)) (q (w 0xd1c2f0878f112e 0x28c01785430a3e 0x1d400280c5016a 0x230a080c00700fa) (w 0x8e43948201090e 0x35400a8237072e 0xe601c8698822b 0x1c05a80050a3e))) (q (q (w 0x9d42598690823b 0x11aa08fc68d03ee 0x804063850f0626 0x5411b858f0472) (w 0x1fdc08f40c781aa 0x147c08e80c7098e 0xde41bd8005005e 0x179407a80b511d6)) (q (w 0x1f4419f85e30c82 0x1c06283470bba 0xfdc37d40c78202 0x1fdc37a88f303ee) (w 0x1f440638701098e 0x150c28f83470bba 0x31405a80a3005e 0xe0406c40c78202))))))) (q (q (q (q (q (q (w 0xce206cc321033e 0xa3414487d102ba 0x1a0c45585ed02e6 0xc6c062869f01aa) (w 0x223c26387f70e7a 0x1c05a87b90a3e 0x40601780a30a6a 0x22ac2f681730e1d)) (q (w 0x40434f80d50d06 0x1cf418d8005018a 0x147c44784c70fee 0x14d406380b50f72) (w 0x1d0205ac02f0146 0xf2c01740c59286 0xbe41a140c7816a 0x40623e828b02aa))) (q (q (w 0x40408ec0190189 0xf7425a822c823f 0x148426c872d0af2 0x24220aac7ab026a) (w 0x45434c415d8a16 0x178c30285eb0c82 0xa2c3c285e10f1e 0xbc295800502ba)) (q (w 0x1a8208ac007016a 0x17843e888970052 0xd1c014c2750bba 0x5e613a817386fe) (w 0x1d520ccc22b0e9e 0xe6c08a41a98456 0x1fdc39b40c7818e 0xbc0638115898e)))) (q (q (q (w 0x71609a8730818f 0xbc1d489430d1d 0xbc051811f0146 0x47e0638529016a) (w 0x1c00280190331 0xc6c1cd80b5005e 0x31c294811f03ee 0x6663d587f4823f)) (q (w 0x47c05a802f0002 0x1474016845c838f 0xbc002822b1212 0x47c0638529016a) (w 0xe82016c1c70736 0x177426f87d10bf6 0xf5c13a88f50292 0x70c26f83a0818f))) (q (q (w 0x1cfa08fc7d10bf6 0x526063822b074a 0x180424c41c3823a 0xf5c487811f0b72) (w 0x63c39f41c784ea 0x70c0e3822b0eb6 0x70e08e828b0796 0x28c01780b5005a)) (q (w 0xb0c09b41dd800e 0xddc2ab85df044e 0x35434181430bda 0x14cc18d84e70d26) (w 0x142c3b3867304ea 0x8ac48480190e9e 0x83a09bc2610766 0x1d3c28580ad0a66))))) (q (q (q (q (w 0x8ac4848019026e 0x1a4209bc3b30496 0x6a4299831b02b6 0x4de09b80c70456) (w 0x28c017800703ba 0xa3a0adc02d016a 0x17b41a18319072e 0x25b20d4c39d0bba)) (q (w 0x1fc0d4811f066e 0xf5c299800700f6 0x3541ce80b50146 0xb0c1d7894e8353) (w 0x1ec41bb85df057e 0x1a341ce80d50352 0x114422e873d09ce 0x14cc1d980190a3a))) (q (q (w 0x4540cc822b1212 0x28c0178001000a 0xb60ad802d016a 0x131c26981cb0e7d) (w 0xa2c1e58149038e 0x28e0008199023a 0x47a08ec5130df1 0x7da08fc3d704ea)) (q (w 0x8ac08e41498a4e 0x1e1416885dd023e 0x101a08fc39b0516 0x149c18d86730192) (w 0x1bec0ae80fd0f2e 0x1a08fc019023e 0x12520adc0b5018e 0x4741b688650722)))) (q (q (q (w 0x2d4003815b0eb6 0x1fd404986cc823b 0x113408e87670df6 0x28c00c811f1212) (w 0x252a08ec007016a 0x193c1ce87d10d5e 0x38c346837d10ca 0x3f43cb866d0192)) (q (w 0x47448484510dea 0x28e05a80070146 0x1a5a08ec38b0d59 0x72a08fc25b030a) (w 0x56e36486c5098a 0x5763a0881b0e7d 0x1314339821f01dd 0x19c2077c1cb096a))) (q (q (w 0x19ca0d4c6731036 0x170a0e3c66d04ce 0xd9c26a41dd88ce 0x6ca0f7c4c5088a) (w 0x149c4b641b381ee 0xddc327873701a6 0xd9c3468697036a 0x96c0c284c71312)) (q (w 0x71c10f883501ba 0xa141db41f78736 0xc5c2f6831483fb 0xa3435080030fa2) (w 0xc6c1bf802910aa 0x1922107c2750a4e 0xddc32b831d006e 0x87c06e8177036a)))))) (q (q (q (q (q (w 0x1d41ee820f0cf2 0x9da10ac07d03ee 0x12041468647072a 0x1ae4166803701a6) (w 0x149c18d83770ca6 0x1a443aa8177036a 0x8c41cd8075000a 0x191a10dc21f04b6)) (q (w 0xdc38683f504e2 0xc6c32a847306ee 0x1d840da814d0d2e 0x8f416e821b087e) (w 0x3740c9825b030a 0x8540d4821f106a 0x1f403d81f71212 0x83c3674215800a))) (q (q (w 0x854364843f0d8e 0x28c484800503ee 0xc7c32441f780fa 0x6d41bb8651006e) (w 0x87c39681770e8e 0x19bc0ae81ef087e 0x7dc0ad80550e82 0x242403a807d01de)) (q (w 0x34c2ca40ef8146 0x61432786970d1a 0x20d406e825b036a 0x260c33641f7843e) (w 0xd9c39b852703ee 0x7de1cd84c71312 0x1ca10ac0371271 0x1d8210dc1f70736)))) (q (q (q (w 0xcf2115c755087e 0x69213bc5270582 0x1394281863f08ce 0x149c18d827706ee) (w 0x20d406e81930456 0x24241cd81a9043e 0xdf413b822a834b 0x24240fb821b034a)) (q (w 0x194407181b4834b 0x225c0e481fb042a 0x17642ea84b10ab6 0x9d407b833f1016) (w 0x72c396873f0e8e 0x31426281ef087e 0x242407781a502b6 0xd9c22a40ef8146))) (q (q (w 0x2424263898902b7 0x7be1fc83dd034b 0x6d4309889b0951 0x20d406e882b0326) (w 0x19b423e8527043e 0x24240d2844b0e6e 0xfd20d2c39b07f2 0x53416e84730e1a)) (q (w 0x20d406e825b047a 0x9c43aa8679043e 0x17843e88897054e 0x5243c286cf0bba) (w 0xe6c0f781a50516 0x1f407780a3000a 0x1c34478824083df 0x1a3c23980370752))))) (q (q (q (q (w 0x8f40a6865105ba 0x1cfc0fbc25b036a 0x19bc063821f106a 0x26240e587ab0d8a) (w 0x1f40f78753098e 0x3bc05181bf099e 0x28c0b781a483df 0x37408f416f8736)) (q (w 0xddc33c821f106a 0xa2c0a482d10a32 0x47e0f780ef02de 0x5be26787ab0779) (w 0x19bc10f81f71069 0xfa402d405580aa 0xbb42d8825d0d62 0x254049808f037a))) (q (q (w 0x9c408c823103c2 0xcfc20088c306ee 0x1f443028641067a 0xd0c2ee85e10bc6) (w 0x11f402a80ad00ee 0x135c0d9873f0e8e 0x250c26386c51312 0x7bc08f816f0516)) (q (w 0x1c0202ac0a301de 0x16e21f86f9041e 0x58204ac1490e01 0xf942e1858903da) (w 0x17f417a837d062e 0x149c13b855b0f3a 0x3dc2ec85cf0baa 0x1be443588f30e02)))) (q (q (q (w 0x25437d843f00b6 0x13641cd83670dea 0x250c26386f709ae 0x1405180550d7a) (w 0x16e076823e80ab 0x1cf411f816b0fb9 0x20d406e836704b6 0x9840e38989043e)) (q (w 0x26240ad84d6812b 0x1c7a04ac09507f2 0x3b410f80ef81ba 0x2541b3873d0cda) (w 0xe2c23b40959312 0x137427f816b0896 0xd9c10f88350f6a 0x12d4261873d0cfe))) (q (q (w 0x8a41a34095812a 0xc41f3855108d2 0x175432480290bfa 0x1df443980f70636) (w 0xa6c21f875b0c2e 0xdc44b887e8053 0x6d41a1865d0bc2 0xa2c3be87a7073a)) (q (w 0x211c17480290ece 0x1a5c1bb83850716 0x20d406e825b030a 0x1b5433f874d043e) (w 0x1f404a807b00fe 0x170a014c1cb09ae 0x119c1bb807b81e2 0x1fe13a87dd0f5a)))))))) (q (q (q (q (q (q (w 0x19dc11f848f0a29 0x87410f867301e3 0x5ac136411989ce 0x1f74331811f906a) (w 0x1fc08f81a882b7 0x6a208fc7dd02b6 0x47c23983dd01de 0x1c5a08cc1190fba)) (q (w 0x3bc1c7823f06e6 0xc1c3d6845501da 0x21fa077c1cb09ae 0x191444b8663006e) (w 0x9741a180e30bc2 0x1c5c33c81870722 0x19bc33b823f0a2a 0xa2c077821d043e))) (q (q (w 0xa4273811907f2 0x1f404a829b0396 0x18f2014c4c70146 0x1eb408fc38f06e6) (w 0x3c20adc4e7060e 0x72c398815b043a 0x586273898906ce 0xe3c1648373129d)) (q (w 0x139c18387ad02df 0x61c049825c834b 0x6a633b823f0a2a 0x5841fc81a5043a) (w 0x72c1b3873d09ce 0x131c04a80ad1312 0x38c0fd81b482c3 0x12c42ad865d0392)))) (q (q (q (w 0xacc40585d9006e 0x185c3be80f7067e 0x6ce14d843f0eb6 0x1e3c3d3839d0f09) (w 0x1a5c1bb833d0b9e 0x20d406e825b030a 0x1e3c35587848393 0x72433f88650b9e)) (q (w 0x19fc1be89048393 0x6cc3b381c9043e 0x135c0b086d50e9a 0x3dc02241b38396) (w 0x3c43a7404584ea 0xee20e4c21d09ce 0x61c1c8825d0192 0x8fc18d85150e2e))) (q (q (w 0x17b421f87610cee 0x21941be87d10392 0x87427384d702ba 0x11407886c882bb) (w 0x56c0fd821d02ba 0x139c0e58119015a 0x87427381a881e3 0xa6c1fc80ef1312)) (q (w 0xa40b081b301e2 0x15400284c70146 0x4661b381408053 0x1bd437c886b00f5) (w 0x1454184871680f7 0x11cc2bb815b89ce 0x119c1bb811d00f6 0x130c27387dd09fe))))) (q (q (q (q (w 0x1af403e86670232 0x123c2b4407b8146 0x100409784a682bb 0x225c302822110fe) (w 0x13ec18d85e108ce 0xe4408e87010f0a 0x145438b815b08f6 0x15dc08ec28b09ce)) (q (w 0x63c37b815d0df6 0x1bd403d82270b4e 0x1af403e86670232 0x1f7203dc4c30146) (w 0x17540fd85fd03ba 0x1be443588f3008a 0x10fc2c540458dea 0xd0c1c882fc825f))) (q (q (w 0xddc19e85cf0f1e 0x139c3ee84ff08e6 0x169c124811c82bb 0x1e3c3e28342823b) (w 0x47433388650b9e 0xa2c0ae818f0dee 0x1bd4022812f0df6 0x1c1c261807b0232)) (q (w 0x28c02a80290d7a 0x262445a87e68053 0x1b9c12f4045899e 0x1f9c04c821904b6) (w 0x131c2678989008a 0x149c16240458052 0x199406e817680ab 0x1ba402a837706fa)))) (q (q (q (w 0x73a03dc6df0dc2 0x1ec11781d50de6 0x46613a824680f7 0x1fba03dc1cb00f5) (w 0x4760ea81cf07d2 0x1b8c36f81490dd1 0x1ec21f811d025f 0x1d6a03dc1cb09ae)) (q (w 0x1ec3778119023a 0x154374407b89ae 0x1b8a0aec6df0dc2 0x57421f86e90292) (w 0x199437786df06fa 0x1ec0b0c21f0432 0x1ee26384d70396 0x1bbc0ae83770d2d))) (q (q (w 0x97c12d81850d16 0x13ac0dd88c882bb 0x1bba0bbc50702ae 0x57421f8177025e) (w 0x135c12d825f030a 0x135c0e5809902c2 0x11403d84c71312 0x1b02022c0290146)) (q (w 0x8640d2807b887e 0x133c04a87e7015a 0x130c4c483650a0a 0x7542f340958b16) (w 0x97c1c7809906e6 0x9b40b58171106a 0xc1c3d680ef087e 0xd9c1b285050fba)))))) (q (q (w 0x2662c584c31312 0xc6c3c280c90fa9 0x61c37486e304ba 0x3a41be8515091e) (w 0x1b7c3328677047e 0x26410e821f0432 0x130c4c48365012a 0xa4051804509ce)) (w 0x2341be8666808b 0x10fc37c886b00aa 0x1bd438081490df6 0x2360e586f709ae)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,1842008535035191302),(2,67),(3,92915846938676),(4,815244448400998452),(5,1842008532686258180),(6,119860593524869),(7,9150431836807028252792),(9,9150400305009278091336),(10,4685909879624235917343),(11,16913072217),(12,140754200354985),(13,1044931881915957381),(14,112163609419913),(17,8560320698774136848533),(20,633901773859161313492020494389),(21,316951037621258201802096492582),(22,761166618121928769),(23,1116985623434821720),(25,4685909879623765975061),(28,2596462899891226396705862655156277),(30,344406965469041850174313289692045529063477),(34,633901773859553127760187293760),(36,5030612046638600864382017795006513),(38,1843241),(39,7969930299079092404295),(40,41208664332234701138053953989695250485),(42,38387564191842029508689993),(44,633901773822713712496184393800),(45,1148557008569901247),(47,9445746396616225054880),(48,628948497785485299240600608821),(49,1376296),(50,1540287703718494281),(51,9335097462319832473769),(52,135255970693295),(53,1071984270167023791),(54,4685909892268954984468),(55,86441664369572614550757395),(56,9335169500115546923039),(57,454915245317103636),(59,123153825923167),(60,891805643811110984),(61,77078356174458322744156328),(63,348491518001334162182332080471791295176745),(66,86441664509200697687007261),(67,139100368904325),(70,348491185613336802812945869243649679360064),(72,127006345150633),(75,9408979010356340236457),(76,5192928284428608610942790989774900),(80,874024357531165756010856521776),(81,76473745330340620778799168),(82,1040442026183917704),(83,1144041314314469545),(85,66498963705999737239085196),(87,30528845261952103863279645),(88,5192923331155228051443370238345269),(89,1153061709319479477),(90,1157518020081156184),(91,136351589769336),(94,139654017433777),(96,42041865901982647431177163572169416757),(98,1139547610358268000),(99,633901768509592019668101046325),(101,125906699329705),(108,21270224078386015904499766873299623953),(112,972870438983204997),(116,98962556837940),(117,1040433780048076967),(118,1148557008569901229),(120,23386869886714391881018691791216411770724794408980),(122,3547423),(124,11274821685),(125,871548175221081539510446317585),(126,140750441750685),(127,1067476271956205724),(128,316951037621262706501235703881),(129,4722803382616941142047),(133,423388948413718557),(136,76473302878739515617616004),(138,136900539973704),(140,5192923313020897940781775589146697),(142,77380587557302184090968212),(143,633902378359496098039272579228),(152,109959283810345),(154,140754200109225),(155,348491185613146137678521252529891344654389),(160,140204713124056),(161,316946805938140666284986671136),(162,136351589933176),(163,140204444549313),(164,38387564205356127261229129),(165,16711753897),(166,12953575596),(168,2292182188181463838263381710028846),(169,864795044384989340),(170,5192925808548529932058461907517468),(171,12483674284),(173,9445881522749001294014),(175,139100368961693),(177,4722803383716452499485),(182,9335097462316812542088),(183,5192928283521914412884800088670364),(185,11601929382714764480635916292030308964665643253813),(188,1416251145350923398515126500491981074788270133),(189,136349979156600),(190,911162558709727164257830043665),(191,74959156740743294119247925),(192,115457101755155197461012511),(193,1139536613296480425),(196,1107991623152033961),(197,1139534413736353961),(199,17114800353),(200,1040457421158686884),(202,4722803382067185057812),(203,9150557930998920880248),(204,1153058401858355272),(205,3547457),(208,792726454156722215),(218,1153027620096704657),(219,1040457421158785193),(225,42540427931292253134585113284459438133),(226,9445854488501685108808),(227,1121482075967914012),(229,139104933036257),(232,9113736533433573089444),(236,1153061707843117231),(239,9372081033455318335680),(244,11275280449),(245,27716730953),(249,8117549265122437005452),(250,135251876954175),(254,316943179013094359008904085577),(255,316946805938140664084956717085),(259,77380661434343874742362281),(260,1031430430090764457),(261,106115557081245),(267,8412706195644597207197),(272,3481969),(273,23386869886713892994646625989992544525028775174280),(278,633902076238838756264248049880),(281,9150616508583153836152),(284,14093889002891697938463),(285,9445872482560035258516),(287,140200686117036),(290,1153061705292783773),(295,9408979014204630933664),(297,77682560753265417339060360),(305,106115355779241),(306,127006345150630),(307,16711999689),(308,1613956),(309,1630340),(311,1859716),(315,38387564173824881951580180),(317,139653010169921),(321,38689205319405180285083677),(328,9482766000939929952320),(330,75564874335436931207626906),(331,13826064583),(332,15436726471),(340,130304611565733),(342,475416127878528449511416332361),(343,70126220951343372233474217),(346,9150616503635351511160),(347,70126110225834137407889544),(349,1153058408905646249),(355,1695876),(357,368940287698807100072977268744),(359,1531279404817907789),(360,572010483688054813),(361,77075994671426125643939976),(362,9335169517714511872120),(363,77682819007702241287372948),(364,4549852937414294849610095199145540102765690928),(365,140204712902849),(366,105015844151461),(367,4665340484822453391733386723770400),(368,1139547610023534761),(370,1013420428419661972),(371,7748766872353378643851472991404070),(373,1139514621720789020),(376,10552235719785313468447),(377,9408965512754617893036),(378,15237582624165078884425),(381,38387453524891685071028303),(384,136904701575337),(385,9445881521099734040775),(387,1148557009912176828),(394,106390195064589518612693065),(395,15053020599040051101762),(401,130857387729065),(402,13135149190774270754852),(404,138553767559237),(405,77379554481080115246923921),(406,4543769844176756042334519537270920),(408,1786067),(409,76473745582582886203850804),(413,29319919527915765629190164),(416,564567155771003225575670390932),(418,45036471745794751182078020),(421,131407076245678),(427,66796988920401885345120297),(428,2190757759251544668352068463411268),(429,37363426875251296802575739917720743014302249697284),(430,1126026915603955899),(437,1026926830060470372),(439,3969700083040471654319362483739094805230501924),(448,106692426456441132325404720),(454,17181909193),(457,9076834016644946051240),(458,38690312137562053356797984),(459,106390194929469434559201311),(472,9445881522749135298680),(481,1116992224732807288),(482,9335178524913900683425),(483,1148544913942053033),(484,1062975419631083653),(489,12987516719978485653534),(493,15436906723),(496,9445854487954010316969),(497,105557411659804),(501,1049447026616762533),(502,99135754595086069412732996),(507,1121523316177830057),(509,13208364209916567371849),(510,136347495702623),(511,32946918338680239438708780),(514,1148557008301465769),(516,1144053405720756252),(520,911162558709718157057434591273),(553,139654017433774),(559,1116963634611683425),(560,1139532208941039644),(561,4722938493354809950240),(562,41209982773038860835982467329014964277),(566,76776124449310096210509926),(567,4685981958111477964862),(570,864757655955570729),(572,138554371571884),(575,127008962560169),(578,1153061709319512221),(580,1139547611433017537),(581,13503584176538181550126),(585,9335115471767049961629),(587,106115020243101),(590,103366241132713),(591,27716837426),(592,9408979019154983493822),(594,11363937476332505939988),(599,188025011970118),(601,1121522212638867486),(603,34897276696675924009067842456994492762027211530271),(604,77078171598925695356076152),(606,1843368),(617,1153058410315161769),(631,4605278129172223807062872598278588722674384940),(632,316946806011927643679605063753),(636,936835043887792261),(648,6641368351272113438760),(653,9298226493818341236872),(654,9445854487402173464648),(682,9445840957362442461344),(684,1531277205525733396),(688,123160269398222),(689,77380661420841874503508146),(696,14942340130748496445506),(699,17114325164),(702,74357498236005667636060326),(704,314470925933212749247080030237),(707,1153061709319389359),(709,140204713124072),(710,1044934630695026821),(711,4685909892269961912352),(713,3416373),(718,66526762467348),(719,15301902436),(720,13422854216),(723,139100905914525),(725,12885983296),(726,1081456),(727,15436120166),(728,15033466976),(729,12080676916),(730,16712007881),(736,107598235332395619655786537),(739,8412530547011919970441),(740,1117012568181407864),(741,1044962122311188649),(745,22952001609),(753,3514711),(756,1035937877538168884),(760,1860043277731438630),(761,139100369043604),(762,126451958227017),(765,3416421),(766,3481957),(770,3481959),(775,58489926435844347239676674197368275008),(778,1035926878865449012),(779,1144039663100477509),(780,1044953874295750788),(786,1026919679208005684),(787,1144039658134380649),(790,77380661434359819741642942),(791,125357748330601),(792,138553766912105),(793,22952222814),(794,126451958227045),(795,115759370103550851404333136),(796,8412616116501197168692),(820,1153027619291398301),(827,139101174472878),(832,139100905971886),(833,106390194929467784755159071),(836,16711983305),(837,77380587534764394274947232),(843,9445872497403912134830),(850,13208364209916567396425),(851,1026924081684324520),(852,1148557008368713906),(853,17046446175),(864,9408979025202096021672),(870,140204712665248),(900,871548476862227118710610714641),(901,9445872512250003554485),(904,9445863504498644082848),(906,1720445434923434075),(907,9445881522749001416894),(909,77380587534779238151790760),(910,12148088965),(913,14093889002891899527230),(916,106390194929471083827011616),(917,17046732926),(943,16912228447),(953,1148557006153785504),(955,1153027620096778400),(963,99517749108884),(966,262470492037476332793191841836),(967,3383639),(969,1071984270166614182),(970,9150454357554480742416),(971,1153060605781156000),(973,1117018059497611305),(974,3383679),(975,8707854093673433071668),(976,1157564209166024768),(978,1121523865060376640),(981,119305065463880),(982,1148557007965921468),(984,38689205319407381657157652),(987,141304358969408),(988,141303955308608),(991,1148557007965921461),(993,8560320667435773526149),(995,125906229543045),(997,141295700869184),(1000,3416405),(1003,316943783476004166323491381280),(1004,21269615559049534883946869228933873696),(1006,1153061709319864508),(1008,1148557008301686972),(1011,977380083239551028),(1012,8560158544446727987336),(1013,16712007896),(1014,136903694819497),(1016,124524082223690521447628832),(1018,17181909208),(1019,136905708085417),(1024,1121527164602982497),(1026,16644079736),(1029,31435797993684394429415444),(1037,140754200355045),(1039,3383655),(1045,27716730968),(1046,23690199128),(1047,4722803383716452892704),(1050,1153060605781213341),(1053,972870438983278725),(1056,21269757543346214365297005674463756296),(1063,9335097462319832539309),(1065,12148048020),(1066,1540300898059354182),(1067,2793801),(1068,9335097462319832735908),(1074,1531277205525930013),(1077,1026930679088717888),(1080,140204578291884),(1083,1026930678283411508),(1088,125351372595241),(1091,21269940112270350741253668589885849632),(1093,1157562008733728868),(1095,141303955308656),(1097,103366241173637),(1098,140754200363233),(1104,14093889002891697963059),(1107,9445881522749001547966),(1109,38689205319405182097342496),(1114,139101174407316),(1115,139101174407332),(1123,1720445434923409502),(1125,3800484191129942917140),(1126,141295700803648),(1129,12617949317),(1131,1613989),(1134,1603340298196131908),(1135,1121523316177813670),(1137,77380070868302693309612176),(1139,1531279404549349396),(1141,51683221241876),(1146,188023401283657),(1152,124524082295756912652320816),(1156,17181909224),(1159,32644834507279763644121108),(1161,972888031169323141),(1163,1878059875465732164),(1165,25703465048),(1166,136904701681880),(1168,125352446599209),(1172,1031423832416747653),(1174,1148557009912430780),(1175,140200686010534),(1177,2064516),(1182,9445809432165856174240),(1183,9445881505702812721327),(1185,16980582625),(1186,31435318265738591692029960),(1187,314470925933212749247080038431),(1189,125731864331660682236395552),(1190,138551351058529),(1195,14966915271),(1198,16980025501),(1199,77379554490087314904653984),(1200,1139547611433017560),(1201,633901772789619492524257509520),(1204,1585336894332870685),(1206,4722803383716721393696),(1208,972888032578633861),(1211,4722803382616940863517),(1212,1026913082138239016),(1214,9408979023553499766974),(1216,115457138711699237825658942),(1217,436900846807261204),(1218,1044962118485704840),(1220,1139547611432943809),(1228,106391412554193186776121432),(1234,9335097462319832506541),(1235,911162558709727164256689332265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25604686c10e0d 0x13fc08e808302dd 0x2cc21f84e7060e 0x72c0468707012a) (w 0x1b5c1c684c709ae 0xa60518029008a 0x199c30789130b55 0x20ac2e785eb10ca)) (q (w 0x150c380851f06ce 0xa43dc87a10736 0x1be44358172808b 0x1bd418d839b000a) (w 0xa5c0c688de811b 0xdf413b409588a6 0x1c2432640ad80fa 0xc2c17f85eb09f2))) (q (q (w 0x16ac1a380950f1e 0x199c34388010dea 0x40437d808d015a 0x1e841cd851f0dea) (w 0x1b5c02287010f72 0x11601485430f6e 0x36c42080370c99 0x199c04183410192)) (q (w 0x1541bb837d05d6 0xe6c35e86f910d6 0x16aa046c6f50636 0x99c04681b90f8e) (w 0x1e842a187010a3e 0x25c42d5408d8f72 0xdf441585eb1332 0x52437a836707c6)))) (q (q (q (w 0x1140df808d0df6 0x28c2a187010a3e 0xa43dc87a10736 0x11610380988053) (w 0x10fc3ae81490ed1 0x25613a890e811b 0x9d41a240998ea2 0x115c04687510232)) (q (w 0xfec07840a388b6 0x207c04a875109a6 0x19d403e88650b9e 0x26241b384850e66) (w 0x150c22d845908ae 0x17e2077c0290dfa 0x25446e81c1093e 0x1dd4046875104ea))) (q (q (w 0x115c1b380ef0e66 0x150c26b898908b6 0x1dd2046c0290dfa 0xd9c39980a3008a) (w 0x8642a184d71312 0xa437e808d0dca 0x1142448742808b 0xa626380290dfa)) (q (w 0xa420a854309ad 0x10ec13386f4808b 0x23638080290d7a 0x1bd421683f70df1) (w 0x1c04014808d0fee 0x1af43fb86f4811b 0x23437d84230842 0xa602280290e02))))) (q (q (q (q (w 0x1160d881f51141 0x1722014c4c70051 0x1f743d682e306e6 0x12840ad848f0cee) (w 0x236076823f0e2e 0xfbc00f84f5017d 0xb3c27740a387e6 0x17b42f583770fa2)) (q (w 0x5ac1ca83bf0a06 0x149c069832102b2 0x1de432c8231029a 0x37441a81b504b6) (w 0xa0a077c69b07fa 0x3bc34d867b08be 0x87c0bf40f187fa 0x3c61fe80f10233))) (q (q (w 0x18b412c837312c5 0x90c0ec80e30cee 0x3c43c086cd05b6 0xbc3b18005099a) (w 0x3c61d980290002 0x1bac345808b1169 0xa4000802f01e2 0xdf433d408b87ba)) (q (w 0x1d22078c46501ba 0x1b44045812f809a 0x22e0148001005e 0x532046c4c90119) (w 0x20d412d815d934a 0x1a6c141867b01ba 0xf643bc85270232 0x110404687810736)))) (q (q (q (w 0x1d8c04587570e72 0x8ea0b0c0290002 0x20120b5c0dd0106 0x1bac0b7c1b90f8e) (w 0x22c3ab816102e3 0xeda0b0c0010052 0x1a5c1bb8173905a 0x87c41a825b030a)) (q (w 0x2b418d85270cf6 0x1e041cd80f10ef2 0x5840b88177811a 0x43b1808b0eae) (w 0x57412f408b8052 0x24f4035415d84b6 0x57410e8677029a 0x22c097415d87b2))) (q (q (w 0xa4000802f0da2 0xc4c241878c8117 0x8e4391850f04f2 0x17ac3208339076e) (w 0x17743c785e30fa2 0x120c240836e82c3 0x5c611c850f0a1a 0x6ac0298113004d)) (q (w 0xce406982710cb2 0xa0c33d81bf12da 0x44e1a385dd0fa2 0x14c0bfc0fb0cb1) (w 0x17ac0898377017e 0xd1c02080810f1e 0xa0c33d8257100a 0x1c8c0b840418d36)))))) (q (q (q (q (q (w 0x173c2ea879d0bfa 0x5860b083468227 0x13bc2fc891b02e1 0x5640b0837b06f2) (w 0x1a6c0208231029a 0xf7439c87490a3e 0x401786d101ee 0x19ec141869a8083)) (q (w 0x4643a440f781ba 0x20405141198a8a 0x19ec051c80504fa 0x1a6c1ec84410506) (w 0x3dc08c80410eae 0xa4428f8763000a 0x1f2c2a287490ef2 0x401487390116))) (q (q (w 0xdf410b867a8083 0xc840b9411986ee 0x5c6000879502c3 0x1d407981130679) (w 0x8c434d88b5116e 0xf7408c821904ae 0x38c000802f0e92 0x4640b881610cb2)) (q (w 0x1d2401783dd0d4e 0x19ea089c2190002 0x147c34d895d12ee 0x58600085450e92) (w 0xdf433d80dd0145 0x1d5c1ec844102c2 0x10437582190226 0x147c3b180050e72)))) (q (q (q (w 0x1d243bc82910f96 0x4014808b0a8a 0x44e18d81788083 0x1a6a0b0c82d0629) (w 0xb2a0b8c0290002 0xfd405f803704e2 0x11cc0b281690f2a 0x124a01bc21f029e)) (q (w 0x1c242338659034e 0x1e3c11085eb0956 0xd1c0c9831b0bc2 0xbc368803702e2) (w 0x1d5c1ec80ad0cf6 0xddc3b180050226 0x1d2402080f102c2 0x1f2c14887790a8a))) (q (q (w 0xa4000808b0a3e 0x196402b80aa806f 0x14042f584e90e12 0x564239869b09de) (w 0x95c118814d047a 0xddc1bd8379006e 0x87c089875702c2 0x1407880ad0cf6)) (q (w 0x1d243bc82910a3e 0x151402080010f96 0x15201bc0290116 0x201202ac3dd0232) (w 0xdf433d815f021e 0x1543ab800102c2 0x1d2402080370dd6 0x15143e582910ef2))))) (q (q (q (q (w 0x4017808b0a3e 0x4441f940378052 0x1e5c368404187de 0x149c07b842f00ab) (w 0x1d5a02bc0290736 0x149c07b805702ba 0x1d8c01b84150ef2 0x42a02bc39b0052)) (q (w 0x494129408b8736 0x1b44055c04b099a 0x1ce43b18415085e 0xdf4045410b8ef2) (w 0x19ec10f80a28117 0x42c3ab83d90116 0xe6c02b851f01ee 0x1ce43b18037082a))) (q (q (w 0x12f43a440578052 0x151407387970147 0x15e01480570e92 0xe743e883211295) (w 0x21941be86590217 0x19ec06480e30d36 0x1e6c36882450ee6 0x446014808d0ef2)) (q (w 0x1dcc089c0e70e91 0x1de43cd86d10222 0x15c3e58781011a 0x15e0148763006e) (w 0x1b440bb84350ead 0x4461cd80f10f2e 0x39c3bc843b00a9 0x15601481110e92)))) (q (q (q (w 0x2b436881970cf5 0x1d241b480f70876 0x147c2a282910ef2 0x15614d802900aa) (w 0x2343ab842d0ef1 0x15c02a87cb0f02 0x1560148763006e 0x15e13e810f07e5)) (q (w 0x23637580b71169 0x96202ac02900aa 0x2b6053814d0346 0x25e205bc1e700c5) (w 0x4c436141119242 0x198c21c86788233 0x53e05b80548263 0x98c12881bd04c9))) (q (q (w 0x10543bb8125027a 0x12c01f85a082b3 0x39c3bb415982b2 0xdc0ac814e82c3) (w 0x5a6131813c82b3 0x1cb40b8c0e702b9 0x12c317866d0116 0x83410f80eb02d2)) (q (w 0x10540a78159043a 0xa0a0a7c055006e 0x19cc3a081598a46 0xea43cb80fd01ce) (w 0x1540a780b70d26 0x1b5421c877c829f 0x34134804082e7 0x16c38b815b06e6))))))) (q (q (q (q (q (q (w 0x13243d687dd05c6 0x105408883d902e6 0x19dc24784a08083 0x104088817300b6) (w 0xdf41ce859c8083 0x5de33c869900fa 0x1a44338839d0505 0x5de0bb842b0a5a)) (q (w 0x5e63a3842b0e7d 0x9143b980e702ee 0x3f433f41778c4e 0x61634f86ab0506) (w 0x1eb438b83730c59 0x6120cbc4c900b6 0xecc0cb877d0a5a 0x1df42028746830b))) (q (q (w 0x5860b0874c8347 0x65e3b980e7032d 0x5860bb818502c2 0x13240bbc48f0819) (w 0x45c02583d90e7a 0x3ac00d8139027a 0x874106867704c6 0x6fc20a804102c2)) (q (w 0x61621c876082c3 0xe74141852d0ec1 0x19cc07386930e82 0x61436482450ee6) (w 0xdc0a781610ece 0x10e435d414f80aa 0x1d445a41618dd2 0x57406481a58f62)))) (q (q (q (w 0x10e4031415d8736 0x148c1be815c8353 0x5ac0988111082a 0x6a40b887468263) (w 0x58408884150262 0x4c60a78055006e 0x2b61ec80670159 0x57628284150c4a)) (q (w 0x19c13180eb0271 0x5c61ec8209020e 0x19e41be80cf0349 0x1d41b541a58d32) (w 0x19c41be80cf0f62 0x148c0d2842b0d22 0x5ac0bc80cf8736 0x10540ae81710316))) (q (q (w 0xdc098814f00aa 0x1b74025816882bb 0x874106821901d6 0x1054098815d02f3) (w 0x1d02098c14f006e 0x1b240c58183019e 0x1cc4371816b030a 0x53c02a80370262)) (q (w 0x56c0738560819f 0x13243df824f0e2e 0x104088817300b6 0x4c60c286c88083) (w 0x65c31240418082 0x3fc3ee415d8dde 0x5c431387bf012e 0x10540ae818b02d6))))) (q (q (q (q (w 0x60c31a874e812f 0x4f207fc7310dc6 0x5e404b415d8096 0x53c067804101fe) (w 0x10602a8037082a 0x141420a80ad0c5d 0x18bc0cb877c812f 0x10dc36785f5012e)) (q (w 0x16b204bc29b087a 0x87407582630036 0x1b3c04b85f5041a 0x1054020843d086e) (w 0x16b200dc055006e 0x4441ec811900ae 0x5840318439082a 0x15401b8131016e))) (q (q (w 0x9f408481908083 0x1054055862e812f 0x2b6135847e8157 0x20ec2d040b7812e) (w 0x1cb4045866d01ba 0xa405580b706d2 0x2dc31240ab8a8a 0x1caa055c0ab0dba)) (q (w 0x2ac39e8627012e 0x10ac2cf40ab8a72 0x5a2067c8930b5a 0x1fa406781bb01d6) (w 0x2ac0b8862f0096 0x1054020801b00aa 0x34c3f840ab806e 0x1a4c32a878f0642)))) (q (q (q (w 0x42409f81ad0c66 0x12c3a7839b0b5e 0x1d8431a87410ece 0x33e20a851f0e62) (w 0x1cf436e808b0cd9 0x3ac09e804b0e5a 0x954106821f0432 0x10406780ab043a)) (q (w 0x151402a8037082a 0x16b2020c01b0a72 0xeda045c0dd1076 0xdf43e882a10bda) (w 0x2ae1cd886505a2 0x1ba4055808b0cf1 0x2334367874702e2 0x10dc2fa862f06d2))) (q (q (w 0x1514020829b087a 0x105402a801b0a3e 0x1d4200dc029006e 0x10e421586cb016e) (w 0x1db4000875d0ed2 0xde00d87330052 0x401b84370ed1 0x6e014801b0eda)) (q (w 0x19ea01bc76d01dd 0x4bc01b85270506 0x1db401786d1000a 0xde34d80710ef2) (w 0x184c0c9817d0cb1 0x3dc415825f036a 0x9a2020c47d0a4e 0x13f425d83f504fa)))))) (q (q (q (q (q (w 0x8f40a682dd08e6 0x1d24073825b04be 0x1ce401b87570082 0xde34d80710ef2) (w 0x56c4be81870695 0x1e0412184cb04b2 0x24fa01bc3f9006e 0x9641c781af06e6)) (q (w 0x232020c0e701c6 0x108c3bc4037806e 0x1e5c058811280ab 0x105c3ab81830dd6) (w 0xdc02a86d10ef2 0xde01487390036 0x23ac19c800305b1 0x95c17d83770326))) (q (q (w 0x46c11884ad017e 0x1c54284808100a6 0x190440282e71302 0xd1c2f085e30c0a) (w 0x1db401786d108fa 0x219433d861301ee 0x3ec32c882b0b9e 0x1441585eb0d36)) (q (w 0x147c3bc85450e92 0x19ec2e785588007 0x22d44ae882b00ea 0x15143a480030dd6) (w 0x1a6c0d6817e8007 0x19044c0823104ae 0x3dc3c785e30bd6 0x60c37583470e92)))) (q (q (q (w 0x108c20b86d10eae 0x1f2c14887790006 0x1ce401b851f0a8a 0x1d1a001c01b0052) (w 0x3f4073867902b2 0x60c1d486e90f2e 0xde39b87550d32 0x1f743d682e3023d)) (q (w 0x68c27382450766 0xde36780370efa 0xba418b805d06b5 0xe5c1dd87290186) (w 0x3407a87d10bd6 0x17942ee878f01a6 0x18cc32b809f0152 0x11c402982630176))) (q (q (w 0x204013813f09ea 0x4413e81090792 0xa0c33c80dd0b5a 0x60c1cd86e90d32) (w 0x1b3c3aa87470096 0x151446687690e6e 0x107c20c80370a3e 0xc0008415084e)) (q (w 0xa0a001c01b000a 0x1a6c1d480a30a4e 0x363b6802f0ef2 0xe4407389830e91) (w 0x343c082db0d9a 0x1bac10f867b00fa 0x3601480030432 0x46025812102d1))))) (q (q (q (q (w 0x3420a80550da2 0x19dc39c820d0036 0x1b3a006c0290006 0x83433b87370022) (w 0x109c0018001082a 0x6c0068001083e 0x1d241cd80f08007 0x11bc051400d81ce)) (q (w 0x3412d82310ef2 0x10a403f400d8256 0x1a6c1ce80f08023 0x1d5a013c0e70e92) (w 0x1e04008825b00b6 0x1de2006c027001a 0x1b4401780118842 0xc00d800d006f))) (q (q (w 0x1c6a006c0290eda 0x4ac1ee827506ae 0x52405140558852 0x176214812b0ef2) (w 0x3b402d82e30081 0x1e043ee87ad049e 0x4ac02a875700ba 0x44003404182d6)) (q (w 0x3437580410da2 0xa43b680030036 0xa2c16880a2801b 0x1b343c040118256) (w 0xdc37580270022 0x3410f82190cf6 0xa43b680030036 0x462108148801b)))) (q (q (q (w 0x15143e587790e92 0xc00d8029001a 0x342128000801b 0x1aa001c01b0006) (w 0x107c3a7400d830e 0x124414b401b8eaa 0x42158700804f 0xde00180290e06)) (q (w 0x107c37d80970b55 0x423a86bd0e02 0x1be437a80290e06 0x1c0201bc003006e) (w 0x3ac0bb4041886e 0xda02ac4c902ae 0xc38180010082 0x3409c40038052))) (q (q (w 0x3606586810246 0x1b7a014c1e30005 0xa43684037897a 0xd2c45340298dd6) (w 0x16e07c80028083 0x17602d87e70fe9 0x199406d89130b65 0x20ac32585eb12d2)) (q (w 0x136c30a841501b2 0xe6c26382670fce 0x150429a86df0dde 0x1b74374805d0a3e) (w 0x10202ec00300b6 0x119c208404182b6 0xbd4240890080e3 0x1c43cf407f8622)))))))) (q (q (q (q (q (q (q (w 0x13c42f083770442 0x14cc18d843b0686 0x3a4371829b0bd2 0x17ec192879e80e3) (w 0x21042f683770266 0x1a1406a86830286 0x10fc07486e110ee 0xc6c29980710b16)) (q (w 0x1ba421d829b0006 0x16c35d80370dde 0x3542c7407180ba 0x1ba418d86850117) (w 0x16c03880370006 0x123c035403780ba 0x6f405481f880b7 0x11c40ab85770b92))) (q (q (w 0x16c2d3850108e6 0x100c158405d89ce 0xeac2e483270572 0x14dc38b815b114e) (w 0x12e41e640718992 0x19641c4832a811b 0x33406887ab0cf6 0x25e3a487390192)) (q (w 0xcc2014c0370051 0xd740fc809f86ea 0x6e43e340a9837a 0x2c620e85c08157) (w 0xc5205bc4cb05e5 0xe7c07d40bb8a4e 0x1b61a7806c8187 0x542065c449055d)))) (q (q (q (w 0x108408040cf88ae 0x34e29580d881a3 0x65206cc41b0d49 0x14dc11140e9869e) (w 0x3b6360872a81d7 0x162c39540ef810e 0x21e04380ef087e 0x3be36082670e79)) (q (w 0x3c62c586890e79 0x3b2077c0ef087e 0x1df2076c1b91126 0x12f413d40f78d82) (w 0x1a7c0cd80cd049a 0x78419f82310bb2 0xfe433f846d0c2e 0x67436081fb0372))) (q (q (w 0x21c26280ed01ee 0x2841e040ed8536 0x20041be831b08f6 0x1d3421d819d01ae) (w 0x147c2a0888f0cfe 0x3b421f89090b16 0x1ec2c54087810e 0xc07780870daa)) (q (w 0xd844b0407b806e 0xdf435587b0810f 0x9ec3a6840901ae 0x1cf400184c7010e) (w 0x15dc239892c8143 0x161c1c986c10166 0x3b60dc84c70a6a 0x25142e7812d0be1))))) (q (q (q (q (w 0x1d6c30b88e71196 0x3be214828b0536 0x28407780ab0e55 0xdc07687670daa) (w 0x1b40e3407b80f6 0xc1fc80a192ba 0x2584222872c81df 0x1ec07787ab09b6)) (q (w 0x19b2077c4c7006e 0x13c16f40f780da 0x11c1da8271061a 0x191419e833f134e) (w 0x20ac06985cf0c26 0xe6c036867908fa 0x17ac4b440478a56 0x11c338804f9056))) (q (q (w 0x3dc1b384db082a 0xe6c26380a112ba 0x13c33640478006 0xe6c023868912ba) (w 0x21c3a040478006 0x234c2d8404f8e62 0x7ec2c0868e810f 0x257433780870143)) (q (w 0x25843a3819d010f 0x3bc023804f0f56 0x1ec01b8003098e 0x13e0368672808f) (w 0x1d1a023c04700c5 0x23c2f940d3855a 0x6e4263880100d2 0xdf43eb4069923a)))) (q (q (q (w 0x19e43b0839b01ae 0x23e282827b0e8e 0x252069c0d30ea9 0x120c25684e1019e) (w 0x173c3ce850f0a1a 0x8141ff40cf91ce 0xdf41ca87d9110e 0x19c418d807f01ae)) (q (w 0x9cc4ae873f0eaa 0xc282827b04ea 0x3cc0af80d280ff 0x12b4271880b019e) (w 0x1e741a1850d0512 0x92c47385cf0f1e 0x33e001850504f6 0x19c406b837d0675))) (q (q (w 0x1cfc3aa895d0636 0x1fe001807f019e 0x1a4203bc39b00ed 0x12f403b823700e6) (w 0x257406940cf8006 0x1dc067807f033a 0x12f444080050496 0x2ac2d8407f8006)) (q (w 0x1a603f84bd00d2 0x1fe001895d011d 0x344062895d009d 0x1fc001850504f6) (w 0x18c25e806900ee 0x11e01b807b008e 0x162c18083670e79 0x1ccc016404f888e)))))) (q (q (q (q (q (w 0x4d40e2841700c7 0x1a600181150a3a 0x1dd43b384170169 0x1a429a888f1116) (w 0x1a422680f080d3 0x13e023804f00d3 0x18e20a845100c5 0x143a03bc5411211)) (q (w 0x17ac341849b1236 0x3a43d8837b09de 0x5406a82370402 0x1ccc39b802d0d1a) (w 0x14ac1cd80050296 0x1eac3f540158006 0x1b743f387ec80f7 0x11c031807b002a))) (q (q (w 0x1cf200ac04f0006 0x257407b404f8296 0x162c03d804f0296 0x11c00a800300c6) (w 0x13e20b873e802b 0xb422b845b0131 0x23e46e802c80ff 0x1dd43be842d0059)) (q (w 0x162c20a808e8133 0x239c2ea85fd0132 0x1d9a047c00304ea 0x1d6c016842107ee) (w 0x33e14d87750efa 0x134c20a87510059 0x33c26185350b16 0x11c00a8003011e)))) (q (q (q (w 0x1054226807e811f 0x1d1c1cd85d280ff 0x173c484878f0a82 0xc03f88e7085a) (w 0xc6c045869081a7 0x1a62045c73f0eaa 0x17ac19f82a30d06 0x1942ee878f0fa2)) (q (w 0x1d1c1cd83f70ec2 0xc282829b04f6 0x3a60f585ce80cb 0x1e3c2f586830965) (w 0x3a419f829f095e 0x1084001839b0636 0x19421083f7018a 0xa6c069808b04f6))) (q (q (w 0x1fc03b80030a0a 0x5243ae40658006 0x1d443b4874307ee 0x115c22d80951286) (w 0xa6c0018065005a 0x560238015011e 0x136a023c0990005 0xf840e882d70136)) (q (w 0x1d6a032c16d020e 0xea40c0407f808e 0x1b140f186de811f 0x25600a84bd069e) (w 0xd3404a87a10fe9 0x19ba04ac015069e 0x1d1a04cc95d0142 0x1d040a0874d010e))))) (q (q (q (q (w 0x1d1c0ce834d04ce 0x21e1a783510e5a 0x112c26c82190e15 0x21c3d287a10dee) (w 0xd441a686c50e5a 0x25425e8087869e 0x114403d4095802a 0xd4404a872d00f7)) (q (w 0x66204ac015069e 0xd3c1a880950a82 0x13c0044015802a 0x1d0c3a0874702da) (w 0x6fc17084510096 0x1bac03087488013 0x13e00a876d0006 0x3d412680850cf5))) (q (q (w 0x179406480df0336 0x84475834705ca 0x4944c28049100a 0x1de420b85290ec6) (w 0x13c03987390096 0x1db4014802f082a 0x1a6c3c082370752 0x29a024c003002a)) (q (w 0x9e191847f004e 0x8cc39c80d10ec6 0x1d5c02787790a52 0xc3c083a90092) (w 0x12600a869b0052 0x10b4299803d0e71 0xa401786eb0ef2 0x543a4876d0006)))) (q (q (q (w 0x13e0608002807b 0x1d8c191848d00b9 0xddc02787390842 0x14cc14187b10cf6) (w 0x35401e87570ef2 0x1a6c3758749073a 0xc014802f082a 0xf602480150eda)) (q (w 0x45c012c02500e1 0x261409e81650aee 0xf7420b8763024a 0xad43ab405d882a) (w 0x1de4025836300ba 0x1d8c1e3875680bb 0x17439c8421085a 0x12401e805d8ef2))) (q (q (w 0x543b68029005e 0x2574036867a807b 0xc00a8781007a 0x12f2024c0150e92) (w 0x5401e8049028a 0x3e112800e8093 0x6dc0b688590039 0xaa200ec3d9020e)) (q (w 0x2cc0e687dd0d4e 0x1a0424e40618b0e 0x4940f082490aee 0x132c00984170ec6) (w 0xe743d840138372 0x19ec34d80d706fa 0x1d243bc895d0a66 0xf40018015097a))))))) (q (q (q (q (q (q (w 0xf4009877880db 0x1db4036802f0092 0x743b14049802a 0x105421684210eae) (w 0x1243bc801d8536 0x1db401e806d005e 0x17c046403d802a 0xb541d6895e8093)) (q (w 0x14dc39c80590092 0x6e403040498e92 0xf41a780a280b3 0x64c0d0405f802a) (w 0x2943b189470056 0x19ec010802b8406 0x22411b80970a52 0x1e5c04e870302f6))) (q (q (w 0x1de41d486eb0096 0x1e0402f834d0e72 0xf41a8834f0d36 0x1142524061802a) (w 0x13344c2879d0b26 0x168c2d28449024a 0x1164a3824d0ec6 0x8dc3bc819f0a52)) (q (w 0x19ec32c87030406 0x32406f80e501ce 0x1d2434d83a900c2 0x1ce402f804b069e) (w 0x1bac3c0803d06a2 0x3340154061802a 0x5ec044867b0042 0xea4375804b013a)))) (q (q (q (w 0x112015c69b046e 0x19ec32c8203033e 0xac06480df01ca 0x12c34d83a9046e) (w 0x15143bc87030dd6 0x1d241a680610a3e 0xf41a88739069e 0xae00a878100be)) (q (w 0x1ce402f834d0569 0xac3ab803d06a2 0x17c00a8145002a 0x20142bb80248057) (w 0x4944c2813d02ca 0x1aa2012c04b0892 0xe0c28b833103ae 0x14dc27387e1078a))) (q (q (w 0x12401283db0996 0xd4439c805f0056 0xf41a6834f0e92 0x235c1694045802a) (w 0x10407581db03ae 0x12c181804502a6 0x37c01284cb09ce 0xac02480e70a6e)) (q (w 0x1d241a8873900be 0x5401e834d069e 0xd4439c805f056a 0xec400a803d069a) (w 0xd3c3a4802b0a6e 0x20ba00ac015007a 0x67404c40258d56 0x1b143a680c50e8e))))) (q (q (q (q (w 0xa64158830d004a 0x130406483310592 0x171c1f584f3013a 0x6e44298787039e) (w 0x5403a8003006e 0x99c1ed84c70fd6 0xd9c3fa851f0d12 0x1a3c3ce808e804b)) (q (w 0x1d1c36f80b10bf2 0x1d3439f80c50f42 0xd3c19a80870d8a 0x1a2413387f5004a) (w 0x1d6a012c367002a 0x102439581ff0156 0x19e2015c73d0efa 0xf4c341866d0636))) (q (q (w 0xd1c3c785eb12d2 0x2574355827b0056 0x2bc39f402b8006 0x33405583a9046e) (w 0x1d3433785b10d1e 0xdc4ae802b0e5a 0x1cb201bc0250006 0xdc01ec34f06a2)) (q (w 0xd3c0144025804a 0x19ec06b8162806f 0xc295839b12ba 0x1d243c08037069e) (w 0x2cc08e4025804a 0x5403a84d70d82 0x14d4261834f0052 0x255c05b4037804a)))) (q (q (q (w 0x49c24784410826 0xf64054815700b6 0x40a020c5770996 0x1a6c33d851f06fa) (w 0xa4001895d00b2 0x5bc01b8025069e 0xde1a78029006e 0xa401b86c10e91)) (q (w 0x206c0764045804a 0x1d2401480450a6a 0x1bda014c025006e 0x21c4c486df03c6) (w 0x1b142618029069a 0x12f401280370e92 0xa60318908804b 0x70a01bc14b0049))) (q (q (w 0x24240348415026e 0x33a022c0030032 0x11429a873d008e 0x11601b80250006) (w 0xb404580c70eb9 0xa44848415089a 0x11401280190006 0x1cb4019868c8053)) (q (w 0x11400a80370006 0x1401c8746808f 0x12625980248073 0x12401983f70e81) (w 0x9401c842d0116 0x11400a80370006 0xce02380290a3e 0x1da41fb842d0115)))))) (q (q (q (q (q (w 0xc01280330eba 0xce0238045006e 0x190434c8237096d 0x21543c785e30bd6) (w 0xa2c21087470736 0x11400180050066 0x1602380290a3e 0xe6c18d8637118d)) (q (w 0x115c22c87430ed2 0x11c0028033805a 0x147c0228003004a 0xfdc37040058052) (w 0x1ba4210842d0dc6 0x1437280070dba 0x8b2002c025006e 0x12d403e802d08c2))) (q (q (w 0x63c1998415089a 0x15041b2889512c2 0x5400180050766 0x1ec01e4005804a) (w 0x144403e81550a82 0xd341a783510282 0x940958015000a 0x52c015872c800b)) (q (w 0x1401280630b16 0xac3a340078006 0x242428f8033085a 0x19403f80030116) (w 0x142c580070536 0x9d41ac4029804a 0x1d743a8831b0516 0x115c22d87430ed2)))) (q (q (q (w 0x1054223844d005a 0xc01280070052 0xc0318894800f 0xa601280070a82) (w 0x1802015c077000d 0x1d4406c8275122e 0x105401684590eba 0xf8400c80290056)) (q (w 0xc00385410576 0xf2003c025000a 0xd3c18080091286 0x940028007069a) (w 0x940278748800b 0x1ce437580050ef2 0x118c3c04007800a 0x4c1be80d70a66))) (q (q (w 0x1c3bc800f0cf6 0x1db4012802f0006 0x142003c0050e92 0x1c843b687810a56) (w 0x84c02040098e92 0x19ec00484e700aa 0xc00a86eb00fa 0x10843b183d900ce)) (q (w 0x1c3bc842d0eae 0x1db4012802f082a 0x1c3bc801d000a 0x143b68025005e) (w 0x1d5c02e8026800f 0x1de42108763085a 0x19ec06f82e50e72 0x1db4017800700fa))))) (q (q (q (q (w 0x1bac00a8075004a 0x5403a83c3000a 0x1baa003c005004a 0x37c33d807d0786) (w 0xd443a4873905ca 0x940028007069e 0xa002c01500ea 0x1e002835303d2)) (q (w 0x2621884190e61 0x2439784250e9d 0x3e31a801a8013 0xd4c00181e50c49) (w 0x1e2009c0050002 0x1c009871d04d6 0x3c1fc862f0536 0x152009c0050002))) (q (q (w 0x15dc13284bf037a 0x2f40ae4015824a 0x1ba421b80150dba 0x107c371401583ca) (w 0xc1400a401b8dd2 0x11fc191812500ce 0x10541a9800307b2 0x1c00980050002)) (q (w 0x540f2801a802b 0x141a980030002 0x420a800c8007 0x4c0018107000a) (w 0x12c39b400d800e 0x107c0258730802b 0x1c20a816d002a 0x42fa80030026)))) (q (q (q (w 0x1cc2001c00d000a 0xefa002c737083e 0x13342be40078702 0x9ac2e5400d824a) (w 0x17d4002401384de 0x5621083ec800b 0x6e092858d0b41 0x6c00480ab0b41)) (q (w 0x7c42b1401b882a 0x96c0b3815710e2 0x7612181d904ba 0x4a008c3550021) (w 0x4e092813b007e 0x114a012c4150001 0x9e207840b031a 0x52014c0031265))) (q (q (w 0x561a8833910ae 0x22aa015c1a70415 0x382017c399061e 0xc9c28d40218042) (w 0xce13e83c90572 0x1bb201bc44d1129 0x238c28a40398006 0x19a401581b4807b)) (q (w 0xfe02187c28057 0x74a020c0f505e1 0x11608683f102ea 0x43c02b80231251) (w 0x9ac1638026808f 0x6e41ec84cd008e 0x11e41088156804f 0x8c13f804503a6))))))))) (q (q (q (q (q (q (w 0x43c02b83f307e2 0x1334205806b04d6 0xa52011c1b907b2 0x123c2bb809f0d02) (w 0x213c01386a909ce 0x24cc01181b907b2 0x8e0dc83d9008e 0x8a013c0ab04d5)) (q (w 0x8c21f877f004a 0xa2401740238006 0xbe0218032804b 0x167a00dc01b0db9) (w 0x11fc09286390b1a 0xce00d8431082a 0x1b8c00480ab0b5d 0xce00d84250066))) (q (q (w 0x2400981050b3d 0x6c21884150c72 0x2401386e88013 0x794019801b086e) (w 0x18642c686248013 0xd8c0258415024a 0x1d9420c87588037 0x12f400481e50036)) (q (w 0xa2004c0010006 0x79400480390156 0x2400187048013 0x9ac01080128013) (w 0xd8c172800f056e 0x12f420a80e70096 0xf64006400f8c5e 0x12f420a8005001b)))) (q (q (q (w 0xbc30c4005801e 0x3c002804b06c6 0x105400184bd0012 0x10e43bd40058002) (w 0x107c3b240098da6 0x10dc3bd400f8ef6 0x3643ac40138e76 0x2d42f080370c0a)) (q (w 0x1dec3b8842111ea 0x861b087ec8037 0x5c00dc47d0035 0x1cec0c7877b0f06) (w 0x1b4c00c87650576 0x5c00d8764804f 0x1b4c39d83650602 0x9c29d87830ef6))) (q (q (w 0x24ba00bc6d30042 0x6e00e85550252 0x1a7200bc04d002d 0x1d2c18d83550d06) (w 0x8dc34e401d802e 0x1cec34487588043 0x9e3bd8421082e 0x98c18280cb052d)) (q (w 0x6f43c987eb0b96 0x1cea014c125097e 0x1d640b4842d0096 0x62404880a7047a) (w 0x9c3b281250052 0x131c20a877b028e 0x5c002877e804f 0x49401f80ac800b))))) (q (q (q (q (w 0x18c400780130012 0x63bf8001082a 0x1a243ac842f0ef5 0x3e21d877a8013) (w 0x400780090e75 0xc6c0fe40098da6 0x6e4049801a801f 0x4e26389090fea)) (q (w 0x196c1be810b10c9 0x374071867d0d3a 0x143a5834f0192 0xf438881ae802f) (w 0x90c12e825b02ce 0x1e3c3af83468037 0xac33e88650b9e 0x4c37680170036))) (q (q (w 0x131c002874b069e 0x1c143db877b0002 0xb0c19640138002 0x2fc0f982550592) (w 0xd9c39d80bb06ee 0xec029802b013a 0x19f406180810cb6 0x1a743c782830bd6)) (q (w 0x41a78933068e 0x1dec3c185270736 0x1a7200dc0050e96 0x125c33e837d12ee) (w 0x1d2c1a780390372 0x5c00d4029800a 0x4c3c185270052 0x1c14002874b0ef6)))) (q (q (q (w 0x179406a80408027 0x7c1a3869d0172 0x20c42989330126 0xd3c1bb837d0cfa) (w 0x5e00980050e96 0x6e36981e30025 0x43c785eb0039 0x4c125894d0ef6)) (q (w 0xd3c47a80050e96 0x24ca00ec0050e96 0x196c1b380db1226 0x19f42f586830642) (w 0x25b41a3837d0f1e 0x1cec34e839d01aa 0x92c4a6834f003a 0x4c3bd80050e96))) (q (q (w 0x8d4245401f8002 0x2c473861100de 0xd407a87d10ae2 0xde41bd83170062) (w 0x1c01285f70bda 0x354341800f1082 0xd3c3928771073a 0x674125894d0012)) (q (w 0x8c3ac80130da6 0x1d2c18d80390eca 0x1a74003c77b000a 0x8c222873b0652) (w 0x6c01c801f0eca 0x8400b40098002 0x11143ac873b001e 0x25343bd834f0046)))))) (q (q (q (w 0xe43fa874b0736 0x92c00485050a92 0x2e00080050026 0x1d9400883670e75) (w 0x1dec00087f50016 0x2428285490e96 0x6c00280130496 0x428281de8013)) (q (w 0x2400980050496 0x8c19480068017 0x1d9400d80390d3a 0x1e005829b003a) (w 0x1cec00080090b69 0x2d400c4007800e 0x1c0008771069e 0x52004c0050e96))) (q (q (w 0x134c33e832906fa 0x443c184c3048a 0x1cec18d802d0e0a 0x1dc41a780b5026a) (w 0x143a580070002 0x2c00487648017 0x1d9440d87588013 0x4d439d8421085a)) (q (w 0x1c01380008017 0x1d940068758801f 0x105439d8421085a 0x130c3fb8009000e) (w 0x2c002800f0a92 0x1dec00080070012 0x6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h58 h59 h62 h75 h76 h81 h91 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1511,(R Z2619 u59 59),Z3786⟩,⟨(R u76 Z496 76),(R Z1760 u106 106),Z2814,(R Z3961 u79 79)⟩,⟨Z921,(R u101 Z1988 101),(R Z3209 u122 122),(R Z4075 u120 120)⟩,⟨Z1154,(R Z2353 u62 62),Z3521,Z4166⟩⟩,⟨⟨(R u65 Z69 65),Z1543,Z2653,Z3858⟩,⟨Z619,Z1824,Z2878,Z3981⟩,⟨(R u91 Z967 91),Z2031,Z3269,Z4097⟩,⟨Z1205,(R u43 Z2394 43),Z3613,Z1205⟩⟩,⟨⟨(R u76 Z182 76),(R u91 Z1584 91),Z2676,Z3885⟩,⟨(R Z745 u11 11),(R u101 Z1890 101),(R (R u121 Z2945 121) u122 122),Z4021⟩,⟨(R u21 Z1045 21),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3302,Z4134⟩,⟨(R u28 Z1291 28),Z2461,Z3661,(R u28 Z1291 28)⟩⟩,⟨⟨Z309,Z1659,(R u101 (R u85 Z2742 85) 101),Z3941⟩,⟨Z817,(R u101 Z1937 101),(R u57 Z3117 57),Z4042⟩,⟨(R u21 Z1085 21),Z2266,Z3357,(R Z4150 u120 120)⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z2562 u58 58),Z3721,(R (R u91 Z1389 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1527,Z2636,Z3810⟩,⟨(R (R Z510 u73 73) u106 106),(R u43 Z1770 43),Z2829,(R Z3967 u79 79)⟩,⟨Z925,(R u101 Z1998 101),(R Z3232 u59 59),Z4079⟩,⟨(R u85 Z1166 85),Z2371,Z3536,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1547,Z2657,Z3862⟩,⟨Z654,Z1843,Z2884,Z3993⟩,⟨(R (R Z985 u67 67) u81 81),Z2052,Z3273,Z4101⟩,⟨Z1219,(R u43 Z2401 43),Z3618,Z1219⟩⟩,⟨⟨Z186,(R u91 Z1597 91),Z2683,Z3900⟩,⟨Z777,(R u101 Z1895 101),(R u121 Z3036 121),Z4027⟩,⟨(R u21 Z1057 21),(R (R u43 (R (R Z2194 u11 11) u41 41) 43) u59 59),(R Z3314 u120 120),Z4138⟩,⟨(R Z1313 u58 58),Z2471,Z3670,(R Z1313 u58 58)⟩⟩,⟨⟨Z401,(R u101 (R u65 Z1692 65) 101),Z2765,Z3947⟩,⟨(R Z827 u79 79),Z1958,(R u121 Z3137 121),(R Z4046 u120 120)⟩,⟨(R u85 Z1105 85),(R (R Z2270 u106 106) u107 107),Z3449,(R Z4154 u120 120)⟩,⟨(R u28 Z1412 28),Z2580,Z3756,(R u28 Z1412 28)⟩⟩⟩,⟨⟨⟨Z35,Z1533,Z2645,Z3824⟩,⟨(R u76 (R u75 Z596 75) 76),(R u43 Z1785 43),Z2851,(R Z3973 u79 79)⟩,⟨(R Z930 u81 81),Z2017,(R Z3237 u59 59),Z4087⟩,⟨(R u85 Z1170 85),Z2382,Z3563,(R u85 Z1170 85)⟩⟩,⟨⟨Z151,Z1553,Z2661,Z3868⟩,⟨Z681,Z1866,(R u57 Z2927 57),Z4006⟩,⟨(R u28 Z997 28),(R (R (R Z2112 u73 73) u106 106) u107 107),Z3283,Z4107⟩,⟨Z1235,(R (R Z2434 u79 79) u107 107),Z3637,Z1235⟩⟩,⟨⟨Z262,Z1640,Z2693,Z3909⟩,⟨Z785,(R u101 (R Z1904 u69 69) 101),(R (R Z3073 u58 58) u59 59),Z4031⟩,⟨(R u85 Z1064 85),(R u43 (R u42 Z2225 42) 43),Z3321,Z4142⟩,⟨(R (R Z1338 u92 92) u122 122),Z2486,Z3708,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z1712,Z2796,Z3953⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1969 37),Z3187,Z4065⟩,⟨(R u85 Z1109 85),(R u37 Z2285 37),Z3464,(R Z4158 u62 62)⟩,⟨(R u85 Z1478 85),(R Z2589 u122 122),Z3761,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1539,Z2649,Z3832⟩,⟨(R u76 Z604 76),(R (R Z1817 u67 67) u107 107),Z2862,(R (R Z3977 u79 79) u120 120)⟩,⟨Z936,Z2025,Z3261,Z4092⟩,⟨Z1197,(R u43 Z2387 43),Z3570,Z1197⟩⟩,⟨⟨(R Z162 u12 12),Z1569,Z2665,Z3881⟩,⟨Z719,Z1870,(R u121 Z2938 121),Z4015⟩,⟨(R Z1037 u92 92),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3294,Z4111⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2457,Z3653,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z291,(R Z1654 u92 92),(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨Z797,(R u37 Z1911 37),(R (R Z3101 u92 92) u122 122),Z4036⟩,⟨Z1076,(R u43 Z2231 43),Z3331,(R Z4146 u62 62)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R u121 Z2516 121),Z3715,(R u91 (R u75 Z1381 75) 91)⟩⟩,⟨⟨(R u42 Z466 42),(R u42 Z1729 42),(R Z2803 u120 120),(R Z3957 u120 120)⟩,⟨Z901,Z1983,Z3204,Z4071⟩,⟨Z1129,(R u42 Z2330 42),Z3501,(R Z4162 u120 120)⟩,⟨Z1496,Z2594,Z3775,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1512,Z2626,Z3787⟩,⟨(R u76 Z497 76),(R Z1762 u106 106),Z2815,(R Z3963 u79 79)⟩,⟨Z922,(R u101 Z1995 101),(R Z3210 u122 122),Z4076⟩,⟨(R u85 Z1156 85),Z2358,Z3524,(R Z4167 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),Z1544,Z2654,Z3859⟩,⟨Z621,Z1830,Z2880,Z3983⟩,⟨Z969,Z2034,Z3270,Z4098⟩,⟨Z1213,(R u43 Z2395 43),Z3614,Z1213⟩⟩,⟨⟨Z183,(R u91 Z1586 91),Z2677,Z3886⟩,⟨(R Z746 u11 11),(R u101 Z1891 101),(R u121 Z3026 121),Z4022⟩,⟨(R u21 Z1048 21),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3303,Z4135⟩,⟨Z1296,Z2462,Z3663,Z1296⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),Z3943⟩,⟨(R u76 Z820 76),(R u101 Z1939 101),(R u57 Z3118 57),Z4043⟩,⟨Z1102,(R u76 Z2267 76),Z3392,Z4151⟩,⟨(R u28 Z1405 28),(R Z2563 u58 58),Z3722,(R u28 Z1405 28)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1529,Z2641,Z3816⟩,⟨(R u76 (R u75 Z592 75) 76),(R u43 Z1773 43),Z2832,(R Z3968 u79 79)⟩,⟨Z926,(R u101 Z2000 101),(R Z3233 u59 59),Z4080⟩,⟨(R u85 Z1167 85),Z2375,Z3546,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1548,Z2658,Z3863⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1844,Z2885,Z3999⟩,⟨Z989,Z2055,Z3274,Z4102⟩,⟨Z1222,Z2411,Z3619,Z1222⟩⟩,⟨⟨(R u76 Z187 76),Z1606,Z2687,Z3901⟩,⟨Z779,(R u101 Z1896 101),(R u121 (R u91 Z3038 91) 121),Z4028⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),(R Z3315 u120 120),(R Z4139 u62 62)⟩,⟨Z1331,Z2482,Z3680,Z1331⟩⟩,⟨⟨Z402,(R u101 (R u65 Z1698 65) 101),Z2766,Z3948⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),(R u121 Z3138 121),Z4047⟩,⟨(R u85 Z1106 85),Z2276,Z3454,(R Z4155 u120 120)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z2583,Z3758,(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1536,Z2646,Z3826⟩,⟨(R u76 (R u75 Z598 75) 76),Z1788,(R Z2854 u120 120),(R Z3974 u79 79)⟩,⟨(R Z931 u81 81),Z2019,Z3258,Z4088⟩,⟨Z1182,(R u43 Z2383 43),Z3564,Z1182⟩⟩,⟨⟨Z154,Z1557,Z2662,Z3871⟩,⟨Z684,Z1867,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z4009 u120 120)⟩,⟨(R u28 Z1003 28),(R u42 Z2128 42),Z3284,Z4108⟩,⟨(R u57 Z1242 57),Z2435,Z3647,(R u57 Z1242 57)⟩⟩,⟨⟨Z284,Z1641,(R Z2695 u120 120),Z3910⟩,⟨Z786,(R u37 Z1906 37),Z3095,(R Z4032 u62 62)⟩,⟨(R u85 Z1066 85),(R u43 (R u42 Z2226 42) 43),Z3322,Z4143⟩,⟨(R Z1339 u122 122),Z2487,Z3710,(R Z1339 u122 122)⟩⟩,⟨⟨(R (R Z429 u11 11) u41 41),(R u42 Z1723 42),Z2797,Z3954⟩,⟨Z883,(R u37 Z1970 37),Z3188,Z4066⟩,⟨(R u85 Z1110 85),(R u101 Z2304 101),Z3467,(R Z4159 u62 62)⟩,⟨(R u85 Z1481 85),(R Z2591 u122 122),Z3762,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1540,Z2650,Z3833⟩,⟨(R u76 Z606 76),Z1818,Z2865,(R Z3978 u79 79)⟩,⟨Z946,Z2028,Z3262,Z4094⟩,⟨Z1199,(R u43 Z2388 43),Z3582,Z1199⟩⟩,⟨⟨(R u76 Z178 76),Z1573,Z2666,Z3882⟩,⟨Z720,(R u37 Z1880 37),(R u121 Z2939 121),Z4017⟩,⟨(R Z1039 u92 92),(R u42 (R Z2139 u41 41) 42),Z3296,(R Z4112 u62 62)⟩,⟨(R u121 Z1268 121),Z2458,Z3654,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z297 u69 69),(R Z1655 u92 92),(R u37 (R u21 Z2719 21) 37),(R Z3916 u62 62)⟩,⟨(R u76 Z814 76),(R u37 Z1913 37),(R (R Z3102 u92 92) u122 122),Z4037⟩,⟨(R u21 Z1077 21),(R u42 Z2234 42),Z3339,Z4147⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z2537 u81 81),Z3716,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨(R u42 Z469 42),Z1735,Z2806,Z3958⟩,⟨Z903,(R u101 Z1985 101),(R Z3205 u122 122),Z4072⟩,⟨(R u21 Z1133 21),(R u42 Z2340 42),Z3503,(R (R Z4163 u62 62) u120 120)⟩,⟨Z1500,(R Z2615 u59 59),Z3776,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1514,Z2627,Z3789⟩,⟨(R u76 Z499 76),(R Z1763 u106 106),Z2823,(R Z3964 u79 79)⟩,⟨Z923,(R u101 Z1996 101),Z3211,(R Z4077 u62 62)⟩,⟨(R u85 Z1157 85),Z2365,Z3525,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1545,Z2655,Z3860⟩,⟨Z622,Z1839,Z2881,Z3987⟩,⟨(R u91 Z971 91),Z2042,Z3271,(R Z4099 u62 62)⟩,⟨Z1214,(R u43 Z2399 43),Z3615,Z1214⟩⟩,⟨⟨(R u76 Z184 76),Z1588,Z2681,Z3896⟩,⟨(R Z747 u11 11),(R u101 Z1892 101),(R u121 Z3027 121),Z4025⟩,⟨(R u21 Z1052 21),(R u43 (R (R Z2192 u11 11) u41 41) 43),Z3306,Z4136⟩,⟨(R u28 Z1300 28),Z2465,Z3665,(R u28 Z1300 28)⟩⟩,⟨⟨Z379,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z3944⟩,⟨(R u76 Z821 76),(R u101 Z1941 101),(R Z3129 u62 62),Z4044⟩,⟨(R u85 Z1103 85),(R u76 Z2268 76),Z3399,(R Z4152 u62 62)⟩,⟨(R u28 Z1407 28),(R Z2565 u58 58),Z3724,(R u28 Z1407 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1530,Z2642,Z3820⟩,⟨(R u76 (R u75 Z593 75) 76),(R u43 Z1774 43),Z2849,(R Z3969 u79 79)⟩,⟨Z927,Z2011,(R Z3234 u59 59),Z4085⟩,⟨(R u85 Z1168 85),(R Z2376 u106 106),Z3559,(R u85 Z1168 85)⟩⟩,⟨⟨Z141,Z1550,Z2659,Z3864⟩,⟨Z671,Z1850,(R u57 Z2923 57),Z4001⟩,⟨Z992,(R Z2058 u120 120),Z3281,Z4105⟩,⟨Z1225,Z2416,Z3620,Z1225⟩⟩,⟨⟨Z247,Z1630,Z2688,Z3903⟩,⟨Z780,(R u101 Z1898 101),(R u121 (R u91 Z3040 91) 121),Z4029⟩,⟨(R u85 Z1060 85),Z2223,Z3317,Z4140⟩,⟨(R (R Z1336 u92 92) u122 122),Z2484,Z3690,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z405,(R u101 (R u65 Z1703 65) 101),(R Z2777 u62 62),Z3949⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),(R u121 Z3144 121),(R Z4048 u62 62)⟩,⟨(R u85 Z1107 85),(R u37 Z2278 37),Z3460,Z4156⟩,⟨(R u21 Z1449 21),Z2586,Z3759,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1537,Z2647,Z3829⟩,⟨(R u76 (R u75 Z600 75) 76),Z1797,(R Z2855 u120 120),(R Z3975 u79 79)⟩,⟨(R Z932 u81 81),Z2020,Z3259,Z4089⟩,⟨Z1191,Z2385,Z3568,Z1191⟩⟩,⟨⟨Z157,Z1561,Z2663,Z3875⟩,⟨Z687,Z1868,(R u121 Z2935 121),Z4011⟩,⟨Z1019,(R u42 Z2132 42),Z3291,Z4109⟩,⟨(R u57 Z1245 57),Z2450,Z3651,(R u57 Z1245 57)⟩⟩,⟨⟨Z286,Z1647,(R Z2696 u120 120),Z3911⟩,⟨Z787,(R u37 Z1907 37),(R Z3099 u122 122),Z4033⟩,⟨(R u85 Z1068 85),(R u43 Z2228 43),Z3327,(R Z4144 u120 120)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2488,Z3712,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z459,(R u42 Z1726 42),(R Z2801 u120 120),Z3955⟩,⟨Z894,(R u37 Z1971 37),Z3198,Z4067⟩,⟨(R u85 Z1111 85),(R u101 Z2320 101),Z3493,Z4160⟩,⟨(R u85 Z1482 85),(R Z2592 u122 122),Z3763,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1541,Z2651,Z3835⟩,⟨(R (R u76 Z617 76) u92 92),Z1819,Z2869,(R (R Z3979 u62 62) u79 79)⟩,⟨Z955,Z2029,Z3263,(R Z4095 u120 120)⟩,⟨Z1200,(R u43 Z2389 43),Z3602,Z1200⟩⟩,⟨⟨Z180,(R u91 Z1580 91),Z2667,Z3883⟩,⟨Z721,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z4019⟩,⟨(R Z1040 u92 92),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3297,Z4113⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2459,Z3656,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z305,(R Z1657 u92 92),(R u37 (R u21 Z2720 21) 37),Z3917⟩,⟨(R u76 Z815 76),(R u101 Z1932 101),(R (R Z3104 u92 92) u122 122),Z4038⟩,⟨(R u21 Z1080 21),(R u42 Z2235 42),Z3341,Z4148⟩,⟨(R u91 (R u75 Z1386 75) 91),Z2541,Z3718,(R u91 (R u75 Z1386 75) 91)⟩⟩,⟨⟨(R u42 Z478 42),Z1754,Z2811,(R Z3959 u62 62)⟩,⟨Z904,(R u101 Z1986 101),(R Z3206 u122 122),Z4073⟩,⟨(R u21 Z1140 21),(R u42 Z2342 42),Z3505,(R Z4164 u120 120)⟩,⟨Z1501,(R Z2616 u59 59),Z3780,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1524 u62 62),Z2630,Z3791⟩,⟨Z502,Z1765,Z2824,(R Z3966 u79 79)⟩,⟨Z924,(R u101 Z1997 101),Z3220,Z4078⟩,⟨(R u85 Z1159 85),Z2369,Z3528,(R u85 Z1159 85)⟩⟩,⟨⟨Z87,Z1546,Z2656,Z3861⟩,⟨(R Z643 u5 5),Z1842,Z2882,Z3990⟩,⟨(R u91 Z980 91),Z2048,Z3272,(R Z4100 u62 62)⟩,⟨Z1216,(R u43 Z2400 43),Z3617,Z1216⟩⟩,⟨⟨(R u76 Z185 76),(R u91 Z1592 91),Z2682,Z3898⟩,⟨(R Z749 u11 11),(R u101 Z1894 101),(R u121 (R u91 Z3029 91) 121),Z4026⟩,⟨(R u21 Z1053 21),(R (R u43 (R (R Z2193 u11 11) u41 41) 43) u59 59),Z3309,(R Z4137 u120 120)⟩,⟨(R u28 Z1302 28),Z2470,Z3668,(R u28 Z1302 28)⟩⟩,⟨⟨Z400,(R u37 (R u1 Z1678 1) 37),Z2753,Z3946⟩,⟨(R u76 Z822 76),Z1957,(R u121 Z3132 121),Z4045⟩,⟨(R u85 Z1104 85),(R u76 Z2269 76),Z3401,Z4153⟩,⟨(R u28 Z1409 28),(R Z2567 u58 58),Z3742,(R u28 Z1409 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z1532,Z2644,Z3823⟩,⟨(R u76 (R u75 Z595 75) 76),(R u43 Z1782 43),Z2850,(R Z3972 u79 79)⟩,⟨Z929,Z2016,(R Z3236 u59 59),Z4086⟩,⟨(R u85 Z1169 85),(R Z2377 u106 106),Z3560,(R u85 Z1169 85)⟩⟩,⟨⟨Z148,Z1551,Z2660,Z3866⟩,⟨Z678,Z1853,(R u57 Z2925 57),Z4003⟩,⟨Z995,(R Z2061 u120 120),Z3282,Z4106⟩,⟨(R Z1231 u120 120),(R (R Z2430 u79 79) u107 107),Z3635,(R Z1231 u120 120)⟩⟩,⟨⟨Z261,Z1634,Z2689,Z3906⟩,⟨Z781,(R u101 Z1901 101),Z3052,(R Z4030 u120 120)⟩,⟨(R u85 Z1062 85),(R u43 (R u42 Z2224 42) 43),Z3318,Z4141⟩,⟨(R (R Z1337 u92 92) u122 122),Z2485,Z3707,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z411 1),(R u101 (R u65 Z1704 65) 101),(R Z2778 u62 62),Z3952⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1962 37),Z3155,Z4049⟩,⟨(R u85 Z1108 85),(R u37 Z2284 37),Z3463,Z4157⟩,⟨(R u85 Z1475 85),(R Z2588 u122 122),Z3760,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1538,Z2648,Z3830⟩,⟨(R u76 Z602 76),(R (R Z1813 u67 67) u107 107),(R Z2856 u120 120),(R Z3976 u79 79)⟩,⟨(R Z934 u81 81),Z2022,Z3260,Z4090⟩,⟨Z1196,Z2386,Z3569,Z1196⟩⟩,⟨⟨Z160,Z1563,Z2664,Z3880⟩,⟨Z697,Z1869,(R u121 Z2936 121),(R Z4013 u62 62)⟩,⟨(R Z1036 u92 92),(R u42 Z2135 42),Z3293,(R Z4110 u120 120)⟩,⟨(R Z1256 u27 27),Z2456,Z3652,(R Z1256 u27 27)⟩⟩,⟨⟨Z287,(R Z1653 u92 92),(R u37 (R u21 Z2710 21) 37),(R Z3914 u120 120)⟩,⟨Z793,(R u37 Z1910 37),(R (R Z3100 u92 92) u122 122),Z4035⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u43 Z2229 43),Z3328,Z4145⟩,⟨(R u91 (R u75 Z1379 75) 91),(R u57 Z2490 57),Z3713,(R u91 (R u75 Z1379 75) 91)⟩⟩,⟨⟨Z465,(R u42 Z1727 42),(R Z2802 u120 120),Z3956⟩,⟨Z898,(R u37 Z1972 37),Z3199,Z4070⟩,⟨(R u85 Z1112 85),Z2329,Z3500,Z4161⟩,⟨(R u85 Z1493 85),(R Z2593 u122 122),Z3764,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1542,Z2652,Z3854⟩,⟨Z618,Z1821,Z2875,(R Z3980 u79 79)⟩,⟨(R Z957 u27 27),Z2030,Z3264,(R Z4096 u120 120)⟩,⟨Z1202,Z2392,Z3604,Z1202⟩⟩,⟨⟨(R u76 Z181 76),Z1583,Z2675,Z3884⟩,⟨Z723,(R u101 Z1889 101),(R u121 Z2943 121),Z4020⟩,⟨(R Z1041 u92 92),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3300,Z4133⟩,⟨Z1288,Z2460,Z3658,Z1288⟩⟩,⟨⟨Z308,(R Z1658 u92 92),(R u101 (R u85 Z2736 85) 101),(R Z3940 u79 79)⟩,⟨(R u76 Z816 76),(R u101 Z1934 101),Z3105,Z4041⟩,⟨(R u21 Z1081 21),(R u42 Z2237 42),Z3351,Z4149⟩,⟨(R u91 (R u75 Z1387 75) 91),Z2547,Z3719,(R u91 (R u75 Z1387 75) 91)⟩⟩,⟨⟨(R u42 Z479 42),Z1757,Z2813,Z3960⟩,⟨Z920,(R u101 Z1987 101),(R Z3207 u122 122),Z4074⟩,⟨(R u21 Z1145 21),(R u42 Z2347 42),Z3519,(R Z4165 u62 62)⟩,⟨Z1503,(R Z2618 u59 59),Z3784,Z1503⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
