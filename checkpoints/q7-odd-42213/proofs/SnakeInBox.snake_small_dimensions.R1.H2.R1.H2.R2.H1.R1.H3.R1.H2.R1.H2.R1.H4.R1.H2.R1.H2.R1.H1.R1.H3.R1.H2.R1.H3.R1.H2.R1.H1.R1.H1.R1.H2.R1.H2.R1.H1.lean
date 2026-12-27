import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1323661 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 132503030833297) (lf 141302345474257) (lf 1376296)) (node (lf 7674638256168252850312) (lf 11806208975238779502624) (lf 13577312605488242360368) (lf 7674638256168252850312)) (node (lf 1302559) (lf 8707854109071898083468) (lf 3293443) (lf 1302559)) (node (lf 26940786663461) (lf 122060220711062) (lf 3391829) (lf 26940786663461))) (node (node (lf 2617434119) (lf 12416524441) (lf 15973810374) (lf 2617434119)) (node (lf 1677910035) (lf 630853) (lf 811091) (lf 1677910035)) (node (lf 53328528793625) (lf 53331750395977) (lf 3473689) (lf 53328528793625)) (node (lf 1532079) (lf 14967070875) (lf 3440993) (lf 1532079))) (node (node (lf 22541666230281) (lf 106115557073053) (lf 16175145161) (lf 22541666230281)) (node (lf 118208171532435) (lf 1646665) (lf 25502367852) (lf 118208171532435)) (node (lf 123705863954589) (lf 123709085556881) (lf 3162411) (lf 123705863954589)) (node (lf 7449485359) (lf 69825364451415) (lf 3408241) (lf 7449485359))) (node (node (lf 110512261243017) (lf 106115691405471) (lf 1648379043718479918) (lf 110512261243017)) (node (lf 6789122479188201341064) (lf 745551) (lf 140203706269886) (lf 6789122479188201341064)) (node (lf 8265006124671624741008) (lf 22817685524) (lf 3522881) (lf 8265006124671624741008)) (node (lf 35737416605737) (lf 122610245099679) (lf 3539325) (lf 35737416605737)))) (node (node (node (lf 1089541) (lf 132504104607889) (lf 9445746397716005126304) (lf 1753174)) (node (lf 10403111059) (lf 106115691389105) (lf 141303419117745) (lf 10403111059)) (node (lf 88521357615255) (lf 7449731087) (lf 3449251) (lf 88521357615255)) (node (lf 10920940892388331913224) (lf 14564384969) (lf 3539285) (lf 10920940892388331913224))) (node (node (lf 11208302727) (lf 12819341499) (lf 15973531814) (lf 11208302727)) (node (lf 47830836387863) (lf 1630279) (lf 1040503) (lf 47830836387863)) (node (lf 18143888220177) (lf 62128917192777) (lf 3293467) (lf 18143888220177)) (node (lf 7315267629) (lf 123160135155916) (lf 3539297) (lf 7315267629))) (node (node (lf 79791760605864921497911300) (lf 4362592315) (lf 1941613) (lf 79791760605864921497911300)) (node (lf 963857191810515078) (lf 12101532530700077023300) (lf 25502253116) (lf 963857191810515078)) (node (lf 106113677910161) (lf 132505178546321) (lf 3326251) (lf 106113677910161)) (node (lf 7449600047) (lf 69825364418591) (lf 3506545) (lf 7449600047))) (node (node (lf 112710479126669) (lf 140200686117023) (lf 140203907735759) (lf 112710479126669)) (node (lf 7969822190145161560200) (lf 1794255) (lf 141304358904033) (lf 7969822190145161560200)) (node (lf 1315075283132653572) (lf 1761367) (lf 3342663) (lf 1315075283132653572)) (node (lf 62126769446953) (lf 140202699579551) (lf 3441023) (lf 62126769446953)))) (node (node (node (lf 9463472261) (lf 4228177943) (lf 7315431461) (lf 117660629778496)) (node (lf 1677893651) (lf 9445602264933595480224) (lf 9445818464106941382832) (lf 1677893651)) (node (lf 8191210140627843104910) (lf 14966972615) (lf 3358983) (lf 8191210140627843104910)) (node (lf 101716705222793) (lf 123709622395033) (lf 3473751) (lf 101716705222793))) (node (node (lf 13355901063) (lf 35738222026781) (lf 7047028777) (lf 13355901063)) (node (lf 5838659603) (lf 1468220762757849094) (lf 17248755897) (lf 5838659603)) (node (lf 53330676293661) (lf 123709085573321) (lf 3211559) (lf 53330676293661)) (node (lf 15906250925) (lf 53332690034775) (lf 3457381) (lf 15906250925))) (node (node (lf 84122371432581) (lf 8523358271) (lf 893005) (lf 84122371432581)) (node (lf 10330320810210796666888) (lf 12101532530700077023240) (lf 14093884496544902529086) (lf 10330320810210796666888)) (node (lf 106113677893785) (lf 8855378520966094717072) (lf 3424567) (lf 106113677893785)) (node (lf 12819226791) (lf 123710025195679) (lf 3187075) (lf 12819226791))) (node (node (lf 113810124972175) (lf 1144019871287689390) (lf 1144046262788145326) (lf 113810124972175)) (node (lf 981886983952621714) (lf 12249124497688531337228) (lf 17248952513) (lf 981886983952621714)) (node (lf 3154452519) (lf 12618104422856248672278) (lf 3457353) (lf 3154452519)) (node (lf 106114751783081) (lf 193520556818512) (lf 1179664) (lf 106114751783081)))) (node (node (node (lf 11074183301) (lf 1396180759026647062) (lf 1603340847951675428) (lf 11074183301)) (node (lf 10182728842672787832836) (lf 5167980613) (lf 974899) (lf 10182728842672787832836)) (node (lf 35736342749213) (lf 1712209) (lf 3178773) (lf 35736342749213)) (node (lf 8560118009301034107016) (lf 1794139) (lf 3211615) (lf 8560118009301034107016))) (node (node (lf 40133852209159) (lf 4362575901) (lf 16175145129) (lf 40133852209159)) (node (lf 118207768879251) (lf 13490512007) (lf 1007707) (lf 118207768879251)) (node (lf 53330676293649) (lf 123709085556937) (lf 3424553) (lf 53330676293649)) (node (lf 8707709976289488437388) (lf 69825498701911) (lf 3211631) (lf 8707709976289488437388))) (node (node (lf 110512261111941) (lf 8523341883) (lf 15906472108) (lf 110512261111941)) (node (lf 1261025489527668744) (lf 8560262142083443769540) (lf 140754603065566) (lf 1261025489527668744)) (node (lf 123708011454621) (lf 679955) (lf 3375425) (lf 123708011454621)) (node (lf 1450033) (lf 140202833862863) (lf 3416479) (lf 1450033))) (node (node (lf 114908697059465) (lf 35738356260897) (lf 13577312605488510992464) (lf 114908697059465)) (node (lf 6936696433977169445004) (lf 14027432077) (lf 3162371) (lf 6936696433977169445004)) (node (lf 11745435815) (lf 122609976533143) (lf 3293515) (lf 11745435815)) (node (lf 106114751766697) (lf 1585320401457250336) (lf 1277980) (lf 106114751766697))))) (node (node (node (node (lf 1106053) (lf 106114751733905) (lf 123709890896033) (lf 117659019165736)) (node (lf 7674638256168252833928) (lf 1441187619047604256) (lf 13577312604388730732592) (lf 7674638256168252833928)) (node (lf 86441664369572614550798358) (lf 6376005711) (lf 3326211) (lf 86441664369572614550798358)) (node (lf 10920940892388331929636) (lf 123709622509769) (lf 3424597) (lf 10920940892388331929636))) (node (node (lf 4764917767) (lf 105565532782744) (lf 15973810342) (lf 4764917767)) (node (lf 47830433718291) (lf 112713432342661) (lf 811059) (lf 47830433718291)) (node (lf 35736342749201) (lf 44535388905489) (lf 3490073) (lf 35736342749201)) (node (lf 12483674284) (lf 122060556427418) (lf 3473761) (lf 12483674284))) (node (node (lf 40133852274697) (lf 105565801365676) (lf 16175145129) (lf 40133852274697)) (node (lf 118208171532423) (lf 44535120453641) (lf 208915397443644) (lf 118208171532423)) (node (lf 88521357598865) (lf 132505178579089) (lf 3195179) (lf 88521357598865)) (node (lf 4228243495) (lf 52232909938719) (lf 3441009) (lf 4228243495))) (node (node (lf 9887652997286160605188) (lf 140200686117051) (lf 17114734831) (lf 9887652997286160605188)) (node (lf 7969714099905612644488) (lf 181425459019852) (lf 17249067249) (lf 7969714099905612644488)) (node (lf 1351717) (lf 186922480205844) (lf 3547567) (lf 1351717)) (node (lf 35737416605713) (lf 140202699612319) (lf 3359103) (lf 35737416605713)))) (node (node (node (lf 1409359877) (lf 8855234388183685070992) (lf 9445746397715736690848) (lf 1835104)) (node (lf 84672462880915) (lf 106115691389089) (lf 9445818464107210014928) (lf 84672462880915)) (node (lf 105014032031887) (lf 14027448519) (lf 3482023) (lf 105014032031887)) (node (lf 97318121824421) (lf 119311441666201) (lf 3359063) (lf 97318121824421))) (node (node (lf 13355786375) (lf 12685107355) (lf 1908841) (lf 13355786375)) (node (lf 1677910023) (lf 47834058006599) (lf 974935) (lf 1677910023)) (node (lf 35736342732825) (lf 53331750363153) (lf 3522847) (lf 35736342732825)) (node (lf 4094009381) (lf 123160135155868) (lf 3375461) (lf 4094009381))) (node (node (lf 110510650499207) (lf 69823350956091) (lf 925805) (lf 110510650499207)) (node (lf 1253401) (lf 12101424440460528091144) (lf 2089087) (lf 1253401)) (node (lf 123705863954577) (lf 132506252353681) (lf 3244337) (lf 123705863954577)) (node (lf 7449468943) (lf 105785658228184424664121374) (lf 3539313) (lf 7449468943))) (node (node (lf 112710479093893) (lf 140200551866527) (lf 132507191861423) (lf 112710479093893)) (node (lf 10404369013426366930962) (lf 14631420108) (lf 141304358904001) (lf 10404369013426366930962)) (node (lf 11275640964) (lf 52232641372183) (lf 3375433) (lf 11275640964)) (node (lf 62125695639569) (lf 9371954918371161129118) (lf 3506559) (lf 62125695639569)))) (node (node (node (lf 11074084997) (lf 1396149972701069334) (lf 1603340847951921220) (lf 117661166649416)) (node (lf 15944596496389) (lf 9445602264933327044768) (lf 9445818463007429755056) (lf 15944596496389)) (node (lf 8191210140627843072142) (lf 16040714439) (lf 3383707) (lf 8191210140627843072142)) (node (lf 8560118009301034123428) (lf 15101272217) (lf 3490135) (lf 8560118009301034123428))) (node (node (lf 13356032135) (lf 4362575931) (lf 62129453998121) (lf 13356032135)) (node (lf 5838725143) (lf 13893181639) (lf 15638143161) (lf 5838725143)) (node (lf 35736342700049) (lf 132506252353743) (lf 3309863) (lf 35736342700049)) (node (lf 12684992677) (lf 69825498701915) (lf 3506533) (lf 12684992677))) (node (node (lf 92918464454789) (lf 69823350956079) (lf 892973) (lf 92918464454789)) (node (lf 1261025489527685140) (lf 12101532530700077006856) (lf 14093884496544902398014) (lf 1261025489527685140)) (node (lf 123705863938201) (lf 8855446076609906966672) (lf 3506487) (lf 123705863938201)) (node (lf 11745419407) (lf 123710025162959) (lf 3219847) (lf 11745419407))) (node (node (lf 927837190414786694) (lf 1144019321196232862) (lf 1974385) (lf 927837190414786694)) (node (lf 1286173) (lf 14027432133) (lf 17248821441) (lf 1286173)) (node (lf 2751782919) (lf 12618104419007622332438) (lf 3490121) (lf 2751782919)) (node (lf 106114751783057) (lf 1585320401457250336) (lf 117657408552976) (lf 106114751783057)))) (node (node (node (lf 13221666949) (lf 1396180759831953430) (lf 16040927431) (lf 13221666949)) (node (lf 86321931657363) (lf 5167980613) (lf 1007715) (lf 86321931657363)) (node (lf 53328528793629) (lf 53331750412361) (lf 3375385) (lf 53328528793629)) (node (lf 385069) (lf 12765696389844703002650) (lf 3318163) (lf 385069))) (node (node (lf 40134925950983) (lf 4094009373) (lf 1908937) (lf 40134925950983)) (node (lf 87421443301511) (lf 14430101703) (lf 1007675) (lf 87421443301511)) (node (lf 88521357631641) (lf 132505178579145) (lf 3457321) (lf 88521357631641)) (node (lf 3288719399) (lf 53332690001951) (lf 3309935) (lf 3288719399))) (node (node (lf 92919001391241) (lf 4228243487) (lf 1957999) (lf 92919001391241)) (node (lf 101715631349911) (lf 8560262138234951729288) (lf 140754603065534) (lf 101715631349911)) (node (lf 123705863905425) (lf 6107619411) (lf 3408193) (lf 123705863905425)) (node (lf 35737416622121) (lf 123710025097375) (lf 3441021) (lf 35737416622121))) (node (node (lf 6493974569610265067656) (lf 35738221944865) (lf 13577312605488510992432) (lf 6493974569610265067656)) (node (lf 8117288054694580748428) (lf 14832738501) (lf 3187075) (lf 8117288054694580748428)) (node (lf 11342766215) (lf 122060287959238) (lf 3342667) (lf 11342766215)) (node (lf 97318390276241) (lf 193520556703776) (lf 123155772080156) (lf 97318390276241))))) (node (node (node (node (lf 1204357) (lf 132504104607913) (lf 9445746397716005191888) (lf 1572928)) (node (lf 1543675923) (lf 1441187618913386528) (lf 132507192074449) (lf 1543675923)) (node (lf 86441664369572614550798350) (lf 6375989319) (lf 3350935) (lf 86441664369572614550798350)) (node (lf 10920940888539839889416) (lf 15101272279) (lf 3473749) (lf 10920940888539839889416))) (node (node (lf 4765048839) (lf 1531963) (lf 15570878630) (lf 4765048839)) (node (lf 17044108140551) (lf 13423386756) (lf 679987) (lf 17044108140551)) (node (lf 53328528793617) (lf 62128917192781) (lf 3522841) (lf 53328528793617)) (node (lf 1417261) (lf 123709890977949) (lf 3490145) (lf 1417261))) (node (node (lf 40134926016521) (lf 103916332482716) (lf 132506789159081) (lf 40134926016521)) (node (lf 711652314142883974) (lf 57729259986953) (lf 25502367804) (lf 711652314142883974)) (node (lf 106113677910169) (lf 132506252353737) (lf 3244331) (lf 106113677910169)) (node (lf 7449468967) (lf 69825364418639) (lf 3457393) (lf 7449468967))) (node (node (lf 86321394720901) (lf 106115691307167) (lf 16175194319) (lf 86321394720901)) (node (lf 7969822190145161576596) (lf 1695949) (lf 17249067233) (lf 7969822190145161576596)) (node (lf 3020234789) (lf 186922480205844) (lf 3227975) (lf 3020234789)) (node (lf 62126769446957) (lf 140202699579599) (lf 3383707) (lf 62126769446957)))) (node (node (node (lf 4630585349) (lf 483379) (lf 9445746396616225063072) (lf 1966192)) (node (lf 1220629) (lf 9445602264933595545776) (lf 9445818464107210014896) (lf 1220629)) (node (lf 105014031999119) (lf 14966989007) (lf 3514795) (lf 105014031999119)) (node (lf 97318121824393) (lf 14564384921) (lf 3408215) (lf 97318121824393))) (node (node (lf 13355835527) (lf 12819325083) (lf 7584161865) (lf 13355835527)) (node (lf 47830433718279) (lf 47833655336967) (lf 2105529) (lf 47830433718279)) (node (lf 53328528777241) (lf 62127843385361) (lf 3227941) (lf 53328528777241)) (node (lf 7315365933) (lf 123160135041180) (lf 3391845) (lf 7315365933))) (node (node (lf 92919001325703) (lf 4362592303) (lf 7584194637) (lf 92919001325703)) (node (lf 18143619768341) (lf 99135754491495030974873608) (lf 69826438225983) (lf 18143619768341)) (node (lf 123708011454623) (lf 8855446076609906966728) (lf 3359031) (lf 123708011454623)) (node (lf 11879702695) (lf 123710025195735) (lf 3252619) (lf 11879702695))) (node (node (lf 87420906365063) (lf 140200551768223) (lf 17114718415) (lf 87420906365063)) (node (lf 87421711769747) (lf 1679437) (lf 141304358772929) (lf 87421711769747)) (node (lf 11544076420) (lf 12618104422856248672326) (lf 3408201) (lf 11544076420)) (node (lf 62126769446929) (lf 1843297) (lf 3539327) (lf 62126769446929)))) (node (node (node (lf 13221568645) (lf 1396180759832051750) (lf 1603340847951921188) (lf 131955757547606)) (node (lf 1946361877) (lf 9445602263833815416992) (lf 1007735) (lf 1946361877)) (node (lf 1318945) (lf 13893165199) (lf 3178761) (lf 1318945)) (node (lf 8560118005452542083208) (lf 14564270233) (lf 3539287) (lf 8560118005452542083208))) (node (node (lf 1122313) (lf 35738221912093) (lf 1621357445551554600) (lf 1122313)) (node (lf 5838659591) (lf 14430052551) (lf 140753059381432) (lf 5838659591)) (node (lf 53328528744465) (lf 123709085573265) (lf 3375401) (lf 53328528744465)) (node (lf 11611185293) (lf 53332690034719) (lf 3539301) (lf 11611185293))) (node (node (lf 92919001325701) (lf 69823350956063) (lf 16108069068) (lf 92919001325701)) (node (lf 1261021641035644936) (lf 119311039013063) (lf 14093884496544365527102) (lf 1261021641035644936)) (node (lf 106113677893777) (lf 712787) (lf 3522871) (lf 106113677893777)) (node (lf 16040452263) (lf 140202833862871) (lf 3375485) (lf 16040452263))) (node (node (lf 44533509398537) (lf 1581121) (lf 62129856946257) (lf 44533509398537)) (node (lf 33537051025429) (lf 14832771277) (lf 141303419248833) (lf 33537051025429)) (node (lf 3154436103) (lf 12618104422856248573974) (lf 3195211) (lf 3154436103)) (node (lf 132504104607919) (lf 193520556818464) (lf 1245208) (lf 132504104607919)))) (node (node (node (lf 2617319431) (lf 12953526441) (lf 15637995687) (lf 2617319431)) (node (lf 86321931657349) (lf 598085) (lf 1007699) (lf 86321931657349)) (node (lf 18144022437905) (lf 44535523123217) (lf 3408153) (lf 18144022437905)) (node (lf 163831125229612) (lf 14967087323) (lf 3375457) (lf 163831125229612))) (node (node (lf 22541666164741) (lf 11658630518499585654812) (lf 1908905) (lf 22541666164741)) (node (lf 118208171548823) (lf 14430036103) (lf 8523833435) (lf 118208171548823)) (node (lf 88521357631633) (lf 114912724066449) (lf 3506473) (lf 88521357631633)) (node (lf 4228259887) (lf 69825498701903) (lf 3342703) (lf 4228259887))) (node (node (lf 110511187435657) (lf 8523341871) (lf 69826572574799) (lf 110511187435657)) (node (lf 119309428072601) (lf 8560262142083443769480) (lf 140754602934462) (lf 119309428072601)) (node (lf 123708011454617) (lf 5839151123) (lf 3440961) (lf 123708011454617)) (node (lf 35737416622097) (lf 140202833862815) (lf 3473789) (lf 35737416622097))) (node (node (lf 7674566190327676371080) (lf 1441187619047702576) (lf 111225344864161882050265136) (lf 7674566190327676371080)) (node (lf 8117414157133615939732) (lf 15906480325) (lf 3227907) (lf 8117414157133615939732)) (node (lf 95668787273862) (lf 122060287959190) (lf 3457357) (lf 95668787273862)) (node (lf 106114751766673) (lf 141302345490653) (lf 1294366) (lf 106114751766673))))) (node (node (node (node (lf 9798992004) (lf 132503030800529) (lf 9445746397716005191840) (lf 1638472)) (node (lf 10134659219) (lf 106115691421881) (lf 141303419314385) (lf 10134659219)) (node (lf 86441664369572614550765582) (lf 7449862223) (lf 3416479) (lf 86441664369572614550765582)) (node (lf 10920940892388331929608) (lf 123709622509721) (lf 3490133) (lf 10920940892388331929608))) (node (node (lf 79187223900077411688054791) (lf 4228358203) (lf 130857454583974) (lf 79187223900077411688054791)) (node (lf 2080579607) (lf 13691822212) (lf 8523800663) (lf 2080579607)) (node (lf 53330676293663) (lf 53331750395921) (lf 3244315) (lf 53330676293663)) (node (lf 4094042157) (lf 123709890863261) (lf 3514795) (lf 4094042157))) (node (node (lf 40134926082057) (lf 1564735) (lf 15638012073) (lf 40134926082057)) (node (lf 963857191877664902) (lf 44535120437257) (lf 208915397443644) (lf 963857191877664902)) (node (lf 123705863954585) (lf 123709085524113) (lf 3309867) (lf 123705863954585)) (node (lf 4228243471) (lf 52232641437727) (lf 3482023) (lf 4228243471))) (node (node (lf 95118293082253) (lf 140200686117039) (lf 16175194287) (lf 95118293082253)) (node (lf 7969822190145161576584) (lf 1794253) (lf 17249067201) (lf 7969822190145161576584)) (node (lf 2751766533) (lf 22817570836) (lf 3293511) (lf 2751766533)) (node (lf 35737416572945) (lf 122609976598687) (lf 3408255) (lf 35737416572945)))) (node (node (node (lf 4630683653) (lf 417811) (lf 7315726405) (lf 2080894)) (node (lf 15944596496403) (lf 9445602264933595545760) (lf 8892402629997261095088) (lf 15944596496403)) (node (lf 8191075032088930599054) (lf 16040730831) (lf 3547567) (lf 8191075032088930599054)) (node (lf 101716168335497) (lf 15101272265) (lf 3424599) (lf 101716168335497))) (node (node (lf 11208417415) (lf 1548349) (lf 7584161833) (lf 11208417415)) (node (lf 5838675991) (lf 1468216364308684806) (lf 1908921) (lf 5838675991)) (node (lf 35736342732817) (lf 62128917192721) (lf 3309861) (lf 35736342732817)) (node (lf 11879686309) (lf 1826911) (lf 3424613) (lf 11879686309))) (node (node (lf 110512261111943) (lf 4362592287) (lf 7584194605) (lf 110512261111943)) (node (lf 18143619751945) (lf 12101532526851584983048) (lf 14093884496544902529118) (lf 18143619751945)) (node (lf 88521223381137) (lf 8265082710607389065360) (lf 3408183) (lf 88521223381137)) (node (lf 16040468655) (lf 140202833862875) (lf 3449251) (lf 16040468655))) (node (node (lf 96217938927759) (lf 864796144299262110) (lf 17114718383) (lf 96217938927759)) (node (lf 120407194837147) (lf 7315497029) (lf 17248952545) (lf 120407194837147)) (node (lf 1368103) (lf 12617996332616565440534) (lf 3424585) (lf 1368103)) (node (lf 91882494582086001678942224) (lf 53332689952801) (lf 92368640737296) (lf 91882494582086001678942224)))) (node (node (node (lf 10000375941) (lf 1396180759832051734) (lf 1603338648525766692) (lf 139654083887216)) (node (lf 1677893637) (lf 1613893) (lf 974931) (lf 1677893637)) (node (lf 18144022470681) (lf 16040845519) (lf 3293453) (lf 18144022470681)) (node (lf 8560118009301034123400) (lf 1008925627905540248) (lf 3440987) (lf 8560118009301034123400))) (node (node (lf 22541666164743) (lf 4362575917) (lf 1974505) (lf 22541666164743)) (node (lf 87421443301523) (lf 118210990497927) (lf 1040507) (lf 87421443301523)) (node (lf 53330676293657) (lf 132505178595473) (lf 3408169) (lf 53330676293657)) (node (lf 15906349229) (lf 53332690001999) (lf 3309929) (lf 15906349229))) (node (node (lf 110511187370117) (lf 4228341791) (lf 16108069036) (lf 110511187370117)) (node (lf 1261025489527685128) (lf 114912455614601) (lf 14093884494345342271550) (lf 1261025489527685128)) (node (lf 123705863938193) (lf 745555) (lf 3178813) (lf 123705863938193)) (node (lf 16040583343) (lf 123710025162911) (lf 3391869) (lf 16040583343))) (node (node (lf 114908697059469) (lf 35738356260913) (lf 62129856913457) (lf 114908697059469)) (node (lf 33537319477269) (lf 15906513101) (lf 1157564758318907584) (lf 33537319477269)) (node (lf 1324083581899038726) (lf 122610110881991) (lf 3244363) (lf 1324083581899038726)) (node (lf 132503030849681) (lf 1585320401457250336) (lf 86871887822876) (lf 132503030849681)))) (node (node (node (lf 4764803079) (lf 12953526425) (lf 16040648871) (lf 4764803079)) (node (lf 1237015) (lf 4899512325) (lf 1007667) (lf 1237015)) (node (lf 35736342749209) (lf 62128917192783) (lf 3424537) (lf 35736342749209)) (node (lf 1433773) (lf 14832853147) (lf 3408225) (lf 1433773))) (node (node (lf 40133852209157) (lf 106115557187741) (lf 15638012073) (lf 40133852209157)) (node (lf 118207768879239) (lf 963883583378350214) (lf 8255283261) (lf 118207768879239)) (node (lf 106113677910173) (lf 132506252353741) (lf 3522857) (lf 106113677910173)) (node (lf 3288719375) (lf 69825498701855) (lf 3375473) (lf 3288719375))) (node (node (lf 110512261177481) (lf 8523341855) (lf 69826572574767) (lf 110512261177481)) (node (lf 119309428007049) (lf 8560262142083443753096) (lf 1153061708313116862) (lf 119309428007049)) (node (lf 123708011454609) (lf 22817685572) (lf 3506497) (lf 123708011454609)) (node (lf 62126769446959) (lf 140202699612375) (lf 3506557) (lf 62126769446959))) (node (node (lf 7674638256168252850316) (lf 1441187619047702560) (lf 13577312605488510795824) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3252619) (lf 8117414157133615890572)) (node (lf 1384489) (lf 118761685827734) (lf 3375445) (lf 1384489)) (node (lf 132504104607917) (lf 123709890961617) (lf 123155906297886) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186628f85cf0b41 0x97c30dc4b709a5 0xd541b8461d8952 0x130424e835e8c3f) (w 0x142c2ed85850c43 0x10642d785b10a12 0x142e225829d085a 0x188e13182670345)) (q (w 0x189624b849d09a5 0x16b2313c4ed0819 0x125c1b746298bb2 0x144c2c5836f86ea) (w 0xdea1bac0d70a36 0x17942c5462b87ca 0x1532317c56b0c5b 0x18ce28d86318bca))) (q (q (w 0x175a31ac3bf0c39 0x18e62cf86378bb2 0x18f61fa863b8982 0x3c231fc0af01a5) (w 0x8ae07d80ff0456 0x85a320c62d0a35 0x19162698643893e 0x142428685e90aa6)) (q (w 0xbaa323c58f0b26 0xdc2324c3db07a2 0xbaa325c499094a 0xd82326c3d9079e) (w 0x2f41be464f86aa 0x194e2f285e28ca3 0x131426986558baa 0x195e25b84a70792)))) (q (q (q (w 0x196605b80bb000d 0xd5425580b306e5 0xf2432383708cb7 0x197625483550166) (w 0x130432fc6370b81 0x51c073466188f2 0x98413281a28cc7 0x5160a280e684c3)) (q (w 0x9962c585e50afd 0x1672332c5d90ab5 0x19a62f186678bca 0x12d2335c26909b9) (w 0x128420b466d888e 0x19c62ec85808cdf 0x199c2c546738b3e 0xdb21f9c3f30ccf))) (q (q (w 0x169c2d246758cce 0xdfa33cc55f0cef 0x173c2c1467b856a 0x19fe1eb837c8cfb) (w 0x134a340c2210c01 0x17942ac468384a2 0x1a1e31885588d0b 0x17f2344c4410969)) (q (w 0x7e40d1468b8276 0x1a3e1ca86068d1b 0x1032348c13b021d 0x8142464693868a) (w 0x151c2cd85788d2b 0x152234bc19d05c6 0xdb22a4c19d0a0a 0xfa432846998c4a))))) (q (q (q (q (w 0xfdc334861c8d37 0xb6c17982dc8d3b 0xe541c6861285e7 0x16c42e385848d3f) (w 0xfea351c3630d43 0x1a142f146a58ce6 0x1a941b346858506 0x1a9e2d385868d4b)) (q (w 0x1aa6305815d0c09 0x17fe0a9813b0bfd 0x672355c4bd09a5 0xf7420545478a8e) (w 0xe7c20346ad828e 0xbec15982ea8d5f 0x10fe21f82df05ba 0x2e605f80b9000d))) (q (q (w 0x2fe15d82b30c25 0x1a309c5cf0bb5 0x175a358c09d0136 0x1ace13f86658cca) (w 0x157235ac09d01d1 0x1a6229cc5390b9e 0x142428685e90b26 0xee410a85510aa6)) (q (w 0x163a34cc4ab04a2 0x1ae62f486b78b9e 0x127c252868306da 0x1a6625483b90d32) (w 0x168435dc5cf0add 0x1afe2e785508d7b 0x42bb85cd09f9 0x18ec1f846c185c6)))) (q (q (q (w 0x1b0e31c84c48c77 0x129c362c3b906d9 0x16042ec856c8d8f 0x1b2e12882828d93) (w 0x9c2366c66909a5 0x44e089810f045a 0x104a138c5050a05 0x16b41af85038942)) (q (w 0xfc2282c5070b02 0xefc2d6c5eb0cee 0x18b42ea46cf8c6a 0x130423a84ce8da3) (w 0x16742ea85e907e2 0x162c2c785130a12 0x129c1dc84b706da 0x1b4e2d3859288eb))) (q (q (w 0x9e430d46d58aa6 0x17542f483f5098a 0x163c28985090b3a 0xd54253836d0b16) (w 0x18e41fd4279896e 0x18e633a83f48b1f 0x164c28685530435 0xd5425580af06da)) (q (w 0x91c1d782a90c12 0x1b5e252835e8ceb 0x141c2a685810426 0xfd42ce859f0a26) (w 0x17f414e8121014e 0x19d415a83e90c0e 0x19d612383af02de 0x136a36cc22f0521)))))) (q (q (q (q (q (w 0x19d62fa841f0cea 0xfea36dc6b30989 0x4dc30386dd8652 0x167c3048605056a) (w 0x136236fc5d70a0e 0xfd233ac41f0cea 0x6c424546e18d86 0x199c1fa41b18922)) (q (w 0x12d41bb84d88dc7 0x122c0d8845886ef 0x1b9633284c28363 0x15ca373c44f0985) (w 0x61c168853d0b4e 0x1ba60f484330652 0x364292c50f0a49 0x90413046eb8bc2))) (q (q (w 0x1bb609f82950526 0x68c130823f051d 0x1a5430646ef83f2 0x181a34ac4490896) (w 0xd5414e8609056a 0x1bba378c36106ce 0x4dc36546ef827e 0x17f437786050d97)) (q (w 0x141c2f1855b0c6a 0x7642ea85d70a26 0x10c14e82ca8de7 0xc6416a85f10c0e) (w 0x112c306848b040e 0xaa437984c10892 0x123430642d5896e 0x1832379c4490896)))) (q (q (q (w 0xfec36f83190922 0x1bb430281370d32 0x178c2cf86350bfa 0x17542eb85130a0e) (w 0x12d416a86f30982 0x107c20e816f0552 0xd7a16ac4b702f2 0x129430385e3853a)) (q (w 0x9443048215056a 0xb5410e86050d32 0x5bc15485510ade 0x76436542d58952) (w 0x130434a86f30c0a 0x154625b855d0bb6 0x1bc431ac0950bf1 0x1544284858305aa))) (q (q (w 0xb5620f841d0c1e 0x176a2a8c31907f5 0x4fc14746958cfa 0x13fc27e80008d97) (w 0xd9c36482ca89fb 0xd8413286c489ff 0xa4236fc355094e 0x1162378c1d1039a)) (q (w 0x1166246849105ee 0x61a37ac431059d 0x14f426086f303b2 0x15cc283850d0bae) (w 0x12dc14e82cf0ada 0x180430780470862 0x107c20e816f0552 0x15ce2fa867505aa))))) (q (q (q (q (w 0x33c20784110309 0x17541af83f50982 0x144c29a857f0b3a 0xee436f86c50b16) (w 0x12dc3048355094e 0x181c300860f056a 0x35a067c16f0552 0x1b5c10a45358082)) (q (w 0x15cc06746c58b06 0x33e2fa867505aa 0x144c284854d0d89 0xdf216ac5d50bb6) (w 0x11c37a4573875e 0x1b1614e86068ceb 0x130418c8449091d 0x167c2ed848f87f6))) (q (q (w 0x16042c185070a12 0x16742ea848e8a13 0xbbe17784c0891f 0x156424781d90505) (w 0x160e15a86c4891f 0x14fa36bc32b0be1 0x143c2aa453f8a1e 0x7642ad82828aab)) (q (w 0xd7c2c085090a0e 0x144c2a68215094a 0x5bc2548251091e 0x13dc09b841f083a) (w 0x160c1f684cb04ea 0x123e06785f5096e 0x181422584f10c19 0x142612384d089ef)))) (q (q (q (w 0xb46194843305a1 0xca4283856d0591 0x130430685d7085a 0x181427b86c509e2) (w 0x12dc154854d8c0e 0x123e24780cf056a 0xd822a2c5450339 0x13022c1c4c10d2a)) (q (w 0x15fc2ea8361093a 0x15de2bb82e28de7 0x131237ac6650991 0x16042eb835f093a) (w 0x171c2e245078a0e 0x120c37bc5a30b8b 0xebc27046f987f6 0xfec35e82c88df7))) (q (q (w 0xca414e86fd885a 0x4dc19486fc8dff 0x139c27186050c1a 0x123c303860f0d8a) (w 0xad42fa82a9019e 0xa7421682c8891f 0xf8c07783a28dfb 0x1c0e04f837c8e03)) (q (w 0x172a382c6290ad9 0x143e2b084830a1e 0x3fa2b8c5c70ae1 0x1574141470780ca) (w 0x1c2e338851c8e13 0x13e627d84f90001 0x13ee29085c70a75 0x2bc31f864106e5))))))) (q (q (q (q (q (q (w 0x9e229dc3550956 0x138c30742798772 0x13dc22586990c1a 0x154c10c849f0982) (w 0x164c289850d0baa 0x12ac05783730b16 0x5bc154860906aa 0x169437d83f48a27)) (q (w 0x164e142855f0a1a 0x1a661b0870b01a5 0x17d237dc0ab01ad 0x33e067848f0a26) (w 0x86a247c5cf0a3d 0x1b1a289c4ab049e 0x1b1a28fc3b90dc6 0x185430b86c786aa))) (q (q (w 0x86c24c82128c2f 0x86e32080d68427 0x185224cc3290c0d 0x129410c46418652) (w 0x1c3625283728dc7 0x1fa286c50d0bbd 0x190405f470f80ce 0xfcc1b740bf8576)) (q (w 0x190613584e087e7 0x1062388c67907f5 0xd7a2d9c5a70b66 0x1f2389c5d90b02) (w 0x114374471580a2 0x185430885f30e2f 0x19722f9c6030d3e 0x4ec072425f84be)))) (q (q (q (w 0x112c26046038d62 0x196c33383f08c23 0xd407046158776 0xdbc168808d013e) (w 0x16042c5856f0c9e 0x16842ec85e50b9e 0xca41f8859f0b3a 0x196e032871485a3)) (q (w 0x3840768055000d 0x1c5603080e88cbb 0x3f238cc3950442 0xe741d085f70d62) (w 0xcf417584e107c6 0x74c0e882430102 0x1740cf81a1039a 0x1ac438c817c8487))) (q (q (w 0x3b408743e38066 0xc5432d80070cb2 0xdca32dc3110616 0x1ac432e46d58daa) (w 0x39c08684e08cbb 0x50c02e8221072a 0xc54039817d057e 0x1bfa039c03303a6)) (q (w 0xe3434d85fd024e 0x138c273860d0c0a 0x4c4370410d8c0e 0xebc2fc83158472) (w 0x180e05e837d0c06 0x17ac2c0862506bd 0x16942cf85a70bb2 0xefc12a812707ea))))) (q (q (q (q (w 0x12b436286030bfa 0xe3430784b70066 0x43430784b70a9a 0x43606782b50552) (w 0xd42fe81430101 0x1c5c37486150be2 0xafc303830b0652 0x164a2a6c6090552)) (q (w 0x17c22c0c2390262 0x45409381390486 0xacc27083af0c72 0x7a425585810a9a) (w 0x74c0e881790c02 0x107c019816f039a 0x138c306827506aa 0x182406782790c1e))) (q (q (w 0xafa121c2a9021a 0x17e42f883e30cb6 0x49c09881390bfa 0x18421f1c033022a) (w 0x16942d3854d8bbe 0x18e41fa84950b03 0x1384307459386aa 0xf8c2c983af04f2)) (q (w 0x1972270c6090552 0x27c2fc86910276 0x162c14083730472 0x16742d385e50abe) (w 0x7b419783fb0b4a 0x6640da807a8b17 0x17c40a181fb00b6 0x5f403984ab0b16)))) (q (q (q (w 0x138432082470346 0x164c1d783bb0bfa 0x138c306824307c6 0xcc15482790c1e) (w 0x33c2568355083e 0x1ce0868609083a 0x13c430784750c19 0xd54039860509ce)) (q (w 0x1ce08682a90c12 0x183c15482790c11 0x2fc37e407b8c0a 0x163430b86c70d3e) (w 0x13142eb85d90ada 0x2fe30782a9096e 0x1bbc139410d845e 0x3f414a828f045a))) (q (q (w 0x147a0dac6b102a2 0x183c1aa86df01ee 0x6d405f85f90c12 0x13640d8807b021a) (w 0xba4188830b0752 0xe341ca82bf05ca 0xaa40be8221096a 0xfb420f841d0066)) (q (w 0xb4203dc073019e 0x1a3c3068601022a 0x18241aa83b90a3e 0x2fe307838d0552) (w 0x17cc086c2790c09 0x87c06e80df0102 0xc2c24880bf071a 0xaa41c68395057e)))))) (q (q (q (q (q (w 0x112c16a84c08103 0x183436284a904a2 0x182415a84b70c0a 0x12d410f8459021a) (w 0x74c154816f0102 0x5e401981d109b6 0x1cc03d819f039a 0x183c20e841f019e)) (q (w 0x1cc03d81d109b6 0xc4415f4073883e 0x12d41bb839509b2 0x1ec110817c80f7) (w 0xcc30784db03a2 0x5f40e884da80f7 0x14ec30440818066 0x1a1c10940bf8bea))) (q (q (w 0x23405f40cf8506 0xa8c08a80070116 0xce421f82df081a 0x31c137822d0c9a) (w 0xaa41c783cf07ba 0x136418882bf09b6 0x2040bc821d031e 0x182c019841f083a)) (q (w 0xf54305408180e6 0x1cc20f808109b2 0xafc1c7860a8103 0x12d41bb84d90622) (w 0x107c20e80330102 0x107c03d860f00e6 0x4ec38c4033883a 0x183c272860a80f7)))) (q (q (q (w 0x134a019c0730066 0x1052040c3c904aa 0x1a54262408b8946 0x1232063c64f017f) (w 0x61a06ec49105ee 0xdec30440df808e 0x5e604a864e821b 0xa3c14a81fd0c45)) (q (w 0x34638580d0831f 0xd8a0dac6c905a5 0x34608b809501a2 0xdea0e6c6130b5d) (w 0x9941b041d187a6 0x74a0fdc61f03a7 0x74e1aa861f0c6a 0x8b611f82410345))) (q (q (w 0xd82121c3dd09b9 0x9be25b80bf817e 0x56414a42d1812a 0xbde189847085ab) (w 0x131a1bbc5cf0b85 0x16ba1f1c3650d2a 0x1a84209441d8b9e 0x10fe32485fc883f)) (q (w 0xa3c14a81ff04c1 0x11d61eb840a88b3 0x138619983d30815 0x1ad228fc3a70819) (w 0x112c261453b80ae 0x116c15484288b17 0x16cc2c3459382de 0x171c2d845a58896))))) (q (q (q (q (w 0x16c621b84b48b5f 0xddc2b745b389de 0xcb4169848306ef 0x7f4130456f808a) (w 0x10922e7c28f052a 0x10922ebc16f0552 0x197c24145d98056 0xcb416945f38982)) (q (w 0x184e0e784da8c07 0x17ca138c2710001 0x95432b4615896e 0x18e61ea837c8c2f) (w 0x158230bc2390c2d 0xcb424145618ac6 0x20435c83708c83 0x12dc262464d8792))) (q (q (w 0x53413082928caf 0x16962d283628cb7 0x6860cf81a10489 0xa020fdc35503f5) (w 0x1322122c44b0dea 0x12d2286c5870a1a 0x158c29545878876 0x158e1c985b28a57)) (q (w 0x20232ec38f0d11 0x91c26e4081896e 0x1a1232fc49f042e 0x1972342c08104aa) (w 0x12a4341465d89de 0x144e05985128d07 0x191a040c4a70101 0x5242e746478952)))) (q (q (q (w 0x15be0f5856e8b9f 0x197a342c4a70d09 0x1404000465f892a 0x9e28880268003) (w 0x672280c5410339 0x15d4171419d8a86 0x15062bc82e28a23 0xbc2171c57b05c5)) (q (w 0x165c1cd42f18afa 0x9e2f280268737 0x148a178c5c705e1 0x174428045238b4e) (w 0x6762e9819c8a03 0x14b2288c5d30a21 0x17342b2452d8b9a 0x145e2cd85168a87))) (q (q (w 0x159a294c59b0a51 0x166c00045658b36 0x15062cd85408003 0x10522b3c4330add) (w 0x2cc10b456f8c52 0x155410b4575849e 0x19022bdc5ed0af3 0x15022bec1ed0896)) (q (w 0x17e22cbc3c70786 0x191c30f459b8472 0x171e1f4866a8b4f 0x1b722e6c2670525) (w 0x27c1bf45d1826e 0x179631b84c88ba7 0x1302320c6f50509 0x18a431b84150936)))))))) (q (q (q (q (q (q (q (w 0xd641ab86c08d0f 0x1a6e04a83668d13 0xd9a34fc0950d49 0x1a9606c86a18e16) (w 0x5bc0c146b9812a 0x7f40f981a28307 0x1b2605084fc8d8f 0xb8a355c3b30d55)) (q (w 0xfd2192c31f064a 0x7a414243b5876a 0x1aac33483f48dbf 0x83c10b46ab8766) (w 0xd82377c0a10dd3 0x167433886530c4a 0x85a312c3f50b3e 0x18c41b084a5092e))) (q (q (w 0x34c28e851b0ce2 0xddc16946ff814e 0x23e04780008e2f 0xb4a38dc0650105) (w 0x1b2238ec047053a 0x11c06b46c98156 0x1c8615a837a8e3f 0x1912391c0a7042d)) (q (w 0x16a42ce85550ca6 0x8f62ab823c8c8b 0x13122abc44b0d0d 0x6ec10947258976) (w 0x69c26441bb837a 0x11441508504834f 0x1c961198724837b 0x1c9e01e809701b1)))) (q (q (q (w 0x152a013c0270a35 0x3ac082454b89fa 0x1ca6125827e820b 0x1bea082c1bf0209) (w 0x6a40d341bf806e 0x59c01e8188834f 0x36427d8188807b 0x1cae23184268df7)) (q (w 0x1c6038833700fd 0x35a284c45b0a11 0x8cc394472d8c32 0x76c0f085468e53) (w 0x1af635e82d28e5f 0x14e61418539030d 0x9fa1abc35706bd 0x1352398c48f0aba))) (q (q (w 0x1c9a26ac4d7092a 0x127c34144d78a4a 0x1cce3188653042e 0x1486290857105a5) (w 0x13ac0ff862309b5 0x7360e6841289d7 0x1cd610481490521 0x944359c6b30cad)) (q (w 0x1ce623184d88e6f 0x12dc370473b89c6 0x1b6e11c86da8e7b 0x84a372c6e504fd) (w 0x15da319c0d70c66 0x134239fc3bd0766 0xaa42e947418952 0x19e633c83f48ba7))))) (q (q (q (q (w 0x61c27dc4fb01ad 0xc9e19383fa8e87 0x7fe0ff81f50345 0xfe2375c6eb0989) (w 0xfc23a2c0d90c32 0x112c28246bd8d7a 0x1d2631484128e8f 0x85a192c32507f5)) (q (w 0x1cca3a5c5590c62 0x1bdc1fb47338952 0x12a432246f78906 0xa8e15182de8c8b) (w 0x19023a6c4b90981 0xb723a7c237089e 0xa9c16d404b8096 0x944399475185e6))) (q (q (w 0x10840ea817c8e67 0x123c3844753884a 0xb7400a82d88e13 0x1d5615382d8802b) (w 0xd823abc6310425 0x13423acc3f50ce6 0x19dc1fa475b8ca6 0xfd433484ce8ebb)) (q (w 0x1d7e25b84ce8cd3 0x1fe0fb806f00fd 0x35a3b0c3af0e75 0x114420942c38586) (w 0x8dc142429b8536 0x1d96154837a8ec7 0x19c422882a10c41 0x7640cb47678c6e)))) (q (q (q (w 0xdea3b4c03502de 0x93c109476b87be 0xcc211476d814e 0xeaa3b7c4cb0842) (w 0xfe21d5c3ad05ce 0x102a1d6c1350656 0x11e21edc3db0662 0xd922c8c5910b8a)) (q (w 0x176c33e841d0a06 0x1c5c2be43658992 0x12841f14503865a 0x127435143e38936) (w 0xf8e1f184c70826 0x19fa263c46309d5 0x1762275c387017a 0x199c1b840298052))) (q (q (w 0x138c25a45d987ea 0x19ae273866a8ccf 0x19fe0f6832f0df1 0x13722c7c58f0991) (w 0x18b430f46a3875e 0x108403984228e2f 0x136a3b9c45b0ee3 0x129c30d477588de)) (q (w 0x1a6e14e869a8eef 0x1de611f86c70dd9 0xa52366c6cd07e9 0xb623bdc1550d8e) (w 0x173a3bec389056a 0x73c11645cf8ef2 0x9a414784df0ef3 0x180a3bfc6ed027e)))))) (q (q (q (q (q (w 0x1d6c2ea47818086 0x1e0e1a284928eb7 0xdca3c2c38f0b0d 0xa741b347878c5a) (w 0xec41ad85d88f13 0x8dc0d382848f17 0x1e361a2840a834f 0x101a3c7c0af06e5)) (q (w 0x4b435c479189e6 0x1a8635080d28d73 0x1e423c9c12b0e6d 0x15435a415d82ba) (w 0x1e1e3c385588d6b 0x17620aec39302b9 0x46e05983bb0236 0x8aa062c0890189))) (q (q (w 0x543aa422b80d6 0x1e5619a840a8eab 0x1c823a5c74b04fd 0x49c1fa47978712) (w 0x1e6e09083f48f33 0xbca3cec1e70505 0x1a0a3cfc2b50876 0x13cc25a47a1896e)) (q (w 0x102a3d1c393043e 0xaf41bd47a58296 0x12fe25f8412857b 0xbe017838906fd) (w 0x10ec15c80290ea1 0x50420347a78006 0x1eae02180d68f53 0x1aba3d6c3b90f41)))) (q (q (q (w 0x47c13f43a18742 0x8dc37346af849e 0x1e961ee87a48dcf 0x15723d7c43d0969) (w 0x1092166c2cd0d76 0x10ec15a8753005e 0x1ec604f8216805f 0x1ece1dc82510c8d)) (q (w 0xfd2032c06501f1 0x5ec0ca47b58776 0x1ede1a282de82f7 0xb6400a82fd054d) (w 0xbf63258218854f 0x1a323dcc1cf08e1 0x12dc31e468d83e2 0x1eee25b86688c7b))) (q (q (w 0x85a19cc33905d5 0x18c405784ab0c96 0x16e423047bd8c5a 0x1cc639880d28b73) (w 0x133a2b7c56f0a6d 0xafa3dfc4b70772 0x1ed23e0c4230626 0x139412147b58242)) (q (w 0x1f16231876e8f87 0x1a4a3e3c3930969 0xe4438a46938722 0x1f26186840c8e2b) (w 0x11d23e2c4370f89 0xd2c20547cb8696 0xe243cf47cd82b6 0x15d625585748f3f))))) (q (q (q (q (w 0x1e3a2bec42d0af9 0x10c438e47cf8956 0x1b6e09886da8e3b 0x1d3a34fc12d0d3d) (w 0x10b4281474f83ca 0xbf625582fc8a07 0x1d423dfc4a70f7d 0xdfa3e8c2db0036)) (q (w 0x24c04747d3810e 0x11b41ec84d8811f 0x16f422584608127 0x89c12e81ad0a92) (w 0x133c26084c50556 0x194c2ef836d0eee 0xd7c2bf86a70c5a 0x1dde1aa84a9053a))) (q (q (w 0xa740dac1b506bd 0x18b417e47d586aa 0x152c0f742fd8c62 0xca4225858e83df) (w 0x1f5e05780d48a97 0xf2e28885990795 0x83e058820f0431 0x18dc33882ef06bd)) (q (w 0x13e428c809885df 0x14463e484068133 0x2bc05880b50131 0xcfc1d384088a33) (w 0x1f2613482428b33 0x133a3ecc2370989 0xaba3edc4bd0782 0xf1434b47dd8ad2)))) (q (q (q (w 0x158413e47df8782 0xcd417547e18bc2 0x47c06b43418682 0xc6424947e38152) (w 0x429981768fcb 0x1fa600085468fcf 0x12602484f90a29 0x13f42a385270209)) (q (w 0x16c07341058002 0x1456194848089f3 0x9fc14282490e5d 0xb5611682d48a4f) (w 0x4e0cb80130325 0x15da3f5c0850131 0x1b023f6c3b70762 0x150c15747ef8532))) (q (q (w 0xee43bb45438aee 0x21c0744577896e 0x47406b408781ce 0x1fce22786968fe3) (w 0x13023fac4e709b5 0x2bc17e47f78c6e 0x1f7613887dc8ff3 0x86610c84a50f9d)) (q (w 0x1462252c09d01c1 0x44a28cc35f001e 0x38a016c031005a 0xb72018c14f0d62) (w 0x8dc34b411380ba 0x44e1c581128d63 0x178a1c5c1370505 0x1c1416447fb86aa))))))) (q (q (q (q (q (q (w 0x19e414242c98826 0x191c325857a8cf3 0x129c12880af0f42 0x191e34a85e28af7) (w 0x1f842c547058982 0x1ffe05080d28ffb 0x6221abc29d06ad 0x1522400c16503c2)) (q (w 0x11c1694803838a 0x15140b984fc900b 0x28c0568270900f 0x8dc0f2827c8147) (w 0x7c00e82189013 0x941384219815e 0x5dc0ce85309017 0xbbe1aa82ee8a63))) (q (q (w 0x15d2252c0550949 0x15d61dd80b30c96 0x61a325c29d0cdd 0x61e157801f004a) (w 0x120618383030901 0xbaa024c01f0091 0x20361d2866f874e 0xb8a25dc4bb0985)) (q (w 0xf041e284b705de 0x204611984ba901f 0x17da409c4bd05c5 0x2c437445f7828e) (w 0x1ba60f484828163 0x8f240ac24d0a8d 0x174331423d8a02 0x6ac0b445018722)))) (q (q (q (w 0x18dc22585570992 0x10e621c872a8357 0xa3c14a81f90c45 0x188c34682928e57) (w 0x9b613681a2902f 0x144c058880b06e5 0xf2c171824f0166 0x206615683729017)) (q (w 0x202e1e383c31015 0x206240dc6350be9 0x17dc2fd40b5816a 0x11143c145f78bfe) (w 0x10662258418888b 0x1cac11f8241102d 0xe4433145fb89da 0x17fe0e181768723))) (q (q (w 0x198e1dc80cd07e9 0x38602680bb01c1 0x1fba395c1f904c1 0x25c138429f853e) (w 0x117c26847ef8122 0xe460308390902f 0x13d627a82050dd9 0x64a40cc45f08f5)) (q (w 0x8b2009c01302da 0xe4c072419383e2 0x10f43e0842481cb 0x1f061c7866c83e3) (w 0x187a072c15301c9 0x129c36986770cc6 0x20763e2860c8cc7 0x72440fc1ad0479))))) (q (q (q (q (w 0x1d7c26284c1044e 0x2fa113c4b70c36 0x140a05fc4b70472 0x1f02410c29d0086) (w 0x1424246482389ca 0x8bc1028443051a 0x13dc22584c50c1a 0x160c32985df0892)) (q (w 0xd8425b857f0d4e 0x191c32b428d8c0a 0x2d43f745098472 0x19c440786d306c6) (w 0x160e1aa854f0aa6 0x13143d080f7044d 0x163436986370bd6 0xee40fd861f0bb2))) (q (q (w 0x18fa07bc4b706aa 0x89e1aa83630e16 0xc0c18385910f9d 0x202a181c3cb060a) (w 0x18c431687bd037a 0x1cc42ac855b012e 0x93c05783550d5e 0x1da42894307823e)) (q (w 0x146c2aa82830fc6 0x187c3de85950ab2 0xd8e08f824f015e 0x4dc3e782c307f5) (w 0x49c2ec42c3815e 0x187a1e5c0b30776 0x912289c3b90f66 0x13bc25a459183da)))) (q (q (q (w 0x19543d046478886 0x10f4237876e8d5f 0x1cc627e87ec8e17 0x46a3b4c5610b95) (w 0x19cc2f1411b8956 0x162425185788ce7 0x1f3c01287dc8af3 0x1ece2aa862d0426)) (q (w 0x16ae05785b50b56 0x128c343854f042d 0x24404b85ab082a 0x105605784ab06aa) (w 0x89e04a812b044d 0x35a07bc4a701ed 0x4842ec45ab8432 0x1a1e22687f28b6b))) (q (q (w 0x39407080b7000d 0x5ea05bc3930d6a 0x16940038163009a 0x1ad405b808d0136) (w 0x14242fe85f90bee 0x1814272860f04be 0x183421e87a3096a 0xd5430583930c8e)) (q (w 0x1832026c6c50c0e 0x1dc43e2845b0a2a 0x207205bc19903b2 0x1b5c3ea40e18a16) (w 0x2da02dc03500b6 0x15dc30780e102c6 0x178c2c2843d0b8a 0x1342fa805b06aa)))))) (q (q (q (q (q (w 0x84a026c6070bea 0x12ac128857b0b06 0xb442fc405b815e 0x984147822f047e) (w 0x13cc0a681f90d1a 0x6640b7805b0c0a 0x97c2fe8355032a 0x65c0e7802c816f)) (q (w 0x5040f884250846 0x15ec2fc816f075e 0xda413a822700b6 0x183c12f85fd0c0e) (w 0x196c0d98294805b 0xc0b640e1829a 0x62c0bdc1af03e2 0xb430284f301c2))) (q (q (w 0x1b143038369016e 0xb6307825f0bfa 0x16c0b7802903e1 0x16e303843d06d2) (w 0x1bb205bc6350519 0x2dc01481f1031a 0xb402d860509e6 0xda4307825f0bfa)) (q (w 0x1b14026843d0956 0xd5c181402d86aa 0x19c40de82fd0eda 0x172c2e085bf0aaa) (w 0x16e22580af06aa 0x7640cc81630a15 0x112c0b7805b08f6 0x6540bd8196816f)))) (q (q (q (w 0x2de21e80b681c3 0x170c02186bb0c05 0x764101847b0be2 0x58c31a85a482f7) (w 0x18140bd819905aa 0x116c22580e1016e 0x1f14385876f0c1a 0x1b14026843d06d2)) (q (w 0x139426583550c0e 0x17f205bc60b005a 0x10241d783dd06c6 0x11e40ab8319101a) (w 0x208402d85f90be2 0x132c21e84ab044e 0x16e225860b09ca 0xb542fe80d10bf1))) (q (q (w 0x63402d86050f92 0x183422d81f102de 0x1c2c3b780290126 0x139405b80350f8a) (w 0x2bc21e8369005a 0xd5430386c5009a 0xb0c30240298c16 0x139c292862d0b3e)) (q (w 0x12d42c4857f0ce2 0x15dc1cb85e30c1e 0x32c21e802907da 0x181c1aa8369009a) (w 0x2fc04e85f88053 0x21c05d808d000e 0x17f40a383910e32 0x1e8c307860504be))))) (q (q (q (q (w 0x18422383551046 0x18142cd86e0805b 0x39c0a281150d16 0x12dc12f809f0bfa) (w 0xd7a026c3b901ee 0x126c2a6405b883e 0x112c1af805b0d4e 0x17040b18556810f)) (q (w 0xc640198479032a 0x21c14b82df05b6 0xd54225877108b6 0x12d430784e30c1a) (w 0xb4305804d088e 0xa4160868f00c2 0x120c3b48282805b 0xd1c2f8813303da))) (q (q (w 0xd5404340338632 0x1f3c099821a809b 0xd402f82a90be2 0x13414b82df05b2) (w 0x111c1aa844b0066 0x944019c38f015e 0x13cc307860d0c0a 0xa4411865d0f82)) (q (w 0x2072014c02d0bea 0x2bc07b860f010e 0x17d41aa80290c16 0x16342d5404d805a) (w 0x18340d5854f0a3a 0x1fb429684fd0f8a 0x24404b804d0542 0xd5409b85d90d32)))) (q (q (q (w 0x3dc30784ab02fe 0x17d405780290c16 0x19ac2fe404d805a 0x187c3da83af016f) (w 0x15fc338862d0b3e 0x2fe1dd85b48177 0x1bb409f8193051d 0x2ec1b0881b04d2)) (q (w 0x17d405f85fd09ce 0x13430240bb86aa 0x182c07b860f0176 0xb42fa80af0052) (w 0x5d43ab40298956 0x71422887de805b 0x134426087250fb2 0x155432985df0426))) (q (q (w 0x9442c4857f0d4e 0x5a420a404d896e 0x165c1e3852f0177 0x1752070c0970896) (w 0xb843a685e10f66 0x1842073c0af0606 0x17542aa80f78c86 0x2bc30f87bd0b2a)) (q (w 0xc1c11b80e0828b 0x112c1aa809101ce 0x178c13280b481c3 0x15e420b40e786aa) (w 0x177c260416386be 0xd7c02d86a70936 0x35a0bdc4510542 0x167c161418b8e12))))))))) (q (q (q (q (q (q (q (q (w 0x15fc33885250c5a 0x66c0b4418d8b12 0x14cc109816302ee 0x42aa85af0a5e) (w 0x178c07385890b0a 0x39e2558355053a 0xcc20584ef0c19 0x45409985f1068e)) (q (w 0x5042fe4163871e 0x1554316880b0816 0x15fc02684ef068a 0x21c1af860d0b12) (w 0xe3c1aa817b0956 0x1e32026c3af0c16 0x504019860d09de 0xd43194033871e))) (q (q (w 0x1a5c3f787b702ea 0x8cc11b82e30c1a 0xc1c1e183c701c2 0xa5c01985fd0792) (w 0x12ac1d78163009a 0xd540bd821d0c0a 0x181c1c784471036 0x2bc048809701ce)) (q (w 0x5fc01486810bea 0x207430740338c16 0xcc2bd8145009b 0x5fc34085f50956) (w 0xce014821d0c0a 0x1bbc06a803f01cd 0x58c2aa85250c0e 0x7ec1b083af0b12)))) (q (q (q (w 0x12ac1aa80330d32 0x5fc34085f5015e 0x182c014821d0c0a 0x21e29080d68067) (w 0x93c30787c30bf9 0xcc12380e184a2 0x182c014821d0c0a 0xd540c685e28067)) (q (w 0x17d410e86050066 0x39e0bf80290d02 0x1834225874f0175 0x5ec3f6852d0e76) (w 0xedc1d785130c1e 0x1a6404b84ab0bb2 0x39c1aa8137015e 0x1a042fa821d0c0a))) (q (q (w 0x2ee019817f0052 0x18343a7817b0d2d 0xd542ec83b1076e 0x1cec2558137015e) (w 0x92412685d9075e 0x144c09b860f0176 0x12ac05786050066 0xa434085f5043a)) (q (w 0x191a014c17f06aa 0xa7402d40338726 0x2ee3e2860e80b7 0x2da073c43d0f45) (w 0xbaa05bc3af0776 0x1c4c2a74145874a 0x5a618c848282c7 0x193a0bbc1df1031))))) (q (q (q (q (w 0x1b4430f417b8d4e 0x64e3578656831b 0x1bf20cdc3bb0f31 0x4e433f41ab8ada) (w 0x4ee09d84a48367 0x71609a832f07f5 0xca0e7c1170d31 0xe3c3c640338442)) (q (w 0x7e61ee87a883e3 0xa52101c1590bf5 0x1f9210dc151045a 0x8743d742278892) (w 0x4e40f68282847f 0xa36287827c84cb 0x102a161c2491029 0x1cac14742d18726))) (q (q (w 0x1832170c14d052a 0x4d429a42fd886e 0x183432e86068607 0x5ac0dc43078c16) (w 0x6e622d848c82d7 0x124a1b1c59f07e1 0x9ac13642a7854e 0x93c12185fc84d7)) (q (w 0xdc06b426d848e 0xe4c0a9840c8777 0x105e04e8706882b 0x1f2220fc4a70fb5) (w 0x12ac10744a589da 0x2c625580b0841f 0x2d20f8c4ef03e1 0x12dc3bb40b58956)))) (q (q (q (w 0x86625582188a13 0x169a1e5c4ab0795 0x2a405f450b894e 0x143e02387d6817f) (w 0xa2289c3950969 0x8843e34515885a 0x18e03182f08a43 0x62a178c12b01a5)) (q (w 0x9920c5c0410266 0x99609c832f0e22 0x1932296c1410811 0x86406b452f8152) (w 0x18c4316848f0a6b 0x15462a884928aaf 0x1a5a2bcc4310c01 0x8d42a3458383b6))) (q (q (w 0x12f41cd42318462 0x124211ac3c106b6 0x7c3ee435b8412 0xeee05683ba8737) (w 0x98225ec1290be1 0x165e0aa82890e1e 0xe6a2d2c1330f55 0xe6e1b88373076e)) (q (w 0x169e0f481ed0bdd 0x181203ec06d00f9 0x18b42ba45ab843e 0x10dc24845758c62) (w 0x170e10687e88b6b 0x66a0edc1db0505 0x76a0cdc5750b3a 0x7dc0d141db84a6)))))) (q (q (q (q (q (w 0x9fc0f282c283ef 0x7242304575850a 0x7427e44cf899e 0x8c611885748bdf) (w 0x1cca299c5650a65 0x8c22b2c3c90166 0x23e09582f1011e 0x8c6216829d0e8d)) (q (w 0x1e42178c30b06f5 0x10ec21045f782b2 0x5c60b888068bf7 0x11ea301c4430ccd) (w 0x1dfa23dc44b085e 0x113c11e464387ba 0x13141b084c101ea 0x3d625b8355046a))) (q (q (w 0x1e5211ac0410fe1 0x341b3464d87a6 0x16a4292809701b2 0x34a006c59f0ce2) (w 0x1f7a005c0d70016 0x9c21b3c2370466 0x18c424786ef0016 0xfe2327c5590aba)) (q (w 0x146c2ce80d700ea 0x35a03ac0af0f7a 0x1bbc109800b0bde 0xc9c2d485550a4a) (w 0x152403a83b705c6 0x8dc11981dd0a8a 0x12ac3c5827f0506 0x743604075815e)))) (q (q (q (w 0xedc00580d7064e 0x123c33b86ef0426 0x15742af86310f7a 0x12ac3c580750ab2) (w 0x1743034075815e 0x1c9435843278be2 0x1fa22f7c6370a0e 0x12dc3fe465b803a)) (q (w 0x1dcc3af466784a2 0x191a335c5d50ca6 0xd5434c4647870a 0x18042bc88048cff) (w 0xbaa345c6c50c0e 0x9121efc3e507be 0x9162fc859b0232 0xf9627184410a25))) (q (q (w 0x1d921c3c3870815 0xf541c34513875e 0x8c41b1438789da 0x113431043638652) (w 0x8743e042998532 0x53423a44ed89e6 0x18861c2837a88eb 0x15d4357c2370585)) (q (w 0xed61da83248aeb 0x1bbc10b80390b85 0x123c35f80d70016 0x24404b80008b87) (w 0x10840ea84708003 0x10ec3a941d5884a 0xb6c02f835288e3 0x8c40d546b185b2))))) (q (q (q (q (w 0x91c35141ab8652 0x1b061e682bc8d47 0x1ce2342c11f0d09 0x12741b944e989d2) (w 0x149404746d1892a 0x126c02d408f8ac2 0x29c181405b893a 0x10341e783388607)) (q (w 0xe3c27284070a22 0x132433286de8673 0x1b7e11c812b0ccb 0x1bf621d82b30ea9) (w 0xd7a2dac4f10b69 0x192e33886290c96 0xfca0c4c4fb0311 0xdea1f9c3b70636))) (q (q (w 0x35a18bc421062e 0x742010c0390042 0x113c26441d18576 0x12040c3423b8476) (w 0xa120c3c37106e6 0xdf2142c239025e 0x126c25f444f879a 0x12fe091879c8903)) (q (w 0x13227dc59b0cc9 0xa0c0e4825308f6 0x8dc2b085c50a8a 0xfd433c85a90b46) (w 0x439781370fda 0x24427e86370e4a 0x1d9c338835506c2 0x4dc39386090776)))) (q (q (q (w 0x1362d485250712 0xb3c18d80230d11 0xa7421885e30e3a 0x13430380470e3e) (w 0x168400685250d76 0x3633881370b52 0x17c2026c3b90e79 0xc9c2fa431b80be)) (q (w 0xb7a332c139026e 0xc3c37e431b8636 0x17ee2fd81d505ca 0xe7418682f505d5) (w 0xfe430c871e861b 0x1fe42eb836e87f3 0x10fa2ebc0af0c5a 0x19e6203840d067e))) (q (q (w 0x15e4344c7d50c11 0x17c4022831909d6 0x18041a286070696 0x1ce430747078066) (w 0x64e2cd81928e13 0xe9c2b1870b8b56 0x1ab41d7843f0c1e 0xe4c33c870705a2)) (q (w 0x181a080c1470202 0x183c284843f8876 0x51c16886ad075e 0x13ac3048393096a) (w 0x181c22587048cf3 0x183425b87078876 0xe4c25a83550202 0xa32387c4eb0c12))))))) (q (q (q (q (q (q (w 0xbac0f483a50b36 0x129418782470c0a 0xbd422584d90486 0x1c3c30783dd080e) (w 0xa430086790632 0x10ac080860d028e 0x13ac3048393096a 0xa362f285c08487)) (q (w 0x183c2e281690d59 0x112c26486670bba 0x17962b385f082d3 0xcc419a86070d8a) (w 0xe9432482eb05a2 0x4043068147074e 0x183a19ac2430d02 0x10540fc83190c2a))) (q (q (w 0x10bc0b4859b066a 0x1a040f483930896 0x90c2d581010c1a 0xb9c1d3822a82d3) (w 0x14441d082ea83f3 0x4403580e9095a 0x54c1c980ff01fa 0x1fec3034011813a)) (q (w 0x74433e86fd0c12 0x185417585db0632 0x441d383a50982 0x112c1c9822f0b36) (w 0x199c21781e9096e 0x4bc2f8406b83d2 0x94416f8281068e 0x14ec38a85f90036)))) (q (q (q (w 0x10b42fe8607028e 0x20602a80290102 0x45408c86b50bf1 0x13ac2fe824f0502) (w 0x3a2040c0810c12 0x6642f8801902b6 0x15602a81d903da 0x17542b086530101)) (q (w 0x12dc22584c30bc2 0x54c35a405580aa 0x180434080550b36 0x1e8c302839300d6) (w 0x166c406801080ab 0x172c2b0827d045e 0x1a040f4826d08f6 0x24c3b784b508b6))) (q (q (w 0xe4c02a860f09ca 0xb32008c7a30c0a 0x17c418c84bf008a 0x1b143e682d10af2) (w 0xaa401783790c0e 0x36c12787530192 0x4042b186010bfa 0x44306803309de)) (q (w 0x181400180050726 0x15cc30440118f46 0x1ae32985650f42 0x1441d780310e15) (w 0x156425f85f10f9a 0x17f4307824f00d6 0x4042b187c50c02 0xc1c9803309de))))) (q (q (q (q (w 0x1ae00887a30c0a 0x15603580550c19 0x4542cd809d01c5 0x172c2b0828304fa) (w 0x9b415f847b00ae 0x116c340875303d2 0x1dbc31c84b50a42 0x15430784e50126)) (q (w 0xe4c008806b0c1a 0xe3d186050006 0x1404e81f90289 0x15625780028023) (w 0xd2c07480170105 0x79c2f8815b00a2 0x7641c980330c02 0x15e21e8600802f))) (q (q (w 0x5c306806b83d2 0x1b141b240178006 0x206046809d0b36 0x17e40b480930021) (w 0x1584307828509ca 0x15f419685cb0c2a 0xe4c07480510be2 0x2043038055002e)) (q (w 0x5e001842b0896 0x17c42cd828d0af9 0x112c00b815b02a6 0x1bd414240178c0e) (w 0x5c2b1860c8103 0x1542b1401780aa 0x68411482728193 0x18540ec82950526)))) (q (q (q (w 0x106c26c860f01b7 0x10ac0e8837b0022 0xd5402d87048023 0x44074c60900b7) (w 0xe4c30380030856 0x1834225816900aa 0x13cc16883190192 0xfb400b86a90c0a)) (q (w 0xc21580e88023 0x195430840558896 0x3f625b80e98c3a 0xc3402a83870c1e) (w 0x3243068011075e 0x1aa427981690bfa 0xfb430380170c0a 0x45427d86a88023))) (q (q (w 0xc21d8010802f 0xfb40a980168023 0x15621d8002802f 0x104c064c4a10e09) (w 0x12dc30885db083a 0x1b1430380030856 0x1f52097c44b00aa 0xd0430485f1008a)) (q (w 0x10341e783d50632 0x4bc30784e5080e 0xc2158393002e 0x112c02a86070022) (w 0xc17e800300ae 0x1b141a085e48007 0x5c19c840d0c0e 0xe4c25a86810896)))))) (q (q (q (q (q (w 0x1d2a008c60d09ca 0x112c2cd86e5093e 0x1b14022850280ab 0x112c00b83390c0e) (w 0x15e30787c50c1a 0x4be0ad83410819 0x12ac05987170ad5 0x1b1418c804505a6)) (q (w 0x1aa419c840d0c0e 0xa4300839307da 0x180402b84e50856 0x10ac09785f10052) (w 0x13941c987c50022 0x16a008c6090c1e 0x183421f80578896 0x16e304842b086e))) (q (q (w 0x12ac05980551039 0x1e8c3028119049e 0xe9c2fc860900b6 0xf642fe82eb0022) (w 0x183c1ee83cf07aa 0x1c1c3064011875e 0x441aa84b7086e 0x2cc35b861e80ab)) (q (w 0x5a43d085fd0bd2 0x181400884a7075e 0x1561fe80550f46 0x17f421b80e90c19) (w 0x1c2c25a84b707ae 0xbac1d383af0022 0xe4c1fe839d07a6 0xbf202ac0550c12)))) (q (q (q (w 0x13cc0b485fd01fa 0xebc0c986050f46 0x114344405b8022 0x15e417585f1079a) (w 0x181c18c833f0696 0x1a4c300840d0a22 0x1541c9803309de 0x13cc302405582a6)) (q (w 0x3f42fe81690d06 0x18442ea8653075e 0x12dc02d80550c1a 0x166c04040118022) (w 0x17c42fc81ed0896 0x101c302815b02a6 0x1834008839302ba 0x166c0f6808080ab))) (q (q (w 0x56c0a985f10bf2 0x16e22583ed0d52 0x18a4209843b0d89 0x120c2f985c10936) (w 0x10ac306844b03da 0x10ec1a840e98632 0xe4c25a84d9061e 0x39c0f586008233)) (q (w 0x181408c860f0c2a 0x10ac22585f101d2 0xbd418c8393096a 0x44306805b05a2) (w 0x132c06d40e780aa 0x12d421581690896 0x16c16883190726 0x106c08640db8022))))) (q (q (q (q (w 0x12d421584d900ae 0x39c1a386070726 0x44306805b05a2 0x36c035860480af) (w 0xe9402b860f0c2a 0xb4418c80e70682 0xe4c25a842b00b6 0x183422580550022)) (q (w 0x16e18784d880af 0xe9430a82eb0c1e 0xb44122831905ea 0x10bc00b81e9049e) (w 0x17f402b86810b56 0x1834008844b02d2 0x1562b1801780aa 0x14e40b784370845))) (q (q (w 0x18040f38579008a 0x122c17f81b0808b 0x181c2208345080a 0x194c268845b008a) (w 0x12a425b82830ab2 0x93c384860103ce 0x17c402a85ab0246 0xcc08087cd0bfa)) (q (w 0x5e0088393002e 0x3f2019c0b906f9 0x182432c85fd0792 0x1834272860f0066) (w 0xc008801709de 0xd5438240458726 0xcc30484b70896 0x13bc30684e50c1e)))) (q (q (q (w 0xe4c0018011002e 0x15e04d80e480ab 0x15842f885a70509 0x17f42f085010722) (w 0x17e42cd86170b16 0x17ec15c800700ae 0x11402a86070876 0x18140198609096e)) (q (w 0x1834272860f09e6 0xc008801709de 0xe00b84ad0726 0x19842e0849b0e91) (w 0x1ae2008c44b08f2 0x75c0d14017808e 0x37419b82ea8067 0xd0c03f40458922))) (q (q (w 0x4f423582eb00d2 0x3040034045808a 0x15e1be80558186 0xbaa035c35b0be1) (w 0x1bea03fc333067e 0xd02061c167012e 0x36e203840d079a 0x36c1d2864d0cdd)) (q (w 0x1b7c2fc40db82ae 0x112c41085f101b6 0xf8c34a869a81cb 0x36c2fc859b1036) (w 0x112c36288210be2 0x181416080030bea 0x16640a2840681cf 0xf5c0a080e989c2)))))))) (q (q (q (q (q (q (q (w 0x4661ea87388203 0x1b1406b85d3059d 0xa0c2ae86bb091e 0x17c402181330582) (w 0x95400185f501b6 0x1a5a091c1010bfa 0xc74338872906ae 0x21c28e855d0646)) (q (w 0x29c36280d70b86 0xb040f181dd0952 0xc2fa80430266 0x4042fe812304aa) (w 0x46430780db0be2 0x10e30280e70c1a 0x101c20683cd00fd 0x17e42cd8792810f))) (q (q (w 0x183408c860f0086 0xc2fa860501ce 0x45c05380d68087 0x113c03f84750bfa) (w 0x17d2073c0030bea 0x17c2080c00301ae 0x45c09485fd0f96 0x39c04f8101022a)) (q (w 0x19ba073c0030bea 0x13840748087079a 0x19c434d40e982b2 0x3a42fc80e70a3a) (w 0x17d410e8601008e 0x17f2073c0430006 0xf541eb860f01fa 0xd42074c60d075e)))) (q (q (q (w 0x102c2fb83a705e2 0xb040ac80db01d2 0x102c0af85f081d3 0x189a07ec319065a) (w 0x5643ea8319101a 0x17f405480d10bf2 0x18342168093094a 0x11c272829d0f8a)) (q (w 0x24e1aa80030bea 0x17f43f185050a39 0xa74216844b0f4a 0x34641085f1008e) (w 0xc6434583770dd1 0x112c049860501a2 0x1f14306842d0582 0x5fc00185f509ca))) (q (q (w 0x3f440d84fe8127 0x394154860501d2 0x24c30483d50c42 0x17d43e2860d008e) (w 0x24e272829d0006 0x12d4304821d0085 0x24c300843d0052 0x13943e2860d085a)) (q (w 0xe0c1ea87208087 0xe3c23985fa8127 0x181c068c2b50876 0x3a615a85fa81cb) (w 0xb0436280c90591 0x3f4225842d0eca 0x12dc27984cb01ca 0x45c35240c9870a))))) (q (q (q (q (w 0x17c406d85f91036 0x11c16086c50ace 0x112c11f86010bea 0x13cc00184cb01ca) (w 0x3f61eb85fd070a 0x4061c280430c0d 0x40608084ed005d 0x124c24881b70065)) (q (w 0xa430440338452 0xd2c25e4117870a 0x19f424b835e8233 0x13142f385db09a2) (w 0xa4c11782470a0e 0x1542091c4b7052a 0x1c1433884490b3e 0x4a614e84b706be))) (q (q (w 0x17d40a486d70d3d 0x18241df838d0bfa 0x4a424b83550cd2 0xa7422d8123022a) (w 0x12d410284b70ee2 0x42094c4f10886 0xebc1b1412f88b6 0x125c339414589b2)) (q (w 0x12d20a3c7bb07ea 0x10dc3b8415385fa 0x4842e785fc82b7 0x12dc2c0415d8be2) (w 0x5a61aa875882bf 0x17c20c9c3890b0d 0x4540928241031e 0x2cc08d85d90bf2)))) (q (q (q (w 0x46e13486230bfa 0x17e440d812d02d1 0x1b2c2fe41698bea 0x17d40b480bf0236) (w 0x99c3ba411b86aa 0x46c305419989ce 0x18240cc822d09ce 0x17f411a85f08237)) (q (w 0x5643218601031e 0x1654292811b0406 0x66411684e70c3e 0x46e30485f5015e) (w 0x5cc17180b104e1 0x18cc06181bd0c62 0x104217851d0a36 0x17c4306811d046a))) (q (q (w 0xf1c1e1860103b2 0x80c16a877b03fe 0x182c12382630bfa 0xebc05b84dd0efe) (w 0x17d405784ab0236 0x18240cc822d09ce 0x2cc25585d88187 0x17c413485fd024a)) (q (w 0x182c0c7828f016e 0x8b4061800302a2 0x182427383550332 0x30e36183f08167) (w 0x10cc19480470fa9 0x187a08dc5f50c12 0x11ec2df862d016e 0x8b414840b783b2)))))) (q (q (q (q (q (w 0x1dc422d846f016e 0x4fc13480af0876 0x12ac2fa80bf0bfa 0x46c303860906aa) (w 0x2cc10f821d0c02 0x6c15240b789ce 0x1a4180833901fe 0xf3c1758341074e)) (q (w 0x6e105845709ba 0xcb43c0837708f9 0xce208dc6070d8a 0x7f42f8811b101a) (w 0x17d422d846d0036 0x18042178473043e 0xa440ec844b043a 0x139c26d84e702b2))) (q (q (w 0x6e05980b70c16 0xaa42fe811d06e9 0x10a402083af07ba 0x11bc37885f109be) (w 0x139c148801b03e6 0x17d4057821d0c02 0x5640598609043e 0x8b200dc0b70c16)) (q (w 0x6e273801b0eea 0x2c408dc20d02e1 0x146c0b386310e46 0x47411a81890c66) (w 0x2bc25581eb0082 0x84c08d87228083 0x59c2b7803c823b 0x1c8c058811d0946)))) (q (q (q (w 0x181a01ec0af0956 0xd40238083068e 0x1154002816a8107 0x3e41d283a701e2) (w 0x604045400581fe 0x18c41098723007a 0x35428e851b0c52 0x19c0418005011a)) (q (w 0x17f40d280410be2 0xa2413182690c46 0x2bc2558247050e 0x564304821f0bea) (w 0x2cc10e8601085e 0x11cc05b860b0896 0xf7a002c81d0036 0x1cec263843701ba))) (q (q (w 0x1400dc4e708c6 0x5442e6821a807b 0x15543d8837c8083 0x127c24a85cb075e) (w 0x4942f984830dee 0x98c36385f1065e 0x182c2e385fd048e 0xe3425a842b0202)) (q (w 0xf430680050896 0x9d42d5804103b2 0x1de4147408389ce 0x544020808309b6) (w 0x10627382750b56 0x136a041c44b08fd 0x168c2e2808308b6 0x5542f8832f038a))))) (q (q (q (q (w 0x1834273822d051e 0x1042fa81d9007a 0x184c00281010c16 0x1d742e4408389ce) (w 0xfa42fe812108f6 0x1fd422d84dd075e 0x139c041821d0c02 0x404305803d0c1a)) (q (w 0x76402085f5000a 0x71430c83028107 0x1b1c2fe86010be2 0x20c13182690d1a) (w 0x404305803d0c1a 0x20e02085f5000a 0x1c7c303817f005d 0x29c080860b0242))) (q (q (w 0x22e00280410bea 0xca4058c02f0c0d 0x14942d483fb0167 0x5fc01e860d0116) (w 0x14080860b0242 0x8b2045c0410bea 0x4fc26f829108de 0x22c2fe826907d2)) (q (w 0x22e041800509ce 0x1b7205bc3890cd9 0x181c06ec2310b3e 0x1bb42fe8121016e) (w 0x20c0458601043a 0xf430680410bea 0x139c00281010c16 0x4422d8144800b)))) (q (q (q (w 0x1b143038329085a 0x6c3064011816e 0x182c2738011007b 0x1b1409740118202) (w 0x10619482c1028a 0x6c041c60d0866 0x1804080860b09ce 0x64c30340118022)) (q (w 0x17f2008c4e70022 0xed200dc4e70b8e 0x18dc2d4823b0a92 0x95c12d851d0a4a) (w 0x6c05386ff01a6 0x87c2fa812d1036 0x182c00285f90022 0x1822008c03d0202))) (q (q (w 0x183200dc0110a1e 0x45c01ec7c5085a 0x1624292801b0c02 0x32c31a8179072e) (w 0x4430480050bf2 0xf4014401b8c0e 0x18043e28082807b 0x17d4001860b007a)) (q (w 0x182427386070036 0x2bc33f401b8022 0x182c2fa881b025a 0x17e400d838f072a) (w 0x6e0088609000a 0x17f41aa881b039d 0x182400285f9094a 0x20e00185f50022))))))) (q (q (q (q (q (w 0x18241aa881b0d31 0x2bc041408b8bea 0xc2fa80110c12 0x10430340838c16) (w 0x139c25a842b0876 0x2bc096808a8083 0x20c020821f0bea 0x182400d87c50c1a)) (q (w 0x1600285f90022 0x177c260881f0989 0x142c331825904ba 0x2bc0e980f303f6) (w 0x17d425b82750772 0x1430784a9043e 0x96412e823c8023 0x84c08d82168037))) (q (q (w 0x6c30d85ed0aaa 0x12dc26084c508a6 0x180413a866b0952 0x1430784a9043a) (w 0x194c00d84d28083 0x18f4370859d08a6 0x104066808387ea 0x12bc04a8091012e)) (q (w 0x87c2fa84b704ea 0x106002860f0952 0x20e25484b70105 0x12dc22580b30c75) (w 0x1d7c32986f28117 0x16d4249845b0892 0x13c4002860f086e 0xc6419585f10412)))) (q (q (q (w 0x104002860f0952 0x61410884d28167 0x149429f865301aa 0x18ec2d4859d0822) (w 0x15e405983f10d7a 0x87430084b7008e 0x183c254821f0bea 0x8740588041000a)) (q (w 0x1832020c0110c12 0x183c10e80410116 0x1060088609000a 0xad430386c50ce9) (w 0x6c268408b8552 0x192c283865302ca 0x15b42b58579002e 0x22c30386c508b6))) (q (q (w 0x12bc1bd802f0ee2 0xebc25484b704ea 0x17d400886090082 0x183c10e8601043e) (w 0x1e5c24c4011800a 0x112c36284128083 0xa6c2a085bb08c2 0x177430840b18c0e)) (q (w 0x117425b80b10b5e 0x12dc266863a8163 0x854118854e8167 0x12a405884a30166) (w 0x112c303832908be 0x2c41d9863a8163 0x181c194844b096e 0x56c30680050c1e))))) (q (q (q (q (w 0xaa40d540b188b6 0x2de30384290167 0x3361d783b90219 0x10ec058816f016d) (w 0x116c0ad860d0ee2 0x112c27b81528163 0x12dc3fb85e6816f 0x4405b80050c1e)) (q (w 0x13c42d840f184ea 0x1834020866081ff 0x1d7c30483af01fe 0x2c405b80f10f7e) (w 0x183c25b82750952 0x1832020c011000a 0x10ac25a84f1085e 0x4a020c0110082))) (q (q (w 0xacc17b87b9033e 0x181c3b885fb00e6 0x44002842b085a 0x4e23980410c02) (w 0x182419480e90c0d 0x1dc422d80290cc2 0x11cc30784b7087a 0x10430080050896)) (q (w 0x110c25a40138026 0x1804009860d09e2 0x17f2008c0110082 0xd540b480bf0dda) (w 0x17d430483b9094e 0x183c303868f0712 0x51a009c011000a 0x48c2fe8115077e)))) (q (w 0x56c2fc845b0dda 0x1430786c50252 0x87410280130582 0x8b42fc401389e2) (w 0x1eec08a812d0522 0x17d4278845b08ce 0x1430784a9043e 0x83)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652782518278),(1,1843353),(2,2089153),(5,1261025489527685125),(6,1032548688473911959230142029849),(8,14497095777),(9,132504104542305),(10,8560262142083443769477),(11,3578997150458598105113),(13,4685761259737088098332),(16,10330505465492771381255),(19,84929621543246900267909127),(20,11342250071),(22,1860020734118772743),(23,14430052520),(24,65287787225962336325009542),(25,77380144830929270763659440),(30,140199074652233),(32,596759339374574264692291412062),(33,140202833805385),(34,5192893615759504292617379560792209),(36,21763284370875673674326020),(37,70125667467947571359654023),(38,572010484828962848),(42,118208171532420),(43,999917878961758340),(45,1153061707239268559),(49,70620673229266664238827656219510046724),(50,56825417187140972093513861),(53,77380144857964063808299024),(56,72845418376549429549342860),(57,13356032097),(58,29319661151891645735837713),(61,7416352313389977116820),(62,62870046294216368882516103),(63,132506252427473),(64,3984789486885612527633),(65,4685909895567422783516),(67,77380144799410672119767200),(69,1477298888632508441),(71,1072090228573827342446524284934),(73,140202833797321),(76,1033125766064871882756),(81,1842020078028251140),(89,109408991060041),(90,1540278906820042759),(92,118207768879236),(93,1974398),(95,4353868498393568108569),(97,549492487162036284),(98,711653963477475462),(99,67076048257044),(100,8302034750497027514481),(102,972886379686797407),(103,2398355979149968146454),(104,1144038014840283249),(109,9445746394417134280849),(110,62128917127200),(111,89464347903039054343880729),(112,123707809341503),(114,1144038014839562312),(115,633898146196754211054853881929),(122,69792177936195085240416358085408800814),(123,14020921676782513930262),(126,8302039254096654884977),(127,132505648242872),(130,26125390024826175387184786943403835493996145197060),(137,70125630574459423940616337),(140,8892344068345342173209),(157,55616823417928518548504709),(174,633883637574020044201172082704),(175,23690469489),(177,20871528516),(184,2140020493476518051844),(187,111225861386506744799698991),(189,28790415380),(193,10921224649951651635236),(195,33618351529817106149593891118894080026002034335766),(197,19647332181198187853430801),(198,1715936335523143702),(205,53332152950815),(206,216057927548972),(211,1711543784623677472),(213,62128917127238),(216,9445818464106941382860),(217,4169450606599229415441),(218,3837292106486395731976),(220,9445818463007429492847),(221,170427591024662),(223,1261030437799796743),(226,1585329197751148561),(230,1715930838636183620),(234,1144046262318383302),(237,11806488200064071442464),(247,2271751207637107473949635981131780),(248,1085491220154228896),(251,1085469776657350801),(253,531476438914875412),(263,170430141087763),(265,170428463366166),(268,12618969110132251762695),(275,9445818460804647592017),(278,106115557081245),(280,27985322057),(287,140751985451177),(303,8523538463),(304,106115691282591),(306,508960088569397265),(309,140200551743647),(311,69824491782164),(312,224851335888900),(316,572010484829044801),(332,1711554782961442889),(335,3320765254175459262470),(337,70125667467949770584162437),(339,633898146455008624239571419312),(350,122060287959175),(353,222105711403052),(368,77379554359467531004354719),(369,224306412503116),(375,229256362385485),(376,999917878962168015),(377,8560262140434176327816),(387,101162586734664),(390,14967087313),(394,549492487161913373),(395,1044953875235856582),(397,70125667467947571225632784),(402,15054128493344745799712),(403,84121834029072),(412,1148541614803198112),(416,123709689569425),(427,22817759305),(433,62128917299273),(435,38386900045993434497392686),(439,1540282755446259734),(442,28412966809682178847457288),(453,11806353092076257017881),(461,56826890384325049247278468474989518852),(469,15034196124),(470,12986944728737324933137),(477,10330568516987066195975),(485,436896998114205727),(493,77379554463060768935116959),(495,140202699579596),(497,14020011941958183780372),(498,1148550409621012633),(505,29319661214948090383171606),(508,240188780329932554224498057238),(523,66497856775238581711151237),(524,1603343596730744868),(526,3449189),(527,1720444884026613847),(540,1148550409419563174),(546,77380144848953015792959657),(551,1013430327178879126),(556,77380144655277889709932703),(568,110514207522950),(573,1657386792661680169),(576,1603349094288883773),(583,3449113),(605,208914457526331),(615,7748786679091591310113872567451711),(618,1720444884026638398),(619,1950081180787482629),(628,140203907621086),(634,72846082535910471569236125),(636,65288783422205408773849233),(637,5755893117133263282208),(638,218254266122244),(639,2951807853053796843528),(642,229255423000644),(643,27984953404),(644,69825297309769),(645,572008835561537558),(646,22885007420),(649,118761684983879),(650,92916316561481),(651,3318029),(652,12544177828371932307477),(655,77379554463061318959366301),(657,3514649),(658,3547417),(659,14906410399176231034912),(660,3318043),(661,3547423),(662,77379554490089513994674333),(663,314473646569808295661580574745),(664,2140029502325107515398),(665,2679079),(666,846844688952788753830834782215),(669,65289410679057909577621637),(671,3547433),(672,222657145061452),(673,3320765255824928464902),(674,217707194990636),(675,222105241501740),(676,224854020571180),(677,508960089106251808),(678,28723593329),(682,3547447),(683,127254679916875366172639239),(688,3547457),(696,3481929),(698,14906410425564845826080),(699,69825498636361),(700,11275149385),(701,572008835561562137),(705,222852783929048799819505958953),(709,208915397484604),(711,486442091439161376),(712,4169256928723025002513),(713,7449665575),(715,515041394061004089725539197070),(716,77380144799411770892746909),(717,10469515325),(722,10330505479785952755729),(726,210562987049040),(729,132506252411064),(732,1765472634030112814),(737,8539186619051808409648565670060054),(738,3481969),(744,12987016787980630630425),(747,1860114195761782809),(748,35666890770368059538669590),(753,22817685577),(759,126033837460080916123099182),(761,4501514520123631337520),(767,1324092927747874822),(769,1148550410627645609),(776,25502367857),(778,4685981960860726853680),(781,1720444884563509310),(783,1540295950055694358),(786,4685909895567288565780),(788,3416421),(789,1148536666665377990),(790,3383639),(791,2810185),(792,3383607),(793,2287567419519688425480),(794,10469187605),(795,3416445),(797,549498534677430352),(798,572016532814282784),(799,1261055726567235604),(800,486424497910841376),(802,1589840493758890006),(803,1085491219684327593),(805,1878058224117645348),(807,1012731972786175981024968884230),(808,999917878961758361),(809,3383679),(811,25502408764),(812,87421443301508),(813,17531121683046729601064964),(814,132506252288184),(815,11438134387407160565782),(816,4501514521223411597392),(817,129661980063564547953467413),(818,617046480096075809),(819,572019279445590064),(824,3416405),(826,12101392913613734617113),(827,3514721),(829,118761685852310),(830,3449173),(831,391830761445179412),(832,12416393256),(834,4685864843627156725785),(835,4169455102501000265774),(837,1477290640215244825),(839,14563876936),(840,67101249760377172994998414),(843,3320765255823988736044),(844,369312763308326932),(845,186921875906585),(846,4685909895568496525343),(848,306262368525139988),(849,140754601893951),(850,306262368525123592),(851,3514709),(853,4686004472810677190688),(855,222105711403069),(856,39881545947237950569739523907477078185),(857,571992890965196832),(859,3449175),(861,3449161),(862,31435650401713008532815880),(863,3449143),(864,1013430327178879111),(866,1638469),(868,218254736023556),(870,38387896309796550079922208),(871,69825498578975),(872,1540298698364862486),(873,3514711),(874,11474406286437630132246),(876,9445602264932790042685),(877,549492485215731741),(878,1585329197751541792),(879,4169450585154994282521),(881,1396180761241239574),(882,4501491978483175751712),(883,1711434936193916973),(885,4501275787556636753928),(886,9445602261634255151261),(887,1396180759831846931),(892,34156139369260888378179616),(894,972891882614522057),(896,1148538865956675741),(897,122060287959063),(898,67077457723465),(902,12618104419006816870422),(908,905316444572688532),(909,62870636594536924620849285),(911,10330505466592283009046),(912,122060287959241),(914,25501900859),(915,1261030437799796741),(918,1589788262325731336),(919,1819489987478298665),(920,29319956398883712532529156),(922,77380144655278989489987729),(923,69823350931488),(925,17114734814),(927,1783495277937418316),(928,1720444884832075838),(929,257506036793998641153001570312),(930,29319919473846178935898120),(931,229255758544964),(933,35665710034617308497051670),(934,25502253147),(935,62126769414176),(936,8560262138234951237764),(940,436900846404632596),(941,14056991008397483425854),(943,1720444884563640414),(944,17114734687),(945,1441187618108055584),(947,3416141),(949,1148538315999994054),(951,17114710248),(952,15973810273),(958,1044953325010231492),(961,77380144848956865694474416),(962,140752589496504),(963,11843341167911821164566),(964,22817611796),(965,4353868500592926916630),(967,12618104419007622332441),(971,14899929289),(972,1585320401457127455),(973,1585320401456848921),(975,118211258949768),(976,210015244501057),(978,77380661308242536426627217),(979,14497161351),(981,10330505461644010897425),(982,1720444883154165825),(987,72846340934460285912645768),(990,1860038328989499417),(994,2089201),(999,1540278906820018201),(1000,8560262138234951344264),(1001,972895730300788883),(1002,468422195371646984),(1004,208915397091373),(1006,2878016373705731522564),(1008,1715907196317302832),(1011,1697280620208058318852),(1013,1033125767164584837124),(1014,1783478785128718412),(1015,224851805773830),(1023,1261025489527668755),(1024,10920940901734449225736),(1025,1842033274382549031),(1028,1441214007528112173),(1030,123709890871453),(1032,208914457567291),(1033,1837538475210555468),(1035,115457101795695841719599151),(1037,10470227989),(1038,2089072),(1040,508946894429560849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1323661,get4 s1323661 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1323661 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15e436283190d79 0xb0427880410922 0x17d402380110966 0x1060098601043e) (w 0xfe40d6812d0035 0x2c625b863b0186 0xcac2f882090081 0x4c30082750162)) (q (w 0x14307821f0bea 0x131410486d88083 0xfd431b85f1022a 0x186c32285e7075a) (w 0x17d427884b70082 0x1430784a9043e 0x8bc39a85f08083 0x18dc33b84c5075a))) (q (q (w 0x183c25b85e70bd6 0x6a058c4f1000a 0x1d1400dc1ad012a 0x17c409a832b0c7a) (w 0x13c413a822f0e6a 0x134c0098601008e 0x10405385fd0162 0x12a425b821f0bea)) (q (w 0x1aa05bc0050c1e 0x2dc06183190656 0x17f4058875f08b6 0x13c425b8041014e) (w 0x87c2fa80110966 0x106002860f0952 0x1cfc38f87270d91 0x442035c32107de)))) (q (q (q (w 0x8b4022806f01de 0x11610481490e6a 0x17e402281350be1 0xac4165406f825a) (w 0x2843f7829f0ad2 0x1aec38f80d9037e 0xfec2d485a10a4a 0x1baa058c0470656)) (q (w 0x1cd4022822f0c6a 0x17f403780b10be2 0xebc1df83b3077a 0x12cc27884b70082) (w 0x1430785770022 0x180410f85f5008e 0x11240dc40418026 0x18dc32984c109a2))) (q (q (w 0x11625b851d0a36 0x1c407c80ef05d5 0x206c39f806705da 0x36439386c9011a) (w 0x17f42fa80470e3e 0xd0c175406f877e 0x1c408580ef0b2e 0xa2c144826100ce)) (q (w 0x13fc154838080e3 0x27c05080ab053e 0x1c407c808d01aa 0x1bc09685f900ce) (w 0x11c16083ed072e 0xecc1d7828b050e 0xefc2fe8261077a 0x91c144804500d6))))) (q (q (q (q (w 0x13c425984a90082 0x4c300821f0bea 0x116002860f0022 0x1142f881350161) (w 0x4c30083b3077a 0x183c2bb821f0bea 0x89c1f84045800a 0x17ac31b86770982)) (q (w 0xa24022861b0bce 0x12cc2548041048e 0x44002860f096e 0xcac0ae404189e2) (w 0x17d413a86bd0106 0x183c2bb8609071a 0x1162fc8011000a 0x4fc22c81f50459))) (q (q (w 0x1141df85fd0dda 0x1b1402380170bf2 0x18241c685f50af2 0x44002860f0aee) (w 0xb04009860109e2 0x8bc39a40138082 0x4d42ef85f1098a 0x142c2ec8663048e)) (q (w 0x2fc2fe80af03f6 0x18241dc84a706aa 0x181c34783890bea 0x183c25b84f10026) (w 0x1982009c011000a 0xca41b184cd085a 0x4c3068687096e 0x14307825904ba)))) (q (q (q (w 0xee4057818c802f 0xe242fa86090982 0x1a1c00b86070d1e 0x4c3068011096e) (w 0x183c12e82590952 0x19c407a4017800a 0x198c2c686b70bbe 0x182405781fb0c3e)) (q (w 0x181c34783890bea 0xecc0af83f10652 0x10612e82590952 0xc7c1de85ad0ebd) (w 0x5a022c4a908ba 0x183402282750082 0x1430780110026 0xee4057850a802f))) (q (q (w 0x1532020c6090bea 0x732022c4b70d4e 0x10b42f186110942 0x12dc16086c50896) (w 0x4c3068045808a 0x102009c0050c1e 0x4c303868f0712 0x44002860f002e)) (q (w 0x130400d84c48023 0x2bc2ea81fb0a16 0x12dc13a843b0bae 0x17d4002860f094e) (w 0x4e008860b0006 0x183c00985090c0d 0x11941754013800a 0x181c2bc80e6802f)))))) (q (q (q (q (q (w 0xe1411f80ff005e 0x6e008860b09e6 0x6c30680fd0191 0x1430780110c16) (w 0xd5425b87048037 0xbe225801b0c12 0x1e1430380050c1e 0x106008860b09e6)) (q (w 0x14307802f0c19 0x17c40f58614805f 0x102c18c83470896 0x10bc0178607071e) (w 0x1834020821d0c02 0x17f40a683af09e6 0x6c30480130792 0x4430580050c1e))) (q (q (w 0xe9400b81b0805f 0xdac06a881b0b32 0x10242928571059e 0x178c18c85890b0a) (w 0x10c41aa83af0faa 0x1fba00bc5f5008e 0xc00b4041855a 0x5340f886c50c0e)) (q (w 0x4c1d783c90bfa 0xbc21b801b0c12 0x182c002860f09e6 0x464350406b8022) (w 0x17e431a8033015e 0xb8410284f50526 0x1b140358601043a 0x5340f880030bea)))) (q (q (q (w 0x4c1d783c90bfa 0xbc21b801b0c12 0x182c002860f09e6 0x8c3f540058022) (w 0xdb4007c61f001e 0x19c4316836106be 0xee41f8859f0b3a 0xefc34e401186aa)) (q (w 0x10b422585f28027 0x18342f8860703da 0xbac03f83410662 0x181425b82f50632) (w 0x206c063401b800a 0xc00d83a50b36 0x6e0028605096e 0x13142f0852501a5))) (q (q (w 0x166c40d809f0256 0x17d41d2837d0bf2 0xbaa011c4b70006 0x6c304802305e2) (w 0x1430282f5061a 0x16442f8401b87fe 0x100c0f883470c1a 0x183c26e82470b36)) (q (w 0x4ac200830d0036 0x1430283a50bf2 0xf8a011c0030bea 0x1b14306842d0896) (w 0x177c01186070f8a 0x206c1aa83610d4e 0x1430283a50b36 0x182c00d860f0006))))) (q (q (q (q (w 0xbc02d82ea805f 0x183c20082f5061a 0x18aa017c60b0036 0x8c30340338616) (w 0x182401982eb0086 0xffc00d860f005e 0x1daa00dc2f50c16 0x1cec1a64023856a)) (q (w 0xbd41868023005f 0x8e174801b07da 0x155431b865f0981 0x12ac1b985950b1a) (w 0xc405785f48067 0xeac1aa8033013e 0xd4c22582d70f4e 0xc343e2860d069a))) (q (q (w 0xaa400d83ed05ea 0xce011860905d2 0x11c405782210be9 0xa5c0b140438f4e) (w 0x5bc0be86b10426 0x1e9c21d8043084a 0xfb417a87c5069a 0xba41aa82470036)) (q (w 0xc3426e84d903ae 0x8e01980230c12 0x1364242843b0699 0xcc01184b48067) (w 0xbd400d83ed05d2 0x4dc03a4023861a 0x18241c4802e8067 0xe543e2834c805f)))) (q (q (q (w 0x10e00d83ed05ea 0x103c26080af0cbd 0xbc1aa802906be 0x18dc3b3800d0c02) (w 0x16a42cf85550ce2 0x10c2fa813707f6 0xbd418683190046 0x14302801b07da)) (q (w 0x9443a0400d85d2 0x81c246845b0047 0x1a2c30784b70886 0x194c35d84c10892) (w 0x167c2ce85a10c6e 0xe241fd834d069e 0xba41f682f50632 0x4dc006860f096e))) (q (q (w 0xbe00286050036 0x1f640ce86870b71 0xc240e587250982 0x18dc329810709aa) (w 0x16a42cf859d0a56 0x12dc1df825507ee 0x13440e0865a8087 0xa0c377821301ae)) (q (w 0x15842aa85250ca6 0x8cc1fd85a90b3a 0x12a439b8009046e 0x17f4060800704a2) (w 0xaf41be809f0086 0xe641868319005e 0x4dc006860f096e 0x2600286050036))))))) (q (q (q (q (q (q (w 0x1824017c3b90af5 0x14302801b0012 0x1eb2004c00d0c1e 0x17f202dc59d0ca6) (w 0xe341be80bd0d9e 0x17d41fd805b0c12 0x2f402185fc80b7 0x1ae1cc837d013e)) (q (w 0x42037c38d0ca1 0x17f40378609094e 0x17d402d8131024e 0xc64006860f0012) (w 0x14302801b061a 0x6c1f682f50752 0x3617483a88013 0xbd40064011869a))) (q (q (w 0xee42d687ac80b7 0x274036800680e3 0x4f407186910136 0x1964256853a80db) (w 0x19942fa839500da 0xb040028605026e 0x9ac088406d827a 0x8bc07c806700ee)) (q (w 0xd84046844b0992 0xfec2cf86710c6e 0xf2c2fe813d00da 0x18341cf830d06aa) (w 0x183c271834d06a6 0x1430282eb00e2 0xfb417a80090632 0x6c1f683ab0036)))) (q (q (q (w 0x6c1f682f5001a 0x4617a8010801b 0x23409e806500ad 0x17d402180d30bfa) (w 0x12c41be806b013e 0xfec2d485250732 0x170c0e0828280af 0x17d412884a90046)) (q (w 0x27c02185fd00de 0x15842d084b70732 0xfec2ce86530b52 0x1cc0cb868a80cb) (w 0x122409e810f00f2 0x8bc02b85a10d76 0xe7c1a783ab0cae 0xdf41c685f50702))) (q (q (w 0x167c31b87d900ca 0x183c24384b707f6 0x181c004801109c6 0xbac18c80050c0a) (w 0xc3400d83ed00b6 0x15e006860905ea 0x29404b81050505 0x10c12a8625010a)) (q (w 0x17d402b85fd077e 0x1c94032837d071a 0x158429586370fb2 0xe641fd85a90b3e) (w 0xeac07984b70c0e 0x2400884e30c1e 0x182417a805b05d6 0xc340028605001a))))) (q (q (q (q (w 0x2600d83ed0632 0x49c2fa806f0bf9 0x1e5c0044011826e 0x6c00686090022) (w 0x2618680050c0a 0xbaa006c3e10bf9 0x1e9200dc3e107ce 0x133c2694043868e)) (q (w 0x14e029871a80af 0x16e2058009080d 0x1e6a033c59b0e6d 0xac03e406b877e) (w 0xf341e982ea8057 0x1be09a87aa80db 0x3ea038c0050c09 0x1d63e9837f0112))) (q (q (w 0x17ac13e881706cd 0x1634369856105de 0xa203bc4b70b2a 0x1754329802308ee) (w 0x1e625b86670b16 0x1f615785330bfd 0x8dc13e81a90985 0x2bc36a82128107)) (q (w 0x53c20b408586aa 0x27615d83168113 0x1bf203ec02500f9 0xaac1f940a185ca) (w 0x2c614e864a814b 0x62a05bc4a70a5d 0x8e404040bf83ce 0x25604a867e8103)))) (q (q (q (w 0x3061d283d10a59 0x16f417183c100ad 0x12e426240579026 0x35c05587ee8187) (w 0x1fbc3ff40ab81b2 0x2ac01f803904e2 0x4dc05785d8807f 0x167c33885188157)) (q (w 0xd541fa87590bb2 0x32625b8610818f 0x1f3c1b883b700f9 0xa0a03ec0af0956) (w 0x439785270d5e 0x14942b083bb0c7e 0xe3c272804281b3 0x28c26b85888087))) (q (q (w 0x3be15a811281d3 0x28c01b80270775 0x1a62013c0970fde 0x71c013836101d2) (w 0x1a5c397838b0386 0xd5409b82e30a82 0x362013c3b1076e 0x162435385df0e4a)) (q (w 0xa841af4037826e 0xde3048355006e 0x168c2e2847b1039 0xe2c1fa860f0392) (w 0x151c39787ed03b6 0x69c1dd800109fa 0xdc09b85610a4a 0xd541b080970122)))))) (q (q (q (q (q (w 0x11ea051c6090e4a 0x69c1c586970392 0x148c39d855f0c1a 0x150427e872f0776) (w 0xedc1d887ed0c1e 0x172c1fa83af0772 0x4dc39280a30b52 0xd8404b8091006e)) (q (w 0xfd2051c60906aa 0x149433b83bb0e62 0x25c05185e10bbe 0xd5409b83610122) (w 0x34a051c0370c12 0xec41b582e30fde 0xfd43928027076e 0x167c2ef81a70776))) (q (q (w 0x19c435385610a4a 0x4dc01b80a30b12 0x92413f40278c12 0x8cc39285e10ac2) (w 0x190201bc0050c0a 0x28e0f0823708a6 0x3661fa83b10649 0x8cc12587e10975)) (q (w 0x10ec0c1842281d3 0x181c163880081e3 0x11ec241845b01e2 0x14fc20e85c50832) (w 0x5942f085db0bba 0x12dc225842f0dce 0x17e409884fa81e3 0x12e15c804a81eb)))) (q (q (q (w 0x10bc24182310b81 0x10bc28240fb8896 0x164c23d40fd8896 0x15b42e080df0cea) (w 0x3f40f4842f0a6e 0xca430580030bea 0x7a430386c501f6 0x3fe21d877c81f7)) (q (w 0xdd405f84e50d45 0x17c434280a90c1e 0x4540a081570bfa 0xd415486090bea) (w 0xce4064860e8153 0xb6416f80a9101a 0x9c305838f0142 0x7a407e829701fe))) (q (q (w 0x17d418c80fb0876 0x24c07240a18c6e 0x61c05680008127 0x129c33e856906c2) (w 0x176c2a4854706aa 0x3a406481770c12 0x10bc30780e501e2 0x3ec16081e90896)) (q (w 0x116c07d843b0ede 0x182a054c1e908f6 0x11ec22d80a90ee2 0x28429b858d0b82) (w 0x112c2fa86df0bf2 0x28607d843b03d2 0x163435386d10a99 0x27c1aa874706be))))) (q (q (q (q (w 0xc430482a9052e 0x12c07782dd05be 0xcbc07a85f1064e 0x28400183950c16) (w 0xb04225842f0632 0x1962025c0fb0876 0x38c2fe80090112 0x49c2f8808d05be)) (q (w 0x6cc1b081150cca 0x170433882c10df2 0x8bc24082970906 0x17cc07a84c9093a) (w 0x10ec00183950c16 0x170431b862901f6 0x112c21781e90906 0x23609b83fa8113))) (q (q (w 0x183c27282230969 0x182c13a817f0c2a 0x172433b85f5011a 0x112c21781e90906) (w 0x17d4046860b071e 0x120c2e486770112 0x7a407d843b0096 0x12e038844b085e)) (q (w 0xe241c780270c15 0x1c600286050c0e 0x16ca044c04b1039 0x286277838501ce) (w 0x37c40083570b05 0x17b42f3853f0ce2 0x2002054c0470862 0x94c34b817b0a7a)))) (q (q (q (w 0x15c268841f0fde 0x109422d816f0152 0x12dc02384310842 0x2a602582ad0552) (w 0x1e3a056c4510e09 0x2a433a856b0c5a 0xd5405682c10d8a 0xdb2054c4a7096e)) (q (w 0xaac1e286750c5e 0x18241aa84a70152 0x183c21b86c50142 0x183400286050112) (w 0x2a621882c10096 0x129c056c4e90c1d 0x3261b78373075e 0x183c22d84b70045))) (q (q (w 0xdcc1548439084e 0x14302858d0bce 0x37c33885e281bf 0x38e25580af02de) (w 0x5a072c04b0c19 0x39421b84ef0d8a 0x17f430585f10296 0x97c2bd83b9017e)) (q (w 0xb04044860f04a2 0x1406580af0c0a 0x9c0258306802f 0xda40bf8223002e) (w 0x5e00286050196 0x2bc31980490109 0x138c26e40498956 0x1494316853481cf)))))))) (q (q (q (q (q (q (q (w 0x3642d4859d0aaa 0x1d3c16185490002 0x92412680e70c1a 0x1a64017860f048e) (w 0x25406383af06aa 0x1430280af026e 0x7439640e78956 0x15142a484fd01b2)) (q (w 0x8cc106874a81d3 0xe2c3ee878681df 0x12407481df02ea 0x1d3c1db8091012e) (w 0xd5404a80c70d32 0x12ac09b80ef0066 0x193c06c4033815e 0x157c0ba80498cee))) (q (q (w 0x2bc0ef838b019e 0x157a04ac1370956 0x12625580af0092 0x3642d085c30065) (w 0x3bc00b88090a92 0x25405784ab026e 0x122019c0050c0a 0xcc2ac855d0aae)) (q (w 0x2bc0028605026e 0x7400f80848067 0x7625580af01ae 0x84c10b80250e19) (w 0x7428d86310c5a 0x14c200ec0af0956 0x2024141801f83be 0x148c318855f0426)))) (q (q (q (w 0x181425580ef0a36 0x18dc07b4049800a 0xa0c2ac855b0c62 0x7425580ef003e) (w 0x181411b80af002e 0x1c3410b401f800a 0x25625586310c5a 0x33c0ef80010a8d)) (q (w 0x12ac0778237003e 0x5c00e804901a6 0x60028605015e 0x113418280c305c5) (w 0x1b943de80950c6e 0x127c2ac855b0c9e 0x74000874b04fe 0x12ac05780050c0a))) (q (q (w 0x84c40b85308003 0x7625b86310ca6 0xd542bd807706e5 0xaa400fc4ab015e) (w 0xe3c02f834705ba 0x182c00b8601088e 0x409985f10066 0x352024c0050c0a)) (q (w 0xa6416282e30082 0xf141e08029003e 0x2bc02486070af6 0x181413d80170c02) (w 0x146c2ea8001000a 0xf4303401f8afe 0xd5405a40418086 0x7c303862d003a))))) (q (q (q (q (w 0x9ec020860f0092 0x12ac0578233046e 0xcc30580170c02 0x47c2fe81330be2) (w 0x1e400286050002 0x1430280170c02 0x74020860e803b 0xcc30580170c02)) (q (w 0x47c2fe81330be2 0x600286050002 0x17d200ec04b0c01 0x1812000c0030002) (w 0x4123800501c2 0xab43f7817a8003 0x15c2a085b7086a 0x154c2aa82ef0bda))) (q (q (w 0x150a00fc4b70a9e 0x9406f80e305de 0x5fc00f821302de 0x2bc1aa860d0886) (w 0xf041e282510956 0x181401484b70af6 0x834401401f800a 0x20c10b80570046)) (q (w 0x17542aa82ef0bd6 0x16542c686d30ab2 0x7c0648095010a 0x12dc2bd8251078a) (w 0x18141aa80010c1a 0xc2fa80af000a 0x440e401f8956 0x7e00f860f004b)))) (q (q (q (w 0x1aca014c1910889 0x10612582330266 0x12ea021c20103ed 0x1244224845b0eb6) (w 0x17c41a580430926 0x894119824b0082 0x183427780030bea 0x1430284b70002)) (q (w 0x1f1430780a9094e 0x183400185f5086e 0x10600f86010002 0x9ba021c1410a3d) (w 0x14302859b1036 0x10c1ed82ea8093 0x17f402481410182 0x9430784b7016e))) (q (q (w 0x181c038834506aa 0x13bc00f86010082 0x1430280010c1a 0x6c2000c0030bea) (w 0xe14221837b0626 0x1c0c05f401f89de 0x18241c280030bea 0x1430282550002)) (q (w 0x183c23484d8804b 0xbac00f8601004a 0x5041d285f10bfa 0x1b4202805b01b6) (w 0x4304838509de 0x181c2bc80a0803f 0x1972012c0010c12 0x1cdc05640418446)))))) (q (q (q (q (q (w 0x16c08a801f0b36 0xe14002860500da 0x7e27780010c12 0xbec17f80290f6d) (w 0x14a43a680ea8053 0x8e43c185470892 0x40c3ec81d90376 0x18dc141827f0dde)) (q (w 0x179c2b085550a56 0x1e8405380ef0bda 0x17f425b82550952 0xebc1ea83d70c1e) (w 0xa40438405022a 0xc2fa80050c0a 0x110c00f84ef070a 0xa600086090c8e))) (q (q (w 0x1f640dd802103dd 0x84c37785a50016 0x155429286370506 0x179c08f80a70ac2) (w 0xf5c3d085fd0bda 0x11cc00185f5075e 0x12a425b80010c12 0x86002860504a2)) (q (w 0x101408a83a700cd 0x1f14307802100b6 0x18140bf80290c0e 0x43048385000a) (w 0x9400fc01f09de 0xc002801f0082 0xe8c08480c4803f 0x1b4043844f0d82)))) (q (q (q (w 0x7c19f800900fe 0x18241c2800309de 0x143434d401f8002 0x17c406d85f90b36) (w 0x14302844b1042 0x18241c280030bea 0xe00f860d0002 0x182400180930c0d)) (q (w 0xe00f860d0002 0x7c30680450c0d 0x34400184e50c1e 0x7c306800309ca) (w 0xc6a000c0010c12 0x17c3cf40038632 0x430582650be2 0x7e0028605049e))) (q (q (w 0x19ea010c0590545 0x17f4010802580aa 0x17e200fc447003e 0x58400380750102) (w 0xad41798061009e 0x112c2238001004a 0x17c40f682f90012 0x14302801f067a)) (q (w 0x7c02c879e803f 0xdec1ef81d4803f 0x11cc22382b5013a 0xefc322401f803e) (w 0x1542fa85fd00d6 0x1814128809f0172 0x86000860b000a 0xf7c0c8833b054d))))) (q (q (q (q (w 0x138c301837b0ea2 0x841bf4025888e 0x183415a80250c1e 0x6c2fe4025803e) (w 0x17c409c837b0026 0x5417983190692 0x430580050c0a 0x7c3068059056a)) (q (w 0x32009c025088e 0x2ea006c011024e 0x4600f860d0026 0x17c4103813d00a5) (w 0x8dc03283190656 0x17f436d86b30bf2 0x1b341d783bf06fa 0x183c25b84a904a2))) (q (q (w 0x3400886070f8a 0x430580050c0a 0xdf41d786cc8027 0x12dc25482510042) (w 0x182c0028605001a 0x4e00980bb0002 0x430580b30ed5 0x11430740158c0e)) (q (w 0x181c009860d002a 0xefc36640138022 0xaec0664015824e 0x17ba00dc0010c16) (w 0x147428d87ef005a 0x2f42fa803f0d42 0x1814362837d013e 0xb8c0088607000a)))) (q (q (q (w 0xef400d82eb05da 0x4c35586cd075e 0x12a412880150bfa 0x1814000860b096e) (w 0x2f409d4013800a 0x17d400dc5f90442 0x17f400981370262 0x12dc2548251002a)) (q (w 0x1430280010c16 0x17d400d85fc8027 0x181409b81270262 0x6e000860b000a) (w 0x183400080dd0c15 0x183c00886070f8a 0x52009c01b0026 0x144c0d5401584aa))) (q (q (w 0x8405d401b86c6 0x1834009837d003f 0x182c00886070036 0x6c40e40218002) (w 0x430580110c0e 0x17c411084f8804b 0x45409b81390bea 0x12dc25482510d9a)) (q (w 0x18141bc80250c1e 0xebc000860b000a 0x7c1bf40218042 0x181c00d860d0042) (w 0x430580130022 0xa0c0f4881c8023 0x18043cc85a90ac2 0x430581270022))))))) (q (q (q (q (q (q (w 0x17f40028605049e 0xdfa009c3af07d2 0x17f409b85f5017a 0x17ac33b879907ea) (w 0x182c009860f0f42 0xebc00286050002 0x6e22080e48027 0x7e00880890c01)) (q (w 0xfd42d086bb0115 0x430585f5026e 0x4430080050c0a 0x262010c013075e) (w 0x59c16783590076 0x2c435d85e30f12 0xc542cf85a10ce2 0x181c362843107ea))) (q (q (w 0x1430280010c16 0xebc0088601056a 0x183c25b80130552 0x9601080cb003e) (w 0xa615b805d0061 0x26c283822f01f1 0xb3c003856d01da 0xaa4018803500a2)) (q (w 0x181c36284310056 0x17e41a180690052 0x4c417583eb0be2 0x9408a800d0272) (w 0x14302804b0c1a 0x4430080010c16 0x7c00983790622 0x3639080078042)))) (q (q (q (w 0x18cc28382770e85 0x7e003837c8027 0x183c25b84a90029 0x17f4025860d0e76) (w 0x18142fa801f017a 0x1c0088601000a 0x147200fc0010c16 0xdc06b81710026)) (q (w 0x1a9404f80970122 0x15e436280a306fa 0x18140038047026e 0x7c000860b000a) (w 0x44300800d0c0e 0x140138604800f 0x36000860b000e 0x462a481e50ec5))) (q (q (w 0x181404681c50005 0x18042238297000a 0xe000860b001a 0x4dc01a80af01ad) (w 0x430580050c0a 0xb6c15487ce8027 0x343008447052e 0x18b4003860906aa)) (q (w 0x16a42ce85250026 0xe00386090006 0x1834006c02f0175 0x182c00286050006) (w 0x1b1400386090002 0x150411b80628007 0x18dc2ba84c90a2e 0x167c2d18561011e))))) (q (q (q (q (w 0x1a1c19486dd0b52 0x2c037824d0492 0x123c09b80d70072 0x12ac057878b014a) (w 0x1814000860b026e 0x16842e84013800a 0x1430280330026 0x1c30480010c16)) (q (w 0xe6a001c60d0006 0x1afc35b87e70dc6 0x1f410740138956 0x2c10c801306ba) (w 0xcc057824d01ae 0x143028137002e 0x1c30480010c16 0x123c35b80030c1a))) (q (q (w 0x93400840038d7e 0x157422588110066 0x18342d080d90bb6 0x1c3048003026e) (w 0x430580050c0a 0x1400686048007 0x1c30480010c16 0x1f4403d40038006)) (q (w 0x5415485f90bfa 0x129c1dc8279062a 0x17d40028605096e 0x182c00386090006) (w 0x5b2005c4470002 0x65c0ca81af0032 0x3622387d100e6 0x50c2c7832f0be1)))) (q (q (q (w 0x1ec38c859b022a 0x112c1e585fd001a 0x2c30783e50c1a 0x430580050c0a) (w 0xc2fa822106aa 0x2ea005c0070c12 0x166c006c131009a 0x182c00286050bf2)) (q (w 0x183400386090002 0x1eb405d40118096 0x4e1af857f0ca6 0x18241aa80010c16) (w 0x1804025860d000e 0x1430280350016 0xbac380860e802b 0x24185833b04f2))) (q (q (w 0x2616d82df0552 0xf2c2fe8015052e 0x430580050c0a 0x6c003860906aa) (w 0x1804008804b0c1a 0x182200ac0350016 0x181c00e80070a2a 0x15dc307881d002a)) (q (w 0x1c30480010c16 0x152a00ac0150c0e 0x1a0200bc1310472 0x6600185f50096) (w 0x182c00280090c09 0x6c00386090002 0xee412886cc8013 0x19943e2860f096e)))))) (q (q (q (q (q (w 0x182c0cd85fd0012 0x12ac00286050002 0x1a0430380070c12 0x6430680030bea) (w 0xa5c1aa80128013 0x1814000860b0012 0x18340038609000a 0x2072004c5f90032)) (q (w 0x15dc30740138032 0x1824000860b0026 0x392004c009000e 0x4e00185f507ca) (w 0x1adc1af800f06c1 0x17a41aa82790ce2 0x1430287a10bce 0x182c1dc84a70006))) (q (q (w 0x3e00386090002 0x2430380130c1e 0x1804030800a8013 0x17d430380090017) (w 0x10b40da40098006 0xd543e2860d0652 0x54362800f0c1e 0x1c30480090582)) (q (w 0x32004c0010c16 0x2400286050472 0x430580070c12 0x3400b860c801b) (w 0x430580050c0a 0x4c005400d8012 0x1c304804d0c1e 0x8e409880030bea)))) (q (q (q (w 0x182c00480050c0a 0x1e00686070002 0x1c34080f30021 0xe00185f50012) (w 0x430585770c0d 0x1e001838d0c12 0x183c044803d0c01 0xc1c68609000e)) (q (w 0x125c2f140078c0e 0x194c3b8845b0ebe 0x167c2ce84370ce2 0x4dc1b183f50c1a) (w 0x1430280010c16 0x1d9c01f82e28013 0x8c2f685e70a4a 0x1814000860b026e))) (q (q (w 0x1dc422d84b7000a 0x4dc06e860d086e 0xecc1de80050c0a 0x430585f50012) (w 0x1832004c6070c1e 0x181c00487c501ba 0x430585f5026e 0x1e00380050c0a)) (q (w 0x430580e70065 0xe542fa83890c12 0x183a004c003000e 0xbc055860d0ec2) (w 0x1430280090956 0x430583950bea 0x1c1c4860906aa 0x6))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h27 h28 h42 h44 h46 h64 h115 h122 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3983 u26 26) u90 90)
  have u81 := (R (R Z3984 u26 26) u90 90)
  have u33 := (R (R Z4036 u26 26) u90 90)
  have u97 := (R (R Z4037 u26 26) u90 90)
  have u50 := (R (R (R Z4042 u26 26) u90 90) u114 114)
  have u53 := (R (R Z4044 u26 26) u90 90)
  have u117 := (R (R Z4045 u26 26) u90 90)
  have u62 := (R (R (R Z4048 u26 26) u90 90) u126 126)
  have good : Claims4 f s1323661 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1224,Z2475,(R (R Z4017 u26 26) u90 90)⟩,⟨Z404,(R Z1630 u64 64),(R Z2884 u64 64),Z404⟩,⟨Z724,Z1957,Z3325,Z724⟩,⟨Z990,(R (R Z2222 u105 105) u123 123),Z3708,Z990⟩⟩,⟨⟨(R u1 Z102 1),(R u124 Z1440 124),(R (R u115 (R Z2641 u113 113) 115) u123 123),(R u1 Z102 1)⟩,⟨(R u27 Z515 27),(R u50 (R u42 Z1729 42) 50),(R u57 Z2926 57),(R u27 Z515 27)⟩,⟨Z784,Z2022,Z3436,Z784⟩,⟨(R u85 Z1066 85),(R u101 Z2317 101),Z3760,(R u85 Z1066 85)⟩⟩,⟨⟨Z158,Z1540,(R u124 Z2690 124),Z158⟩,⟨Z551,Z1818,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z551⟩,⟨Z807,Z2052,Z3517,Z807⟩,⟨(R u21 Z1133 21),Z2394,Z3827,(R u21 Z1133 21)⟩⟩,⟨⟨Z187,Z1582,(R (R Z2829 u51 51) u53 53),Z187⟩,⟨Z612,(R u37 Z1879 37),(R (R Z3263 u123 123) u125 125),Z612⟩,⟨Z828,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3619,Z828⟩,⟨Z1193,Z2421,Z3879,Z1193⟩⟩⟩,⟨⟨⟨Z35,Z1228,Z2485,(R (R Z4040 u26 26) u90 90)⟩,⟨(R u65 Z443 65),Z1637,Z2905,(R u65 Z443 65)⟩,⟨Z751,(R u37 Z1974 37),Z3333,Z751⟩,⟨(R Z1015 u28 28),(R u124 Z2257 124),Z3715,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1475 85),(R (R u115 (R Z2646 u113 113) 115) u123 123),(R u65 Z117 65)⟩,⟨Z519,Z1765,(R u57 (R u27 Z3012 27) 57),Z519⟩,⟨Z788,Z2028,Z3447,Z788⟩,⟨(R u21 Z1080 21),(R (R Z2376 u106 106) u126 126),Z3764,(R u21 Z1080 21)⟩⟩,⟨⟨Z164,(R u27 Z1554 27),Z2753,Z164⟩,⟨(R Z564 u91 91),(R Z1839 u44 44),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z564 u91 91)⟩,⟨Z811,Z2056,Z3525,Z811⟩,⟨(R u21 Z1144 21),Z2401,Z3831,(R u21 Z1144 21)⟩⟩,⟨⟨Z288,Z1589,Z2840,Z288⟩,⟨Z617,(R u101 Z1895 101),Z3298,Z617⟩,⟨(R (R Z904 u17 17) u26 26),Z2170,Z3651,(R (R Z904 u17 17) u26 26)⟩,⟨Z1200,Z2427,Z3883,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u27 Z1358 27),(R u50 Z2560 50),Z4069⟩,⟨(R u42 Z463 42),Z1656,Z2910,(R u42 Z463 42)⟩,⟨Z774,(R u101 Z1995 101),Z3340,Z774⟩,⟨Z1032,Z2267,Z3721,Z1032⟩⟩,⟨⟨(R u65 Z129 65),Z1503,(R u50 Z2663 50),(R u65 Z129 65)⟩,⟨(R u27 Z528 27),(R (R Z1791 u33 33) u51 51),(R u124 Z3097 124),(R u27 Z528 27)⟩,⟨Z793,Z2042,Z3500,Z793⟩,⟨(R u85 Z1106 85),Z2383,Z3780,(R u85 Z1106 85)⟩⟩,⟨⟨Z178,(R u27 Z1560 27),(R u62 (R u50 Z2770 50) 62),Z178⟩,⟨(R Z587 u44 44),(R Z1843 u44 44),(R Z3233 u64 64),(R Z587 u44 44)⟩,⟨Z815,Z2060,Z3575,Z815⟩,⟨(R u85 Z1166 85),Z2412,Z3866,(R u85 Z1166 85)⟩⟩,⟨⟨Z335,(R Z1601 u91 91),(R Z2856 u117 117),Z335⟩,⟨(R Z670 u69 69),(R Z1931 u46 46),(R u124 Z3308 124),(R Z670 u69 69)⟩,⟨(R u27 Z941 27),(R Z2193 u44 44),Z3656,(R u27 Z941 27)⟩,⟨Z1213,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z3901 u26 26) u90 90),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u27 Z1365 27) u28 28),(R (R u50 Z2567 50) u58 58),(R u65 Z69 65)⟩,⟨(R Z480 u26 26),(R u42 Z1723 42),(R u57 Z2922 57),(R Z480 u26 26)⟩,⟨Z780,Z2011,Z3412,Z780⟩,⟨Z1041,Z2276,Z3752,Z1041⟩⟩,⟨⟨Z150,(R u62 Z1516 62),(R u115 Z2680 115),Z150⟩,⟨Z542,(R u115 Z1801 115),(R u62 (R u57 Z3111 57) 62),Z542⟩,⟨Z797,Z2048,Z3510,Z797⟩,⟨Z1128,Z2388,Z3820,Z1128⟩⟩,⟨⟨Z183,(R u27 Z1566 27),(R (R (R Z2804 u114 114) u117 117) u126 126),Z183⟩,⟨(R (R Z591 u28 28) u44 44),Z1865,(R (R Z3258 u123 123) u125 125),(R (R Z591 u28 28) u44 44)⟩,⟨Z819,(R u57 (R u42 Z2074 42) 57),Z3614,Z819⟩,⟨Z1182,Z2416,Z3875,Z1182⟩⟩,⟨⟨Z386,Z1609,(R Z2880 u64 64),Z386⟩,⟨Z718,(R u101 Z1935 101),Z3317,Z718⟩,⟨(R u115 Z969 115),Z2214,Z3668,(R u115 Z969 115)⟩,⟨Z1219,(R (R Z2460 u44 44) u64 64),(R (R Z3944 u26 26) u90 90),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1225,Z2476,Z4024⟩,⟨Z405,(R (R Z1631 u28 28) u64 64),(R Z2885 u64 64),Z405⟩,⟨Z747,(R u37 Z1960 37),Z3327,Z747⟩,⟨(R Z1011 u28 28),Z2254,Z3710,(R Z1011 u28 28)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1441 u90 90) u91 91),(R (R u115 (R Z2642 u113 113) 115) u123 123),(R u1 Z103 1)⟩,⟨Z516,Z1751,(R u57 Z2927 57),Z516⟩,⟨Z785,Z2024,Z3437,Z785⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2325 u105 105) u125 125),Z3761,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z159,(R (R Z1548 u90 90) u126 126),(R u124 Z2691 124),Z159⟩,⟨Z556,Z1825,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z556⟩,⟨Z808,Z2053,Z3519,Z808⟩,⟨(R u21 Z1140 21),Z2395,Z3828,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z268 u5 5),Z1583,(R u115 Z2837 115),(R Z268 u5 5)⟩,⟨Z613,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 Z3295 124),Z613⟩,⟨Z883,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3620,Z883⟩,⟨Z1196,Z2424,Z3880,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1231,Z2486,(R (R Z4041 u26 26) u90 90)⟩,⟨(R (R Z455 u89 89) u105 105),Z1638,Z2906,(R (R Z455 u89 89) u105 105)⟩,⟨Z764,(R u101 Z1985 101),Z3335,Z764⟩,⟨Z1016,Z2258,Z3716,Z1016⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1481 85),Z2647,(R u65 Z118 65)⟩,⟨(R u27 Z520 27),Z1770,(R u57 (R u27 Z3015 27) 57),(R u27 Z520 27)⟩,⟨Z789,Z2029,Z3467,Z789⟩,⟨(R u21 Z1081 21),(R (R Z2378 u106 106) u126 126),Z3775,(R u21 Z1081 21)⟩⟩,⟨⟨Z174,Z1557,(R u62 (R u50 Z2764 50) 62),Z174⟩,⟨Z565,(R Z1840 u44 44),Z3211,Z565⟩,⟨Z812,Z2057,Z3547,Z812⟩,⟨(R u21 Z1145 21),Z2406,Z3832,(R u21 Z1145 21)⟩⟩,⟨⟨Z291,Z1595,Z2842,Z291⟩,⟨(R Z643 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3299,(R Z643 u5 5)⟩,⟨(R (R (R Z933 u81 81) u90 90) u114 114),Z2188,Z3652,(R (R (R Z933 u81 81) u90 90) u114 114)⟩,⟨Z1201,Z2432,Z3885,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u27 Z1362 27) u28 28),(R (R u50 Z2562 50) u58 58),Z4104⟩,⟨Z470,Z1657,Z2911,Z470⟩,⟨Z775,(R u101 Z1996 101),Z3341,Z775⟩,⟨Z1037,(R u124 Z2268 124),Z3722,Z1037⟩⟩,⟨⟨(R u65 Z130 65),(R u62 Z1504 62),Z2666,(R u65 Z130 65)⟩,⟨(R u27 Z531 27),(R u115 Z1797 115),(R u124 Z3098 124),(R u27 Z531 27)⟩,⟨Z794,Z2045,Z3505,Z794⟩,⟨(R u85 Z1107 85),Z2385,Z3782,(R u85 Z1107 85)⟩⟩,⟨⟨Z179,Z1562,(R u62 (R u50 Z2771 50) 62),Z179⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1844 u44 44),(R Z3234 u64 64),(R (R Z588 u28 28) u44 44)⟩,⟨Z816,Z2061,Z3578,Z816⟩,⟨(R u85 Z1167 85),Z2413,Z3868,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1605 u91 91),Z2859,(R Z349 u69 69)⟩,⟨Z671,(R u101 Z1932 101),(R u124 Z3309 124),Z671⟩,⟨(R u27 Z944 27),(R Z2194 u44 44),Z3658,(R u27 Z944 27)⟩,⟨Z1216,(R (R Z2457 u44 44) u46 46),Z3908,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u27 Z1366 27) u28 28),(R u115 Z2626 115),(R u65 Z70 65)⟩,⟨Z486,(R u50 Z1724 50),(R u57 Z2923 57),Z486⟩,⟨Z781,Z2016,Z3432,Z781⟩,⟨(R u21 Z1044 21),(R Z2299 u46 46),Z3756,(R u21 Z1044 21)⟩⟩,⟨⟨Z151,(R u62 Z1520 62),(R u124 (R u115 Z2681 115) 124),Z151⟩,⟨Z543,(R u115 Z1808 115),(R u62 (R u57 Z3112 57) 62),Z543⟩,⟨Z804,Z2049,Z3512,Z804⟩,⟨(R u21 Z1130 21),Z2389,Z3824,(R u21 Z1130 21)⟩⟩,⟨⟨Z184,(R u27 Z1570 27),Z2806,Z184⟩,⟨Z597,Z1868,(R (R Z3259 u123 123) u125 125),Z597⟩,⟨Z821,(R u57 Z2076 57),Z3615,Z821⟩,⟨Z1187,Z2417,Z3876,Z1187⟩⟩,⟨⟨Z400,Z1620,(R Z2881 u64 64),Z400⟩,⟨Z719,(R u101 Z1936 101),Z3318,Z719⟩,⟨(R u115 Z972 115),(R (R Z2217 u105 105) u123 123),Z3670,(R u115 Z972 115)⟩,⟨Z1220,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3952,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1226,Z2482,(R (R Z4035 u26 26) u90 90)⟩,⟨(R u1 Z408 1),(R (R Z1632 u28 28) u64 64),Z2891,(R u1 Z408 1)⟩,⟨Z748,(R u37 Z1969 37),Z3328,Z748⟩,⟨(R Z1013 u28 28),(R u124 Z2255 124),Z3712,(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z104 1),Z1447,(R (R u115 (R Z2644 u113 113) 115) u123 123),(R u1 Z104 1)⟩,⟨Z517,(R (R (R Z1762 u97 97) u106 106) u114 114),(R u57 Z2928 57),Z517⟩,⟨Z786,Z2025,Z3439,Z786⟩,⟨Z1076,Z2359,Z3762,Z1076⟩⟩,⟨⟨Z160,(R (R Z1551 u90 90) u126 126),Z2692,Z160⟩,⟨(R Z559 u91 91),Z1828,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),(R Z559 u91 91)⟩,⟨Z809,Z2054,Z3521,Z809⟩,⟨(R u21 Z1142 21),Z2399,Z3829,(R u21 Z1142 21)⟩⟩,⟨⟨Z284,Z1587,(R u115 Z2838 115),Z284⟩,⟨Z614,(R u101 Z1889 101),(R u124 Z3296 124),Z614⟩,⟨(R u50 Z896 50),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3645,(R u50 Z896 50)⟩,⟨Z1197,Z2425,Z3881,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1248 27) 57),Z2487,(R (R Z4046 u26 26) u90 90)⟩,⟨Z459,Z1654,Z2907,Z459⟩,⟨Z767,(R u101 Z1986 101),Z3337,Z767⟩,⟨Z1021,(R u124 Z2259 124),Z3718,Z1021⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1487 85),(R u50 Z2659 50),(R u65 Z127 65)⟩,⟨Z521,Z1774,(R u124 (R u122 Z3091 122) 124),Z521⟩,⟨Z790,Z2030,Z3491,Z790⟩,⟨(R u21 Z1085 21),(R (R Z2381 u106 106) u126 126),Z3776,(R u21 Z1085 21)⟩⟩,⟨⟨Z175,(R u27 Z1558 27),(R u62 Z2767 62),Z175⟩,⟨Z566,Z1841,Z3231,Z566⟩,⟨Z813,Z2058,Z3572,Z813⟩,⟨(R u85 Z1156 85),Z2409,Z3854,(R u85 Z1156 85)⟩⟩,⟨⟨Z331,Z1599,(R u115 Z2849 115),Z331⟩,⟨Z645,Z1905,Z3300,Z645⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R Z2191 u44 44),Z3653,(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨Z1202,Z2435,Z3886,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u27 Z1363 27) u28 28),(R (R u50 Z2563 50) u58 58),Z4129⟩,⟨(R u42 Z472 42),Z1658,(R u57 Z2919 57),(R u42 Z472 42)⟩,⟨Z777,(R u101 Z1997 101),Z3351,Z777⟩,⟨Z1039,(R u124 Z2269 124),Z3724,Z1039⟩⟩,⟨⟨Z141,Z1514,(R (R Z2672 u51 51) u60 60),Z141⟩,⟨(R u27 Z532 27),(R u115 Z1799 115),(R u124 (R Z3103 u123 123) 124),(R u27 Z532 27)⟩,⟨Z795,Z2046,Z3508,Z795⟩,⟨(R u85 Z1108 85),Z2386,Z3783,(R u85 Z1108 85)⟩⟩,⟨⟨Z181,Z1563,(R (R (R Z2800 u114 114) u117 117) u126 126),Z181⟩,⟨(R (R Z589 u28 28) u44 44),Z1849,(R Z3235 u64 64),(R (R Z589 u28 28) u44 44)⟩,⟨Z817,(R u57 (R u42 Z2067 42) 57),Z3579,Z817⟩,⟨(R u85 Z1168 85),Z2414,Z3873,(R u85 Z1168 85)⟩⟩,⟨⟨Z372,Z1606,Z2862,Z372⟩,⟨Z677,(R u101 Z1933 101),Z3310,Z677⟩,⟨(R u27 Z953 27),(R Z2195 u44 44),Z3663,(R u27 Z953 27)⟩,⟨Z1217,(R (R (R Z2458 u44 44) u46 46) u64 64),(R (R Z3923 u26 26) u90 90),Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z1438 124),(R u115 Z2630 115),(R u1 Z91 1)⟩,⟨Z496,(R u50 (R u42 Z1726 42) 50),(R u57 Z2924 57),Z496⟩,⟨Z782,Z2018,Z3433,Z782⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2304 101),Z3758,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z155,(R Z1521 u26 26),(R u124 (R u115 Z2682 115) 124),Z155⟩,⟨Z545,(R u115 Z1811 115),(R u57 Z3117 57),Z545⟩,⟨Z805,Z2050,Z3514,Z805⟩,⟨(R u21 Z1131 21),Z2390,Z3825,(R u21 Z1131 21)⟩⟩,⟨⟨Z185,(R u27 Z1571 27),Z2814,Z185⟩,⟨Z610,Z1869,(R (R Z3260 u123 123) u125 125),Z610⟩,⟨Z822,(R u57 Z2080 57),Z3616,Z822⟩,⟨Z1190,Z2418,Z3877,Z1190⟩⟩,⟨⟨Z401,(R (R Z1628 u28 28) u64 64),Z2882,Z401⟩,⟨Z720,(R u101 Z1937 101),Z3321,Z720⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z2219 u105 105) u123 123),Z3675,(R (R Z983 u81 81) u91 91)⟩,⟨Z1222,Z2464,(R (R Z3964 u26 26) u90 90),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1227,Z2484,(R (R Z4038 u26 26) u90 90)⟩,⟨(R u65 Z434 65),Z1633,Z2902,(R u65 Z434 65)⟩,⟨Z749,(R u37 Z1972 37),Z3331,Z749⟩,⟨(R Z1014 u28 28),Z2256,Z3713,(R Z1014 u28 28)⟩⟩,⟨⟨Z113,(R u21 Z1449 21),(R (R u115 Z2645 115) u123 123),Z113⟩,⟨(R u27 Z518 27),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z3011 57),(R u27 Z518 27)⟩,⟨Z787,Z2026,Z3445,Z787⟩,⟨(R u21 Z1078 21),Z2370,Z3763,(R u21 Z1078 21)⟩⟩,⟨⟨Z161,Z1553,(R u124 Z2693 124),Z161⟩,⟨(R Z563 u91 91),Z1831,(R u62 (R (R Z3183 u46 46) u58 58) 62),(R Z563 u91 91)⟩,⟨Z810,Z2055,Z3524,Z810⟩,⟨(R u21 Z1143 21),Z2400,Z3830,(R u21 Z1143 21)⟩⟩,⟨⟨Z287,Z1588,(R u115 Z2839 115),Z287⟩,⟨Z616,(R u101 Z1891 101),(R u124 Z3297 124),Z616⟩,⟨(R u50 Z899 50),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3649,(R u50 Z899 50)⟩,⟨Z1199,Z2426,Z3882,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 (R u27 Z1251 27) 57),(R u50 Z2553 50),(R (R Z4049 u26 26) u90 90)⟩,⟨Z460,Z1655,Z2908,Z460⟩,⟨Z772,(R u101 Z1987 101),Z3339,Z772⟩,⟨Z1023,(R u124 Z2266 124),Z3719,Z1023⟩⟩,⟨⟨(R u65 Z128 65),Z1500,(R u50 Z2660 50),(R u65 Z128 65)⟩,⟨(R u27 Z522 27),(R (R Z1788 u33 33) u51 51),(R u124 (R u122 Z3093 122) 124),(R u27 Z522 27)⟩,⟨Z791,Z2031,Z3495,Z791⟩,⟨(R u85 Z1103 85),Z2382,Z3778,(R u85 Z1103 85)⟩⟩,⟨⟨Z177,(R u27 Z1559 27),(R u62 Z2768 62),Z177⟩,⟨Z576,(R Z1842 u44 44),(R Z3232 u64 64),Z576⟩,⟨Z814,Z2059,Z3574,Z814⟩,⟨(R u85 Z1159 85),Z2411,Z3861,(R u85 Z1159 85)⟩⟩,⟨⟨Z334,(R Z1600 u91 91),(R u115 Z2850 115),Z334⟩,⟨Z648,(R u37 Z1911 37),(R u124 Z3307 124),Z648⟩,⟨Z936,(R Z2192 u44 44),Z3654,Z936⟩,⟨Z1205,Z2444,Z3900,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R u27 Z1364 27) u28 28),(R (R u50 Z2565 50) u58 58),Z4164⟩,⟨(R u42 Z474 42),Z1712,(R u57 Z2921 57),(R u42 Z474 42)⟩,⟨Z778,(R u101 Z1998 101),Z3378,Z778⟩,⟨Z1040,(R Z2271 u106 106),Z3737,Z1040⟩⟩,⟨⟨Z149,(R u62 Z1515 62),(R u124 (R u115 Z2678 115) 124),Z149⟩,⟨Z539,Z1800,(R u62 (R u57 Z3106 57) 62),Z539⟩,⟨Z796,Z2047,Z3509,Z796⟩,⟨(R u85 Z1111 85),Z2387,Z3799,(R u85 Z1111 85)⟩⟩,⟨⟨Z182,(R u27 Z1565 27),(R (R (R Z2801 u114 114) u117 117) u126 126),Z182⟩,⟨(R (R Z590 u28 28) u44 44),Z1851,(R Z3236 u64 64),(R (R Z590 u28 28) u44 44)⟩,⟨Z818,(R u57 (R u42 Z2070 42) 57),Z3598,Z818⟩,⟨(R u85 Z1170 85),Z2415,Z3874,(R u85 Z1170 85)⟩⟩,⟨⟨Z383,Z1608,Z2866,Z383⟩,⟨Z683,(R u101 Z1934 101),(R Z3314 u126 126),Z683⟩,⟨(R (R Z959 u17 17) u51 51),Z2201,Z3665,(R (R Z959 u17 17) u51 51)⟩,⟨Z1218,(R (R Z2459 u46 46) u64 64),Z3940,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z1439 124),(R u115 Z2639 115),(R u1 Z92 1)⟩,⟨Z512,(R u42 Z1727 42),(R u57 Z2925 57),Z512⟩,⟨Z783,Z2019,Z3434,Z783⟩,⟨(R u85 Z1060 85),(R u101 Z2311 101),Z3759,(R u85 Z1060 85)⟩⟩,⟨⟨Z156,Z1529,(R u115 Z2683 115),Z156⟩,⟨Z547,(R Z1813 u97 97),(R u62 Z3167 62),Z547⟩,⟨Z806,Z2051,Z3515,Z806⟩,⟨(R u21 Z1132 21),Z2392,Z3826,(R u21 Z1132 21)⟩⟩,⟨⟨Z186,(R u27 Z1572 27),Z2815,Z186⟩,⟨Z611,Z1870,(R Z3262 u123 123),Z611⟩,⟨Z823,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3618,Z823⟩,⟨Z1191,Z2420,Z3878,Z1191⟩⟩,⟨⟨Z403,(R (R Z1629 u28 28) u64 64),(R Z2883 u64 64),Z403⟩,⟨Z723,(R u101 Z1939 101),Z3322,Z723⟩,⟨Z989,(R (R Z2220 u105 105) u123 123),Z3707,Z989⟩,⟨Z1223,Z2472,Z3972,Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
