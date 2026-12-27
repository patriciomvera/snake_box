import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2613234 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 56629748359175) (lf 3547567) (lf 14362173526)) (node (lf 99516071190661) (lf 1761367) (lf 3408231) (lf 99516071190661)) (node (lf 1368227) (lf 122610245099679) (lf 10469531676) (lf 1368227)) (node (lf 1556646) (lf 811091) (lf 1925160) (lf 1556646))) (node (node (lf 1105927) (lf 1794255) (lf 3457321) (lf 17047576702)) (node (lf 118757994471572) (lf 53332287332425) (lf 3391869) (lf 118757994471572)) (node (lf 3288670217) (lf 141302345474209) (lf 10603724830) (lf 3288670217)) (node (lf 68723570745373) (lf 8389615707) (lf 139650057355316) (lf 68723570745373))) (node (node (lf 79790579942186610048679940) (lf 53331750412361) (lf 3195205) (lf 79790579942186610048679940)) (node (lf 122608365609119) (lf 53332555817045) (lf 9664200720) (lf 122608365609119)) (node (lf 3288719399) (lf 1941739) (lf 524323) (lf 3288719399)) (node (lf 12819325087) (lf 141304224768221) (lf 14228676692) (lf 12819325087))) (node (node (lf 14161191059) (lf 14295916691) (lf 3539285) (lf 14161191059)) (node (lf 53330676293661) (lf 1826911) (lf 13087473688) (lf 53330676293661)) (node (lf 11879694508) (lf 131407344681134) (lf 917539) (lf 11879694508)) (node (lf 1614019) (lf 1153061709118423230) (lf 14362001480) (lf 1614019)))) (node (node (node (lf 1597575) (lf 117661100425350) (lf 3375385) (lf 139652339056726)) (node (lf 117110136348821) (lf 103367511405016791359471638) (lf 3539303) (lf 117110136348821)) (node (lf 12148121765) (lf 140202699514015) (lf 117658213859356) (lf 12148121765)) (node (lf 3557105689) (lf 1728691) (lf 12080119860) (lf 3557105689))) (node (node (lf 13355786375) (lf 1679437) (lf 3309867) (lf 13355786375)) (node (lf 17044376608787) (lf 14564384981) (lf 3359103) (lf 17044376608787)) (node (lf 1532077) (lf 1859749) (lf 116558836432926) (lf 1532077)) (node (lf 103915996946589) (lf 17114833147) (lf 14227767360) (lf 103915996946589))) (node (node (lf 1155085) (lf 53331750363153) (lf 3424585) (lf 1155085)) (node (lf 1318945) (lf 53332555767837) (lf 15771762704) (lf 1318945)) (node (lf 12819226791) (lf 1941613) (lf 589859) (lf 12819226791)) (node (lf 17114325167) (lf 1153060609606779068) (lf 15033983072) (lf 17114325167))) (node (node (lf 46731190542357) (lf 102762974726248130400632900) (lf 3473751) (lf 46731190542357)) (node (lf 88521357598865) (lf 69825498701911) (lf 123155503644696) (lf 88521357598865)) (node (lf 1466515) (lf 1657386792662171696) (lf 17046683683) (lf 1466515)) (node (lf 1613893) (lf 17249067233) (lf 917576) (lf 1613893)))) (node (node (node (lf 4630585349) (lf 12101460469257547055112) (lf 3391773) (lf 138553498501216)) (node (lf 47830433718291) (lf 122060287959238) (lf 3441009) (lf 47830433718291)) (node (lf 56628003282983) (lf 12986944728738600517664) (lf 15771861020) (lf 56628003282983)) (node (lf 12819341499) (lf 7852433461) (lf 116560312827956) (lf 12819341499))) (node (node (lf 1122313) (lf 15906611405) (lf 3522875) (lf 1122313)) (node (lf 1286173) (lf 15101272277) (lf 3473791) (lf 1286173)) (node (lf 1925307) (lf 15906414757) (lf 15771877406) (lf 1925307)) (node (lf 851282596235411612) (lf 9372081034554964132026) (lf 876608) (lf 851282596235411612))) (node (node (lf 113810124972175) (lf 123159329751244) (lf 3244363) (lf 113810124972175)) (node (lf 35736342749209) (lf 68725718556701) (lf 85772107743256) (lf 35736342749209)) (node (lf 16040452239) (lf 16980484301) (lf 14362001443) (lf 16040452239)) (node (lf 35738356260897) (lf 14093884496544902529118) (lf 1925315) (lf 35738356260897))) (node (node (lf 86321931657363) (lf 102762974726248130400518164) (lf 3375457) (lf 86321931657363)) (node (lf 123705863938201) (lf 69825498701855) (lf 138548666662936) (lf 123705863938201)) (node (lf 103915996881045) (lf 974965) (lf 548904) (lf 103915996881045)) (node (lf 11953868503918561476612) (lf 3187075) (lf 123159530176596) (lf 11953868503918561476612)))) (node (node (node (lf 13221568645) (lf 1695949) (lf 3227943) (lf 16912449638)) (node (lf 1677893641) (lf 48934106603545) (lf 3252619) (lf 1677893641)) (node (lf 2751782949) (lf 123710025212121) (lf 10603487262) (lf 2751782949)) (node (lf 35738221977629) (lf 2105561) (lf 12080472116) (lf 35738221977629))) (node (node (lf 40133852209157) (lf 14966972615) (lf 3440961) (lf 40133852209157)) (node (lf 121508719763613) (lf 14967087323) (lf 85771570872336) (lf 121508719763613)) (node (lf 7315234829) (lf 13208400238163494748198) (lf 327715) (lf 7315234829)) (node (lf 35738356146207) (lf 14020088513050675347516) (lf 17046683712) (lf 35738356146207))) (node (node (lf 7674638256168252850312) (lf 5704933395) (lf 3375445) (lf 7674638256168252850312)) (node (lf 35736342732825) (lf 139103053717661) (lf 10200875032) (lf 35736342732825)) (node (lf 35737416572945) (lf 69826572574823) (lf 835619) (lf 35737416572945)) (node (lf 565315) (lf 14093884494345342271550) (lf 16913031292) (lf 565315))) (node (node (lf 117110136283283) (lf 990910679573217476) (lf 3490145) (lf 117110136283283)) (node (lf 1335331) (lf 123710025162959) (lf 10940022812) (lf 1335331)) (node (lf 103366241058964) (lf 1007735) (lf 14362001448) (lf 103366241058964)) (node (lf 1630279) (lf 3326211) (lf 138552693194836) (lf 1630279))))) (node (node (node (node (lf 1106053) (lf 56630687948871) (lf 3383707) (lf 15772336214)) (node (lf 117108257235077) (lf 103367511432038939215151174) (lf 3424615) (lf 117108257235077)) (node (lf 1466531) (lf 140202699579599) (lf 13087506460) (lf 1466531)) (node (lf 12752142502) (lf 811059) (lf 917544) (lf 12752142502))) (node (node (lf 1543577607) (lf 1925327) (lf 3522857) (lf 16912449648)) (node (lf 118757524668552) (lf 53332287332377) (lf 3416479) (lf 118757524668552)) (node (lf 10920688686960707141640) (lf 8302034753247350751392) (lf 10603749406) (lf 10920688686960707141640)) (node (lf 103916399665309) (lf 8389615675) (lf 548928) (lf 103916399665309))) (node (node (lf 84122371432583) (lf 62128917192783) (lf 3227973) (lf 84122371432583)) (node (lf 999903581619609754) (lf 68725987057755) (lf 9664225296) (lf 999903581619609754)) (node (lf 7449468967) (lf 1958123) (lf 1335360) (lf 7449468967)) (node (lf 17114325179) (lf 141304224522429) (lf 14362001475) (lf 17114325179))) (node (node (lf 945853788618653843) (lf 14698602707) (lf 3359063) (lf 945853788618653843)) (node (lf 53330676293657) (lf 53332690034775) (lf 10201137176) (lf 53330676293657)) (node (lf 1466419) (lf 62129856946257) (lf 1335408) (lf 1466419)) (node (lf 1630403) (lf 1153061708313116862) (lf 15033172040) (lf 1630403)))) (node (node (node (lf 1597587) (lf 44535120453701) (lf 3408153) (lf 15033221216)) (node (lf 117110136283269) (lf 103367511432038939215052822) (lf 3342701) (lf 117110136283269)) (node (lf 12148056197) (lf 9371954918371161129118) (lf 123155772080156) (lf 12148056197)) (node (lf 4362412057) (lf 137454121795762) (lf 12080144436) (lf 4362412057))) (node (node (lf 11208351879) (lf 7315497029) (lf 3326251) (lf 11208351879)) (node (lf 32437673631771) (lf 119311441764505) (lf 3383707) (lf 32437673631771)) (node (lf 1925293) (lf 1941701) (lf 117658348077086) (lf 1925293)) (node (lf 139100905971885) (lf 16980599003) (lf 14362001472) (lf 139100905971885))) (node (node (lf 24740957921293) (lf 62127843385361) (lf 3457353) (lf 24740957921293)) (node (lf 18144022470681) (lf 68725987057741) (lf 9664593936) (lf 18144022470681)) (node (lf 11745419407) (lf 68727060930637) (lf 1335368) (lf 11745419407)) (node (lf 17114325151) (lf 1139548160517701820) (lf 835651) (lf 17114325151))) (node (node (lf 46732801187861) (lf 102762089264516544363790356) (lf 3490135) (lf 46732801187861)) (node (lf 123705863954585) (lf 53332690001951) (lf 10201382936) (lf 123705863954585)) (node (lf 1482805) (lf 13577312605488510795824) (lf 17046986878) (lf 1482805)) (node (lf 46734412161093) (lf 17249050849) (lf 16912449608) (lf 46734412161093)))) (node (node (node (lf 4630618117) (lf 12101460473106039095304) (lf 3522845) (lf 139653010145376)) (node (lf 17044108140551) (lf 1777753) (lf 3457393) (lf 17044108140551)) (node (lf 10846892702916925472774) (lf 12986944728738600452128) (lf 10469900316) (lf 10846892702916925472774)) (node (lf 16845889723) (lf 8523800679) (lf 117659824472116) (lf 16845889723))) (node (node (lf 40133852209159) (lf 14027448519) (lf 3350935) (lf 40133852209159)) (node (lf 85837127663781805736280084) (lf 14564368537) (lf 3506559) (lf 85837127663781805736280084)) (node (lf 1053944579064430754) (lf 129757540286628) (lf 10604118046) (lf 1053944579064430754)) (node (lf 1135011022429847708) (lf 2072701) (lf 1925184) (lf 1135011022429847708))) (node (node (lf 26939175854089) (lf 1728595) (lf 3293515) (lf 26939175854089)) (node (lf 53328528793625) (lf 139103053766869) (lf 86871619387416) (lf 53328528793625)) (node (lf 1450033) (lf 16980484269) (lf 14362632278) (lf 1450033)) (node (lf 4362592289) (lf 14093884496544902529086) (lf 917571) (lf 4362592289))) (node (node (lf 99516071190675) (lf 121510330785941) (lf 3408225) (lf 99516071190675)) (node (lf 123705863905425) (lf 69825364418591) (lf 139648178307096) (lf 123705863905425)) (node (lf 103366241173668) (lf 1007733) (lf 1597480) (lf 103366241173668)) (node (lf 14295867589) (lf 3227907) (lf 14227914836) (lf 14295867589)))) (node (node (node (lf 11074183301) (lf 1679555) (lf 3309863) (lf 17046683750)) (node (lf 84628054144109948558278664) (lf 53332287348809) (lf 3449251) (lf 84628054144109948558278664)) (node (lf 3288670247) (lf 141302345490653) (lf 10940039198) (lf 3288670247)) (node (lf 68723839311925) (lf 2097368) (lf 15772057652) (lf 68723839311925))) (node (node (lf 22541666230281) (lf 16040845519) (lf 3506497) (lf 22541666230281)) (node (lf 1302559) (lf 14832853147) (lf 86871082516496) (lf 1302559)) (node (lf 12684992677) (lf 13208400242012120989734) (lf 1335336) (lf 12684992677)) (node (lf 69823350956079) (lf 14020088513050675216444) (lf 589891) (lf 69823350956079))) (node (node (lf 1543675923) (lf 6107619411) (lf 3391829) (lf 1543675923)) (node (lf 53328528777241) (lf 139103053652125) (lf 98966247473176) (lf 53328528777241)) (node (lf 62126769446953) (lf 62129856897103) (lf 1335398) (lf 62126769446953)) (node (lf 581699) (lf 141304358756543) (lf 17046683715) (lf 581699))) (node (node (lf 86321931657349) (lf 990910679573217428) (lf 3514795) (lf 86321931657349)) (node (lf 319523) (lf 123710025162911) (lf 10469310492) (lf 319523)) (node (lf 12752142502) (lf 974931) (lf 15033172008) (lf 12752142502)) (node (lf 47834058006599) (lf 3350935) (lf 139652204838996) (lf 47834058006599))))) (node (node (node (node (lf 1597573) (lf 118211393151111) (lf 3178761) (lf 14362214486)) (node (lf 117110136316053) (lf 103366625961301253300994070) (lf 3457383) (lf 117110136316053)) (node (lf 1859747) (lf 122609976598687) (lf 10469572636) (lf 1859747)) (node (lf 4362510377) (lf 2056403) (lf 16912449576) (lf 4362510377))) (node (node (lf 2617319431) (lf 1794243) (lf 3195179) (lf 17046683760)) (node (lf 118757994471560) (lf 48933972287513) (lf 3441021) (lf 118757994471560)) (node (lf 10994736881380318609442) (lf 9445746397716005126304) (lf 13087522846) (lf 10994736881380318609442)) (node (lf 139100906021045) (lf 8523833435) (lf 1597504) (lf 139100906021045))) (node (node (lf 84122371432581) (lf 62128917192781) (lf 3375433) (lf 84122371432581)) (node (lf 999903581619609742) (lf 53332555816989) (lf 117657408552976) (lf 999903581619609742)) (node (lf 7449600047) (lf 1925347) (lf 1335363) (lf 7449600047)) (node (lf 140200551866527) (lf 1153060609606910172) (lf 14362894422) (lf 140200551866527))) (node (node (lf 1220629) (lf 14430134419) (lf 3408215) (lf 1220629)) (node (lf 53330676293649) (lf 69825498701915) (lf 116558433779736) (lf 53330676293649)) (node (lf 1482931) (lf 62129856716849) (lf 16912449571) (lf 1482931)) (node (lf 1728707) (lf 1148555359906676926) (lf 835656) (lf 1728707)))) (node (node (node (lf 873787397950718084) (lf 12101460473106039095364) (lf 3473689) (lf 15772418144)) (node (lf 7822122132367603810436) (lf 122060287959250) (lf 3375473) (lf 7822122132367603810436)) (node (lf 810742502000967812) (lf 1843297) (lf 10469818396) (lf 810742502000967812)) (node (lf 4228341787) (lf 8389566549) (lf 13087703092) (lf 4228341787))) (node (node (lf 13355835527) (lf 7315496973) (lf 3424565) (lf 13355835527)) (node (lf 50029859676187) (lf 15101272279) (lf 3408255) (lf 50029859676187)) (node (lf 1532079) (lf 1941669) (lf 123155906297886) (lf 1532079)) (node (lf 139100905971869) (lf 16980598971) (lf 15033172032) (lf 139100905971869))) (node (node (lf 918828892453707908) (lf 62128917192721) (lf 3490121) (lf 918828892453707908)) (node (lf 35736342749213) (lf 53332555702301) (lf 138548129792016) (lf 35736342749213)) (node (lf 16040452263) (lf 68727060930605) (lf 14227767331) (lf 16040452263)) (node (lf 140200551768223) (lf 1153060608667254972) (lf 1597542) (lf 140200551768223))) (node (node (lf 46732801122309) (lf 102762974726248130400632852) (lf 3539287) (lf 46732801122309)) (node (lf 123705863954577) (lf 69825498701903) (lf 15771828248) (lf 123705863954577)) (node (lf 4094074901) (lf 1657386792661942320) (lf 12080021544) (lf 4094074901)) (node (lf 46734143692805) (lf 141304291885280) (lf 17046683720) (lf 46734143692805)))) (node (node (node (lf 10000343173) (lf 12101460473106039078920) (lf 3522847) (lf 1925222)) (node (lf 47830836387863) (lf 53332287348821) (lf 3482023) (lf 47830836387863)) (node (lf 11745419399) (lf 12986944728738332016672) (lf 138548935098396) (lf 11745419399)) (node (lf 1548349) (lf 8523800663) (lf 123157382692916) (lf 1548349))) (node (node (lf 40134925950983) (lf 14966989007) (lf 3375425) (lf 40134925950983)) (node (lf 85837127663781805736230924) (lf 15101272217) (lf 3539327) (lf 85837127663781805736230924)) (node (lf 1417261) (lf 13208400242012121219142) (lf 138549069316126) (lf 1417261)) (node (lf 1564735) (lf 68727329366077) (lf 917568) (lf 1564735))) (node (node (lf 6493974569610265067656) (lf 5839167571) (lf 3342667) (lf 6493974569610265067656)) (node (lf 53328528793617) (lf 139103053766813) (lf 10200834072) (lf 53328528793617)) (node (lf 62126769446959) (lf 139104127393965) (lf 15033172003) (lf 62126769446959)) (node (lf 11806208975238779502624) (lf 14093884496544902398014) (lf 1597552) (lf 11806208975238779502624))) (node (node (lf 117108257235091) (lf 117112149942421) (lf 3440993) (lf 117108257235091)) (node (lf 1008894837821505688) (lf 123710025195735) (lf 86871887822876) (lf 1008894837821505688)) (node (lf 103366241173652) (lf 958563) (lf 589864) (lf 103366241173652)) (node (lf 14295801989) (lf 3252619) (lf 15772319828) (lf 14295801989)))) (node (node (node (lf 13221666949) (lf 1794253) (lf 3375401) (lf 1925232)) (node (lf 88520954912905) (lf 53332287348761) (lf 3219847) (lf 88520954912905)) (node (lf 26940786663433) (lf 141302345490641) (lf 10603528222) (lf 26940786663433)) (node (lf 68723839311901) (lf 2056315) (lf 12080513076) (lf 68723839311901))) (node (node (lf 40134926016521) (lf 16040714383) (lf 3522881) (lf 40134926016521)) (node (lf 34636696870935) (lf 14967070931) (lf 9664004112) (lf 34636696870935)) (node (lf 12684992653) (lf 893035) (lf 12080021539) (lf 12684992653)) (node (lf 69823350956063) (lf 14020088513050138345532) (lf 1597512) (lf 69823350956063))) (node (node (lf 10403094675) (lf 5839151123) (lf 3424597) (lf 10403094675)) (node (lf 35736342732817) (lf 8265136760400524181660) (lf 10201071640) (lf 35736342732817)) (node (lf 62125695639569) (lf 62129856897071) (lf 1925155) (lf 62125695639569)) (node (lf 680003) (lf 1153061709118554334) (lf 17047249022) (lf 680003))) (node (node (lf 99516339658901) (lf 972894631594852500) (lf 3539297) (lf 99516339658901)) (node (lf 811043) (lf 140202833862863) (lf 98966515908636) (lf 811043)) (node (lf 1556658) (lf 1007715) (lf 835624) (lf 1556658)) (node (lf 56630151028807) (lf 3416479) (lf 123159664394326) (lf 56630151028807))))) (node (node (node (node (lf 1204359) (lf 113263053914246) (lf 3326229) (lf 138552827412566)) (node (lf 99516339626117) (lf 103367511432038939215151126) (lf 3506535) (lf 99516339626117)) (node (lf 1351717) (lf 140202699579551) (lf 116558702215196) (lf 1351717)) (node (lf 4362510361) (lf 2056371) (lf 17046683688) (lf 4362510361))) (node (node (lf 11208302727) (lf 1053962173398220994) (lf 3244331) (lf 139654889193596)) (node (lf 972865490711117960) (lf 53332287234073) (lf 3539325) (lf 972865490711117960)) (node (lf 1433773) (lf 1859683) (lf 10603790366) (lf 1433773)) (node (lf 139100906021021) (lf 8523833403) (lf 589888) (lf 139100906021021))) (node (node (lf 79174032212100) (lf 62128917192777) (lf 3408201) (lf 79174032212100)) (node (lf 999903581552459918) (lf 68725987057749) (lf 123154966773776) (lf 999903581552459918)) (node (lf 12819243183) (lf 2056427) (lf 1597603) (lf 12819243183)) (node (lf 12819226783) (lf 1153060609606910140) (lf 15033172035) (lf 12819226783))) (node (node (lf 46732801122323) (lf 1744981) (lf 3424599) (lf 46732801122323)) (node (lf 88521357631641) (lf 53332690001999) (lf 117657945423896) (lf 88521357631641)) (node (lf 1532083) (lf 1657386792662171728) (lf 16912769148) (lf 1532083)) (node (lf 1859779) (lf 17249067261) (lf 1925192) (lf 1859779)))) (node (node (node (lf 872488965) (lf 12101424440460528091144) (lf 3522841) (lf 15033303136)) (node (lf 7822230220957683957892) (lf 118761685926086) (lf 3408241) (lf 7822230220957683957892)) (node (lf 1368103) (lf 12986944728738600517712) (lf 10469859356) (lf 1368103)) (node (lf 94905178124558541550665754) (lf 8389566517) (lf 12080185396) (lf 94905178124558541550665754))) (node (node (lf 13356032135) (lf 14832738501) (lf 3522869) (lf 13356032135)) (node (lf 981886983818403986) (lf 14564384921) (lf 3441023) (lf 981886983818403986)) (node (lf 1925295) (lf 1613989) (lf 10604036126) (lf 1925295)) (node (lf 139100905906333) (lf 17114816699) (lf 835648) (lf 139100905906333))) (node (node (lf 113809185431687) (lf 101553310987325458780586000) (lf 3539273) (lf 113809185431687)) (node (lf 53328528793629) (lf 68725987057693) (lf 139647641436176) (lf 53328528793629)) (node (lf 16040583343) (lf 13429788191944845393964) (lf 14228414548) (lf 16040583343)) (node (lf 1144019321196232862) (lf 2089087) (lf 1925187) (lf 1144019321196232862))) (node (node (lf 83417800140907063963435012) (lf 102762974708232082422267924) (lf 3318163) (lf 83417800140907063963435012)) (node (lf 88521223381137) (lf 53332689936415) (lf 10201464856) (lf 88521223381137)) (node (lf 93091568025196665124454420) (lf 1657386792527724592) (lf 524328) (lf 93091568025196665124454420)) (node (lf 11953832472922519257092) (lf 3162371) (lf 117661971955796) (lf 11953832472922519257092)))) (node (node (node (lf 11074084997) (lf 12175328519692063703106) (lf 3211559) (lf 917606)) (node (lf 1253401) (lf 48934106603593) (lf 3506545) (lf 1253401)) (node (lf 95668720124038) (lf 12986944727638820388896) (lf 139648446742556) (lf 95668720124038)) (node (lf 68723839311931) (lf 7986798679) (lf 12080431156) (lf 68723839311931))) (node (node (lf 22541666164741) (lf 16040730831) (lf 3408193) (lf 22541666164741)) (node (lf 121506840682651) (lf 1008925627905638552) (lf 83572547584016) (lf 121506840682651)) (node (lf 7315267629) (lf 13208400242012121219110) (lf 139648580960286) (lf 7315267629)) (node (lf 69823350956091) (lf 68726792364093) (lf 16912449600) (lf 69823350956091))) (node (node (lf 7674638247921714299016) (lf 6107603027) (lf 3211601) (lf 7674638247921714299016)) (node (lf 53330676293663) (lf 139103053717709) (lf 10939990040) (lf 53330676293663)) (node (lf 62126769446957) (lf 1957999) (lf 15033720928) (lf 62126769446957)) (node (lf 1597507) (lf 14093884496544365527102) (lf 16912449603) (lf 1597507))) (node (node (lf 99516339626131) (lf 121510599237781) (lf 3473761) (lf 99516339626131)) (node (lf 1008894837821505680) (lf 140202833862875) (lf 10469269532) (lf 1008894837821505680)) (node (lf 99517749035156) (lf 958547) (lf 14227767336) (lf 99517749035156)) (node (lf 954875284410613892) (lf 3293443) (lf 14227996756) (lf 954875284410613892)))) (node (node (node (lf 13221798021) (lf 1695939) (lf 3408169) (lf 16913358972)) (node (lf 87971199090824) (lf 48934106505241) (lf 3375485) (lf 87971199090824)) (node (lf 2751782921) (lf 141302345490593) (lf 98966650126366) (lf 2751782921)) (node (lf 68723570810909) (lf 8523849851) (lf 138550545711156) (lf 68723570810909))) (node (node (lf 40134926082057) (lf 1712209) (lf 3547567) (lf 40134926082057)) (node (lf 86441664369572614550765582) (lf 1810525) (lf 98965710602256) (lf 86441664369572614550765582)) (node (lf 15906349229) (lf 909419) (lf 12080930868) (lf 15906349229)) (node (lf 69823216607263) (lf 14020088509751603462204) (lf 14227767363) (lf 69823216607263))) (node (node (lf 12013707411) (lf 14430150867) (lf 3473749) (lf 12013707411)) (node (lf 53328528777233) (lf 9298167940976811278492) (lf 10201096216) (lf 53328528777233)) (node (lf 62126769446929) (lf 140203773255855) (lf 1925283) (lf 62126769446929)) (node (lf 811075) (lf 1153061709118554302) (lf 14227767368) (lf 811075))) (node (node (lf 117108525703317) (lf 990910679573102740) (lf 3359079) (lf 117108525703317)) (node (lf 1351843) (lf 140202699612375) (lf 10469507100) (lf 1351843)) (node (lf 1458342) (lf 1007699) (lf 876584) (lf 1458342)) (node (lf 56630687899719) (lf 3449251) (lf 14362132566) (lf 56630687899719))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a60ff829b0505 0x18ae02180450019 0xf52316c16502f9 0x954143462f873e) (w 0x1ec03e810c850f 0xdec1bf83d4821b 0xa2c1bd82848c63 0xa2e2558462850b)) (q (w 0x128c2504633888a 0x60a31bc4730c6b 0x7241ef8183829a 0x18ee1ac83d28c73) (w 0x89c026804f00ad 0xbf417b8226809f 0xf141c2827a85ef 0xe161d483c485fb))) (q (q (w 0x18f612a829704d9 0x18fe03980810019 0x127c320c4ab0951 0xe5417983bb07aa) (w 0xf9c1c24643873e 0x191e2cf85a10c8b 0x292324c3eb0b59 0xacc2ef464b81d6)) (q (w 0xad42f1464d89c6 0x128c208464f89c6 0x1946042827a8823 0x194e23184ab08b1) (w 0x16da32ac4a3086d 0xf2232bc5b907ce 0x12ac23846598752 0xc5432ec4a90cb7)))) (q (q (q (w 0x1986183828c8cbf 0x147c2c885a104be 0x125423446638b26 0x72c0c04665890a) (w 0x19a60e5817c8ccf 0x11cc335c4a308b5 0x19be33484f28cdb 0xa0c32dc65b08c5)) (q (w 0x11e623d84788ce3 0x19ce0ea83150876 0x117233ac6690b71 0xea41e346778936) (w 0x19ee25584348cf3 0x19f627e80850a0d 0x19fe1ec83590b69 0x11fc340c4ab0919))) (q (q (w 0xc1e18382908d07 0x1a162d080850bf5 0x114a343c4710629 0x49410b842908de) (w 0x9ac1bb827088a7 0x4941fd842a84d7 0x1f403f85908857 0xb6413d467d8cfa)) (q (w 0x1a2e0b281748d13 0x5d2346c66d062d 0x70c099468f835a 0x19ee33d84a88387) (w 0x4ca138c68d04e1 0xc7c146469186a6 0x1a56255847e8d27 0x5fa1d2c3a507a9))))) (q (q (q (q (w 0x10a409246978712 0x1a0634084a88853 0x19ec31d469987a6 0x3234dc1d50726) (w 0x5fa28dc51b0a4a 0x1a3a292c1010206 0xa842c8468f82ca 0x7cc13c469d8b1e)) (q (w 0x138c15084e48d3f 0x1ec038800c8d43 0x15d4150857680f7 0x1a9632a84a08d47) (w 0x832353c0d709a5 0x126c23346a983d2 0x1ab614184af0d57 0x11d4357c49b0891))) (q (q (w 0xc54359c2130d63 0x1ade1d483dc8d6b 0xe2a35cc49907e5 0x6ac09946bb8762) (w 0x1ae422846bd834a 0xc5235cc2170002 0x12841dd46bf88f2 0x18dc1dd46c187fa)) (q (w 0x1142362c3170d87 0x5940bb46c78932 0x1b2e17482828d93 0x128c22346cd872a) (w 0x4240b946cf88b6 0x69c0d781328da3 0x1b4e32e83d4834f 0x1b560de82f1062a)))) (q (q (q (w 0x4ca1fcc3fb07f1 0x5dc0ba81c10276 0x11aa1fdc1650c5a 0x74431746d788f6) (w 0x127c25783110776 0x119c20183ff08e2 0x9541ca828308c6 0x746163838d073e)) (q (w 0xe44164806b04d9 0x100e1cf83ba87ff 0xc42233c637062d 0x91c18b46718ce2) (w 0x1b0e36183108db3 0x11321d7c3af0265 0x1004207444d88f6 0x19de33b84a4881f))) (q (q (w 0x1b6e1dd837f04d9 0xfce1fa83f30001 0xe5413686530d95 0x5940b943f584aa) (w 0x1b760c9838a8d97 0x108a36fc1650b35 0x91c10944238802 0x1006200842e8dc3)) (q (w 0xc5a217c1090d95 0x62c2c446e38d62 0x1b9e0c385a68dcb 0x492374c2470419) (w 0x114410b4427884e 0x6a40d1813288a3 0x1bae2d984ff0347 0x1284134837f0775)))))) (q (q (q (q (q (w 0x124a1fec3fd08b6 0x1bb623b8493892a 0x5d2377c31706de 0x125422546f18276) (w 0x13fa206c40d0897 0x102a379c0e301b6 0xfbc000440b8cd6 0xba40e843ef87e2)) (q (w 0xfc60da862c83a3 0x16aa1d7c347075d 0x18b237ac5790316 0x1be628e86f78396) (w 0x116a37dc3a907bd 0x6242c446558caa 0xa1432d83148dfb 0x15e417485868dff))) (q (q (w 0x16140c285b68e03 0x15e40c285aa8e07 0x16a40c285768e0b 0x1c26255841c8e0f) (w 0x954164868d07fd 0x1c3607380a08e17 0x97c146407b80f6 0x196e32d830e8e1f)) (q (w 0x1c462c381850b71 0x13fa389c15f03a9 0x4ec0d94715833e 0x1c5e08581768277) (w 0xf5238cc25f04f9 0xeea38dc2f3037a 0xb4431e86778cee 0x1c761c7819f00d6)))) (q (q (q (w 0x1b2a38fc1190671 0xe0419a410b8216 0x5fa391c2890e43 0x1bf637e872582ca) (w 0x1a4393c2d10c79 0x1cae156839a8e53 0xe7c168867704d9 0xd641e84677871a)) (q (w 0x1cbe168826c8e5b 0x4ca340c68106d9 0x1a041e847318212 0x102e205809a8e67) (w 0xe6a39ac49b095d 0x4a40b047378562 0x73a39cc147039e 0x85239dc1270252))) (q (q (w 0x108c09146cf8d9e 0xe4c33f803f096a 0x1b2c08385af0b4e 0x6d40a481cf0322) (w 0xa4431682e105f6 0xfa42dc82ad021e 0x6242c485ab0e56 0x5240be44238dfa)) (q (w 0x1cfe132828e8e7b 0x1ca2384c70908c5 0x59439e4729871a 0x1d0633a85208e7b) (w 0xa2419d809506b2 0x16bc2da839703fe 0x1254255846908fe 0xfc0918421083a))))) (q (q (q (q (w 0xac42d485a704aa 0x1b2c083839b0526 0xfc2d3442182ca 0x12a4255841d0246) (w 0x43c31681b507a6 0x41c2d78359073e 0x16e41ca85b50d96 0x108432485b707d2)) (q (w 0xc3408781890b12 0xa22210c6fd0846 0x4ca23fc1230e12 0x4040d281ab0e7a) (w 0x7fc23f47098b66 0x11fe14c8255007e 0x7bc22b849d0881 0x80c1a5824f04de))) (q (q (w 0x26401f803b006e 0x48c19d836906da 0x107c240848f08ba 0x128425284a30936) (w 0xde1c6829904aa 0xeec168873d0dd5 0x43c1868359006e 0xe340ca85a30202)) (q (w 0x162438485b7073e 0xa2201bc5af0312 0x3201dc33b0cca 0x1bac03b8087022a) (w 0x1c242db867709fe 0xdc08386c900ca 0x6242c485a50202 0xde14c8255032a)))) (q (q (q (w 0xc9204cc0950e81 0xafc2db835105ee 0xc9c13683b90666 0x8fc1b1837506fa) (w 0xcec19c80c903d2 0x121c04d82110426 0x127c204844508b2 0x1b24255847b00ca)) (q (w 0xa24083846308d6 0x16942d781ff08fe 0x16d414c82550b66 0x2642d3803f07d2) (w 0x43c2da80370b72 0x6540c4858902ca 0xdc1cb85ae806f 0x12bc1f883d2806f))) (q (q (w 0xcec0f7c4830936 0x16bc1ac85a703fe 0x16e42da839f072a 0xe6c32483e90b6e) (w 0x108401b85a90562 0x62418684230b12 0x26a01bc6fd021e 0x5fa127c213081a)) (q (w 0xe0419c4299805e 0xc9624d849085ef 0x59414c873d022d 0x150c2c4816502fe) (w 0x45a01bc189006e 0x1a5c0be83278292 0x8e410343338712 0x1a4a204c333051a))))))) (q (q (q (q (q (q (w 0xa401780a50d2e 0x10262a185a50812 0x3ac10480290149 0x12bc1e882f30a42) (w 0x16dc1cf82b50b4a 0xd641c9830d0c92 0xfa42dc85af0b6a 0x67c0b7440d8b56)) (q (w 0x3c4032858909fe 0xa6405280a302ca 0xdd408c82090052 0x120c19a833b0706) (w 0x1024206849b085a 0x137415a85a503f2 0xc3432485b7006e 0x16bc2da83590726))) (q (q (w 0x169a08cc3e90b72 0x12ac246836d0496 0x130417983d10952 0x29432580f30a42) (w 0xdb2104c39f056a 0x130412581b50d32 0x9c02185a70302 0xdb21c1c39f0412)) (q (w 0x1304255824b091a 0x5a41e9862b0952 0x43c0c0817f036a 0x150c2d281ff0676) (w 0x8242d383590726 0xc3432485b7073e 0x16e42da83590726 0x2ba104c48307d2)))) (q (q (q (w 0x30c0b481670576 0x3ac0be807b0646 0x6d417082f30a42 0xdb41e983d1047e) (w 0x82424d8491095e 0xad42a185a50706 0xc3432485b7073e 0x16e42da83590726)) (q (w 0x9c052407b87d2 0xc7c34b83330413 0x1ec2d58291051e 0xad42d785430232) (w 0xc9a03dc03709ba 0xa3c0bf817d0532 0x28c078808e8233 0x1c0018027014a))) (q (q (w 0x5fc0be8149022e 0x18f43298288811f 0x9541cb81ff052e 0xad403d839a8647) (w 0xce203dc03709ba 0x43c0c04383823e 0xcec1ac84ee8813 0x107e39a8482881b)) (q (w 0x1212210c39f0e65 0x149408c4423892a 0x10b615a839a8233 0x19da220c32f04f9) (w 0xbcc29a445780ca 0x5fa22ec6070c4e 0x10740918463821e 0x282091c4a90956))))) (q (q (q (q (w 0x4ea20ec0a5002a 0x4ee0bb81750322 0x29405080730c55 0xc94224446b81e6) (w 0x18414c800c864b 0x1372030c28d0522 0x89435d4037806e 0x17a2224c1e503ce)) (q (w 0x9f223dc60503fe 0xd64210447f810a 0xfe61fc80008903 0x1216312815d099d) (w 0x73a247c3950e35 0x18b40a484918322 0x12560b283cf02fe 0x70a250c1bd0c85))) (q (q (w 0x4b40d941c38392 0x12a61d48638894b 0x594316814902fd 0x75433d83d88957) (w 0x12ac099463986b2 0x84a0d2c1ab034a 0x92c1ac836d064a 0x18b425584908357)) (q (w 0x12463788176864b 0x190e17981bd0c71 0x43c329c1b50301 0x3ac19281748cf7) (w 0x292349c1650142 0x18fc0308027063e 0x57426046998102 0x195632a81d48d77)))) (q (q (q (w 0x1a660b2869902fd 0x132e0ad81590995 0x1414247803d0245 0x1aea378c4f50972) (w 0x169403d85b508d6 0xf409183d88d77 0x188c26685eb06b2 0xe54140861908ba)) (q (w 0x128414b85268247 0xe340ce82d10cee 0x11761cf84cb0de2 0x17dc2f9819d0c85) (w 0x48c22e867d0a52 0x41c194838b04a6 0xc940e781730326 0x132c052864b0192))) (q (q (w 0x5ac31f846b004e 0x6d4255816502fe 0x21403e80650c5a 0x1122083c3950d26) (w 0x17440f281e70dba 0x17b422d863c8247 0xb440ea84370946 0x145c06e838d033a)) (q (w 0x133c24286270d0a 0x1aec091846b020e 0x1a4c0da806500fa 0xfa40b2816b0c5a) (w 0x1c5a083c39b07d6 0x37434d44378102 0x13140ce839f0bfe 0x181c30486050996)))))) (q (q (q (q (q (w 0x1f434c846b0a12 0x1a4c35d81b50246 0xfa41f581070c5a 0x1282083c39b02ca) (w 0x6aa091c2d1033a 0x10fc21e41ab83fe 0x12d4224c1d5087b 0x11760de81d488b7)) (q (w 0x18b2235c1a502e9 0x59423544858386 0x12ac1fd832488d7 0x41a250c16502ea) (w 0x7fc01d4107856a 0x1af201dc39506b2 0x152251c1650952 0x45c02ac0270056))) (q (q (w 0x16d40ae84c101da 0x68c0d9813d02a6 0x18b419281910d7a 0xf3c255816502fe) (w 0xec2d740ed8b66 0xa7c09ec521012a 0x13360e087308953 0x5cc2d984cf8c5a)) (q (w 0xdc0b284ab01da 0xc7402c463f820e 0x12a42d58291063e 0x94c01382990056) (w 0x64c194838b022e 0x13042d3863f039e 0x54c1cd85b502ba 0xf3c255817f0c5a)))) (q (q (q (w 0x46c26e80ed02e6 0x12a60b28107006e 0x9542da84cd0279 0xac42d585a90b4e) (w 0x5cc2548293055a 0x137401b811b01da 0x59431685b3020e 0x102c39440ed8956)) (q (w 0x1af437585b70196 0x16a42d386d10b66 0xa4c15880650132 0x1cac1cd84910b56) (w 0x19d41f484850a42 0x16cc25580ed0b72 0x41c01b812109ba 0x56c277403782ca))) (q (q (w 0x32e01b818b020e 0x3b600380030119 0x121408b81a30922 0x59427684ab02fe) (w 0xe6c158849509e6 0x46e08380370316 0x18ea090c4ed0349 0x18b424d81b5095e)) (q (w 0x13ac0ff840d0906 0x102e1ca839f027b 0x1242090c12109e2 0x4cc27884d108ae) (w 0x6440e386bd0346 0x10360ca816509da 0x10340bd810f0241 0x13bc12a811b0cde))))) (q (q (q (q (w 0xc3432782b109ca 0x41c0b2839b0526 0xf6208dc0370316 0x7fc1ac833b083e) (w 0xbcc2758121872a 0x19e2158c4d3037a 0x13bc15884f3065a 0x42424242b18d96)) (q (w 0xac4278840b09e6 0x118c36584ef09da 0x46c1cd830d0c9e 0x41c01b818b02ca) (w 0xac425584ce8563 0x41c276811b0d96 0x9fa08dc0370316 0x120a158c6c9065e))) (q (q (w 0xe5409e440b8936 0x5940bf810f09e6 0x13bc27184f3073e 0x46c1f483eb09e2) (w 0x46e01b818b020e 0x108402c824b096d 0xd641c980270056 0xc7c18e84eb022e)) (q (w 0x5fc030873905c2 0x42c0ba84ab0c5a 0xab40b284e1064a 0xfac27883e909e6) (w 0xcca030c72b09de 0xa44146813d8532 0xab4271806105f6 0x594065811b09ce)))) (q (q (q (w 0x149408380370316 0x1860b3817c806f 0x32065c0270019 0xe240b4828f0052) (w 0x29420e80ca820f 0x32e0be818102d2 0x16d208dc1ff0505 0x1ec192c4c102ba)) (q (w 0x116c38d440d830a 0x6741ca81bd073e 0x13f42cf85a10996 0xfac20685890a3e) (w 0x3c4079842d07d2 0x103601b80c901d6 0x28220ac43f0829 0x67433b842180ca))) (q (q (w 0x6ac2cb445784aa 0x1c4018862b097e 0x115c27e80a1014a 0x16740ad858f052e) (w 0x16242c6859f0b42 0xfa420682b5006e 0x18aa0d5c42d07d6 0x13fc05080a500e2)) (q (w 0x57426085a70e3a 0x16dc2dc85b5073e 0x6ac0c2807b0b4a 0xfac1f4840d056a) (w 0x1d431541ab885a 0x18ec06e845a88af 0x18ac0da819d097e 0x294065867d00ea)))))))) (q (q (q (q (q (q (q (w 0xe7c0ad85970142 0x16442d0859d072a 0xdc2c4858d0b3e 0xfac1f4840d056a) (w 0x292216c1ab085a 0x57426080a108ae 0x1c1c03d85a50b6a 0x10340d5842d030a)) (q (w 0x97c04741ab856a 0x23e15a828d0712 0x5fc0a48027022d 0x29420e80cb020e) (w 0x164c395808f063e 0x6ac15a80370b1a 0x5fc0218326881b 0x32c0ae81070982))) (q (q (w 0xc7c2da80a5083a 0x1ec2d2872b011e 0xdc20681850e0a 0x136a03dc1ab056a) (w 0x23e01b807b0dca 0x23c0c2818909b9 0x6142a1407b80f6 0xde01b807b0a7e)) (q (w 0x1ee10b86c70885 0xebc09981c507c1 0x32e1a383b0811f 0x81a083c34306c1) (w 0x7840fb415d83c6 0x40608081168357 0x44a08bc33d069d 0x3fc086411381f6)))) (q (q (q (w 0x7c60ec81f0821b 0x18ea0fbc3970c51 0xe3439742078726 0xd3e14a83f4864f) (w 0x1c2a0e8c29503a1 0xe4c31c4361852a 0xfd625583fa8763 0x2027c009009d)) (q (w 0x1094092400187ee 0x63e218818e824b 0x104a10bc455042d 0x10fc0c743f7887e) (w 0x49624e8124831f 0x21fdc4990831 0x10cc203400188de 0x10362e8800c880f))) (q (q (w 0x3210fc21f0019 0x78400641e583ca 0x75e0eb800c83c3 0x320f1c1e30019) (w 0x86c00641e783ce 0x896112800c8437 0x32209c5730019 0x170400644198b7a)) (q (w 0x10b62d2800c884b 0x32218c5d90019 0x175400644338bba 0x110e2e2800c887f) (w 0x3222ac5cd0019 0x1724006445789c2 0x120e2c6800c88df 0x89a006c5030019))))) (q (q (q (q (w 0x151c113400b8016 0x160028226892b 0x1252004c009044d 0x157c20642278abe) (w 0x75e2a281d6881b 0x104a082c10503cd 0x152c20c41e78a76 0x10662a784248827)) (q (w 0x10c2212c5430859 0x15ac219442d8ace 0x10ce2b1843e8863 0x115221fc5530885) (w 0x135c22b44438ab6 0x115e2ab846e88ab 0x32237c53f0905 0x35c36a400d89f2))) (q (q (w 0x12561c9867e8907 0xf22027c003009d 0x70c0be4499827e 0x1d404181e68937) (w 0x163c0ff8596893b 0x16741ac85968953 0x66c0ce84fc896f 0x133e15386d8899b)) (q (w 0x135e12c82570d71 0xf82270c2a90735 0xb941d244f98752 0x90c1228216874b) (w 0xd5c17083dc848b 0xcf419f83688a07 0xe9432e831086d3 0x9b2160c2c105ca)))) (q (q (q (w 0x11c433586410c62 0xf22172c31108e6 0x2c21242318462 0xeea1d2c0050012) (w 0x76413444258746 0x72c27c454783ba 0x65e0cb84248a97 0x782212c03f0425)) (q (w 0xe922adc0ff003e 0xe9c1e943a58b66 0x9f411782de8abf 0x14004843e85bf) (w 0x8522b1c6030016 0xa3a10ac3150d62 0x1acc18b457384be 0xf641bc83d68b1b))) (q (q (w 0xf521ecc41f07af 0xb3c36145a58c82 0x97c154827a8b7b 0x17161f386788b83) (w 0xc42119c23304a1 0xf743104251858e 0xc4a2e4c343068e 0xcca2e6c36f0dda)) (q (w 0x19b413645d18a4a 0x2322ecc3110bab 0x177636486cb035a 0x1712314c14f020d) (w 0x19741e842318462 0x68c0ba43d18622 0x1a419340898112 0x76410685ba80d3)))))) (q (q (q (q (q (w 0xabc1cd462b83b6 0x18e603e868e8c63 0xe6a31dc3eb0735 0x9c0f3463f87d2) (w 0x9c15a80a48c87 0x19b615a863a8cbb 0x29414780290939 0xd9a33ac25f0142)) (q (w 0x12cc1eb467f8926 0x161c09185788d0b 0xad41c6863f0e56 0x3ac28e866d0b0a) (w 0x48e2b780f109f6 0x1a3e0b2813b0c59 0x48e09187370aed 0x1a4e32082070af9))) (q (q (w 0x6f40af81d5086a 0xfa42c38583073e 0x12f42b7819d0246 0x3c4079851d09f6) (w 0x19b42c280c901d6 0x5260a481008247 0x1a660be817f004e 0x15f410383590d01)) (q (w 0x12f40da824b02be 0x79c01380430302 0xe7c2c1869902d2 0x29415a863f0b0e) (w 0x15d415a841d056a 0x48e091866d0b0a 0xd6419d867b07a5 0x5721e9c1ff073e)))) (q (q (q (w 0xa3c17c86998052 0x5a4321469b851a 0x1ace15a863e8d63 0x15f2091c1230add) (w 0xba414d86b503fe 0x19cc0af85828d77 0x15bc28e819905d6 0x92435d85870cce)) (q (w 0x12f414d81b501be 0x9c02185750302 0x19d42bc80a50062 0x13ec24e81230af6) (w 0x84233ac0a100fe 0x1abc0ff80a30062 0xa6c18884750afa 0x9ec15f81e90192))) (q (q (w 0x48c2bd857504fa 0x9c05141e98cea 0x9840f3821182fe 0x199a0f4c1e90712) (w 0x147433480a30d62 0x48c2bd82eb0e02 0xae400546c78502 0xa3401481e30472)) (q (w 0x9f411780a3051e 0x7a42bc85c104be 0x15e20f4c53b0b02 0x7a417086c70e1e) (w 0x1b1e170870e83d3 0x28c1c4801904f9 0x1c04175851d0cd2 0x48c2bd86c70af2))))) (q (q (q (q (w 0x7d413e46d183d2 0xf9c2c346d583d2 0x1b760ff86708db3 0x15f414d86eb872e) (w 0x7d413f82bf0aea 0x19d406481230af6 0x1b5412986d103d2 0x9f400c80a28da3)) (q (w 0x7a4368857904be 0x51c119805683d3 0x3dc0e7821d009a 0xf6c060830b0e76) (w 0xbc01681670302 0xa3c1468299040a 0x114c0fd86fe805b 0x8b409c81b9017a))) (q (q (w 0x91c14d85cd0ce6 0x4c0078214817b 0x5540ab8428801f 0x2b405480bd0002) (w 0xa6c123800f0156 0x15f412e81f68027 0x5140c6842707e6 0x57c025867306da)) (q (w 0x4c28e80e9097a 0x15c429c8247001e 0x11c414580210afe 0xa6c18884770926) (w 0x2d405985830192 0xa6c188847d07ee 0x15e42ba81990192 0x15ec2b7802d001f)))) (q (q (q (w 0x19d404e80650246 0x1fc27d849d0106 0x97c007401383d2 0x15ec1cd80130ade) (w 0x127433a80650246 0x3e0f4807f09f6 0x31c0838221015d 0x59c015811507ca)) (q (w 0x19a40e58667070e 0x15e438082eb0a3a 0x48c2bd82e10d8e 0x7a403f8075093a) (w 0x1a54101833a8027 0x6ec0db848d08a6 0x57c12683b106da 0x15d2025c3590726))) (q (q (w 0x4d402540a98242 0x59c0748133097a 0x6d40de817d0a3a 0x160408781150152) (w 0x14ec2bf85710a72 0x2ac0c7404b8192 0x105c28e8125074e 0x12d425e811301d2)) (q (w 0x2a40af815502ae 0x6d40b183b107ae 0x14e4025818102fe 0xd6401080c90afe) (w 0xb612f802c8097 0xb42bc804b0af9 0x161c2b785830332 0x13ec2bd839b07ce))))))) (q (q (q (q (q (q (w 0xb3416782c50b0a 0x274091857b001e 0x13ec24e80830cea 0x3e00981e900fe) (w 0xb84175828d0af1 0x29420e86b08027 0xbac28e86690cce 0xb92025c5790e02)) (q (w 0x27627d806b0592 0x160a054c28b03ed 0xa8418a80bd848e 0xb1c0cd86da8243) (w 0xd642be41258722 0xf9c2c381bd07ae 0x4942c2839b0b06 0x11cc31a866b0542))) (q (q (w 0x35c09084710c82 0x57c22e8586824b 0x4d61cd858307ce 0x1ad40fe82010d71) (w 0xff41d0822b0afa 0x161416383bb077e 0xc425e8249026a 0x28405184fb01de)) (q (w 0x1ac0b6806700da 0x10f431a812500ca 0xa84090847d08e6 0xe442bf85710a72) (w 0x15ec06b800f0aee 0x19e2ba856f0246 0xa42036c697051d 0x4c2bc8389027a)))) (q (q (q (w 0x14ec03382e105d6 0x572033c1230af6 0xccc090c28d0472 0x292092c53b005e) (w 0x5f4060841d0c86 0xa4439f828f0712 0xa40f34125824a 0x5a4060841d014a)) (q (w 0x1a5c0bf8181051a 0x272092c12500da 0x2761c880c901ce 0x12f412480e50d75) (w 0x79c01880430aea 0x6d404e841d014a 0x6042c3870102d2 0x15e414a866702fe))) (q (q (w 0xb942c3409d824a 0x19a416480e1036a 0x1c402f84fb02fa 0x284013806503ce) (w 0xa54025841d014a 0x9242ba404b8af2 0x13ec25e836100bf 0x12c06480e701d2)) (q (w 0x14740928579013a 0x48c2bd856f00ce 0x3e00785770722 0x1284025c1090385) (w 0x14ec2c0862d0d92 0x19e007856d00fa 0xbac00982650af1 0x994090828e813b))))) (q (q (q (q (w 0x15e412a86ea8243 0x1a8c0f3809d0242 0x28c02180450aea 0x15f407085770592) (w 0x147407480a0824b 0x3a40524125824a 0x15d209cc043026b 0xbac1cb867103fe)) (q (w 0x4f62be8255052a 0xdcc2c284830db1 0x516164826d064e 0x51e1ad81fd0669) (w 0x14e40a2838109ae 0x7ac123857f0ae2 0x516164826b03da 0x5141b8837b04d9))) (q (q (w 0x11cc238866b0d2a 0x1a8c2c18247062e 0x4f42bc86310aea 0x79c01081390a3a) (w 0x494032808100e6 0x3842bb82c90afa 0x4f61ac83d6824b 0x12f20a2c1bd05e2)) (q (w 0x15b403384fb024a 0x496091857b001e 0x161c380835907a1 0xa541cd83e70b06) (w 0x16141b983710af2 0xc5a0b6c57d071a 0xd640c6c36d0dda 0x63e351815f049a)))) (q (q (q (w 0x18c41f385830b0e 0xe342c2857d02da 0x15ec07085770592 0x49403384fb0246) (w 0x1a8c346832682db 0xf9c330858504a6 0x9342be818f0b0e 0x15dc16486310b06)) (q (w 0xc5a0c7c06501c2 0x9b4335847300be 0x63c2bc8255052a 0x3842bb82c900ca) (w 0x161c0fc830680bf 0x15f42ba83590b1a 0x28a0c7c0a30062 0x15d40ff858d0062))) (q (q (w 0xdb40c785790afa 0x57c18b84770926 0x17c2c186a3049a 0x15ec07085770592) (w 0x49403384fb0246 0xe84229405f82da 0x65c1a6834b0776 0x161c1f38585033a)) (q (w 0xdb41ad814506ba 0x11dc31a86410926 0xc5c377847308e2 0x3842bf85710a72) (w 0x57c126857d0d46 0x17c28e839b0b06 0x15dc164812502da 0x19c27d81230af6)))))) (q (q (q (q (q (w 0x79414c829080bf 0xbac009809d0af2 0x15ba009c53b05c2 0x16040d2405f80be) (w 0x19e007856d0a76 0xe241e3833108fd 0x19c0ba8179070e 0x3c2b6805f010a)) (q (w 0x17c042868a80cf 0x156a04ec00f0ada 0xe2413081770422 0x2741e1865104fe) (w 0x15b402f808500ce 0x2e43474067801e 0x5d4050832f04fe 0x17c042816502ee))) (q (q (w 0x3e033800f0ada 0x7fc0fb85030669 0x19e17586f880bf 0x15e204ec6f70ad9) (w 0xefa033c70100ce 0xdcc1ea40b988ce 0x5b61b985a4824b 0x15b20c7c6830675)) (q (w 0xbdc0fb41978c5a 0x6de1c3817c834b 0x1aac0dcc1f70af9 0x161c1ca83d5095e) (w 0x6ee12a839d0752 0x954238828b0371 0x2f605e830e83d3 0x3c14981230af6)))) (q (q (q (w 0xf2415f81e90aea 0xacc2bc85770376 0x3c091857b055e 0x2f20ddc1b50aea) (w 0x6dc1e482bf03d2 0xabc15985790aee 0x3c14981230af6 0xf1a05ec1bb0aea)) (q (w 0x73434841b7865a 0x17141f0851d038a 0x15e438082eb0752 0xb8429d8581055e) (w 0x3c091857b017a 0x6ee0708360817b 0x7dc1ac86d70d09 0xa2c0e98686838b))) (q (q (w 0x71612381f7038a 0x2f600783990179 0x74e06b82eb0629 0xf820f4c1c702f9) (w 0xea41f3851d039a 0xa04170870105d6 0x11c414581b9039b 0x3842b683170d7a)) (q (w 0x14ec2c082c907fe 0xa4c0e2857c83f7 0x15ec2ba856f001e 0x5340c041c58246) (w 0x70c1f383df040b 0x7340e285870752 0x7ec27d81a7035e 0x2f4149853b0b02))))) (q (q (q (q (w 0x15d4123856f001e 0x71633581230af6 0x15d40e284650371 0x13ea0dcc1230af6) (w 0x1af40d3856d0376 0x160412381b9039a 0x15bc2ba857b0a76 0x2f62c18123017a)) (q (w 0x2f40dcc2b30aed 0x9540dc40bd801e 0x15e205ec00f017a 0x2f600780bd055e) (w 0x19c28e80d70ce1 0xb1c12a82930dee 0x7fc0e88587072e 0x15ec15785790aea))) (q (q (w 0x2f42c2856f0246 0x19e00782b30aee 0x108c1dd837d0671 0x7dc23284690c6a) (w 0xe5c1638255071a 0x14408341b983fe 0xb8406283e50296 0x6041c3810f0372)) (q (w 0x147425e81cb0cd2 0x161c06480d701ca 0x1462be81ff03a2 0x19a41c3839907c1) (w 0xb84175851d0396 0x15b40cd80510ce2 0x7fc0e8858700ce 0x954149857d072e)))) (q (q (q (w 0x15e41598577058e 0x2f42c2800f055e 0x48c2bd85750ade 0x14603e868a801f) (w 0x942033c3950c5d 0xa9c2ba40bd8546 0x222091c00f09b2 0x52e16784fb0956)) (q (w 0x2f42bb81230622 0x38c29d858108e6 0x13640c3856d02ca 0x53c0c140bd801e) (w 0x14ec2c0814a8247 0x13640c3856d02ca 0x12ac2b6414b801e 0x60e00784d9030e))) (q (q (w 0x5940dcc08b0e2d 0x26c02984bc8377 0x3d404a80bf00aa 0x54c2c386690a3a) (w 0x105432081d500ce 0x11f4238843d081e 0x5fc186829d0622 0x6ec03c81e7036a)) (q (w 0x4ec03280b50092 0x67407183b30c5a 0x14ec0c1808909f6 0x61c2b6858102ca) (w 0x10440a5800f09b2 0xaa42b94049817a 0x79c14c80490af2 0x6ec316813b00f2))))))))) (q (q (q (q (q (q (q (q (w 0x14ec2c081830112 0x13640c3856d02ca 0x4ea024c3b3001e 0x14e0018007011a) (w 0x194172804b0b0d 0x14c0d181750d96 0x160431684ab036a 0xa8c1d980e30a76)) (q (w 0x1242bb82c7071a 0x13640c3856d02ca 0x1dc0f3404b801e 0x6540ce810b09f6) (w 0x194136837f0776 0x68c09d4053871a 0x18b4255805302ea 0x15dc15182c70096))) (q (q (w 0x2f433586350092 0x59429d85810766 0x3c26c81870ada 0x16142c0846a8093) (w 0x61c2b6853b0092 0x79a025c00f09b2 0x5fa02ac08b00f2 0x15b40b284ab0202)) (q (w 0x19e00784d9030e 0x161c17283930249 0x16043168485036a 0xc4423886410a76) (w 0xa8c07181090afa 0x161413385dd00ca 0x19c00380030092 0x3c26c81870ada)))) (q (q (q (w 0x64c19683ca80f3 0x14ec08484ab0266 0x1e415f80898b02 0x99c2ee862d02e2) (w 0x1242c281870ada 0x1c001800f09b2 0xf22033c04b00ce 0x1e61d483e70946)) (q (w 0x12ac35e80890d95 0x1242c2853b0b02 0x13640c3856d0c5a 0xca41c54089801e) (w 0xe6c1e183c10d96 0x12c044827704e6 0x1242c280670aee 0x13640c3856d02ca))) (q (q (w 0x1b4c1884049801e 0x19e33283348097 0x15ba044c3930e59 0x8426b40498092) (w 0x19ac31a826d00a6 0x9c423981eb03da 0x14e4163838d099e 0x91c071857f0ae2)) (q (w 0x128c217402180ca 0x160424880210b0a 0xa4c2c181650a76 0x15d4270857705de) (w 0xe6c02482eb0af2 0x13642b781870ada 0x48c1d74053801e 0x26e0e183e307c2))))) (q (q (q (q (w 0x160404d80530df1 0x59402482e10a76 0x13642b781870ada 0x21c38b4053801e) (w 0x15bc0c3809c810f 0x15d204ec00f09b2 0x15dc15180218042 0x5ec0e1849100aa)) (q (w 0x14ec2c084ab0202 0x160c0c3856d02ca 0x15bc02983e70b0a 0x1474177800f09b2) (w 0x15da05ac049013a 0x124414982a90042 0xc31681c30026 0xbac1778579016a))) (q (q (w 0xf9c2c2809d0a3a 0x14ec2c0858300a6 0x61c2b681650092 0x4e00784d90ade) (w 0x234010c1a9085d 0xa6414882a900a7 0x59400780070006 0x5fc0e081330202)) (q (w 0x147425084ab0c5a 0x4c2c3870105e2 0x15bc0c3856d02ca 0x3c26c853b0b02) (w 0x1612009c04905c2 0x1c8a024c4fb00d2 0x1ada034c28b0d2a 0xd642c380790632)))) (q (q (q (w 0xe3419a858506ae 0xe5c29d858106ea 0x15dc2ba858303fe 0x1cac2bc839b0e6e) (w 0x61c2b680130af6 0x27600784d90ade 0x26c05ac0650921 0x59415f83190646)) (q (w 0x160401084848137 0x15bc0c3856d0a76 0x12205ec00f09b2 0x160404d80bd00f2) (w 0x274232866b0a76 0xa4c14484690846 0x9541cd857503fe 0x15e41cb87370aee))) (q (q (w 0x15bc0c3856d0e56 0x4c2bd800f09b2 0x5ec0da82068093 0xec19a810f06fa) (w 0x12cc024858706b2 0xa2423486d70846 0x7fc1cb825502ca 0x1cdc2bb85750b06)) (q (w 0x1cac2bc839b0526 0x61c2b680130af6 0xee00784d90ade 0x1c00180530265) (w 0x147408081c107ea 0x25431684ab02fe 0x59429d85810076 0x15b439b872b0af2)))))) (q (q (q (q (q (w 0x15bc009857b030e 0xe2be800f09b2 0x13642b78187032d 0x1dc250403b801e) (w 0x14ec2c0808703ce 0x15b400183e902ca 0x3c26c856f030e 0x127a024c0130af6)) (q (w 0xe3416883bb0d26 0x4ec0ce80550aee 0x15b40b2804909f6 0x161c1cf8583030e) (w 0xc1f5858507d2 0x15ec00784d90ade 0x12601d81b50026 0xe4c0ff84630675))) (q (q (w 0x12bc205857506b2 0x15b40b2857d040e 0x16141cf8583030e 0x161c01d81b507d6) (w 0x13642b7800307d2 0x14e009857b001e 0x82c25e815f06d9 0x1ce419d805904de)) (q (w 0xac032838d054a 0xc7417d810f004e 0x12842bb8253063e 0x15cc147829102fe) (w 0x124c0298579055a 0x12bc258866b0816 0xe4c1ac8207095a 0x15d402482990afa)))) (q (q (q (w 0x15b40b2853b0b02 0x161c1cf8583030e 0xc1f5858507d2 0x15ec00784d90ade) (w 0xe01d81b50026 0xd2c2678637077d 0x36c18b400f8596 0xb1c1c685468027)) (q (w 0x12602e81d68077 0xba416480e10621 0xb442a34053852a 0x20c0244055871a) (w 0x2c00281d68093 0x1de1b283d680bb 0x1e61468239051d 0x13e2043c2a90519))) (q (q (w 0x8bc13e409b87ce 0xb7c13d409d84f6 0x2fe06b8310817b 0x292085c0650145) (w 0x107c19a41238192 0x76c1ac8207024b 0xe7c2e5814b83be 0x49404441718bae)) (q (w 0xe7c0ef81db06b2 0x76c15086e8824b 0x97c043418383b2 0x65e1ec8334810f) (w 0xf820ddc2f30249 0x1a220e2c3dd0c52 0x3ac29141cd80fe 0x173c004805c83f7))))) (q (q (q (q (w 0x82e17a82f900bb 0x168c0af824b06d9 0x75a116c0f30986 0x56c1b6422f80ea) (w 0x7dc319862a8467 0x7742dd82470536 0x94e32f83d684a3 0x1702117c083045d)) (q (w 0xaac387426580fe 0x9ce0b4817e84e3 0x39c2e382eb0a45 0xba4128427781e2) (w 0x19b41f385c70bb6 0xe241088332858b 0x752166c54504fa 0x67c21e85a302b6))) (q (q (w 0x2942eb84890192 0x6d41cb82c50672 0xb7e2e1810f004e 0xe2412f869702fa) (w 0xb7a177c1df03b6 0x76c0be817f0232 0xb7e2e5857103be 0xa6c12386e30c55)) (q (w 0x16ec06483210b8e 0x1c7c0b742f5857e 0x113c22284010d2a 0x10c261824b041e) (w 0xe5c17a80a50062 0x16ec0ef81d903b6 0xb4052416f871e 0x21c014831b005b)))) (q (q (q (w 0x67c0b7420f8ae6 0x83c2e182c50bae 0xbbc13c82df02c6 0x1fc0eb858b0a02) (w 0x19403a8083010a 0x172c2b8839b059a 0x176c31f85c682c7 0x190422583d30306)) (q (w 0xe5c22c845f0d2a 0x171c07880a082df 0x9bc01d850100ca 0x7640ee816f00aa) (w 0xb142eb838d052e 0x168a02ac5bb0736 0x4640b2858b030a 0xe4c0cb41198ae2))) (q (q (w 0xf6c17085db06b2 0xa640be8291036a 0x170c08c83330712 0x172c0b185bf00aa) (w 0x15140ed839b0ba6 0xe5c2e5416383be 0x5be0b182af0b86 0x1a54333810f0671)) (q (w 0xbac22285db0a46 0x174c128818305d2 0x171c2e185bb0b7e 0x172c15a82af0566) (w 0x77c0ed816302de 0x5be1f3839a82c7 0x8ba0cbc2b30735 0x74051420f805e))))))) (q (q (q (q (q (q (w 0x3cc023401d8032 0x58c00e80a30142 0x9c014806c808f 0x3ce10e830a80db) (w 0x1fc016c06d0059 0x58c00e84e1045e 0xa6c2e182a10b7e 0x92e14985c70b76)) (q (w 0x170404e82b900b9 0xa3414782390496 0xa842e185bf04be 0xa4c2e385bb0536) (w 0xc7c34d80a48497 0x52a137c39b051a 0x5f40da85cb0726 0x174c1cf826f0712))) (q (q (w 0x19b42eb863f0bb6 0x16ea137c2930496 0x9bc2e185bf052e 0x2840138048859b) (w 0x3ac32580c30302 0x52c1708523036a 0xe7c2e581250376 0x18fc2ed85d3072a)) (q (w 0x175c13785c3059a 0x126149824b0cda 0xaec05b80470179 0x984050827b00c6) (w 0x7d40eb822f02d2 0x6d40b8404782c6 0x170c0c0839500c7 0x28e051806d004e)))) (q (q (q (w 0x18e01380630301 0x1b3424781fb0b8d 0x7740ed828b0c82 0x8b42e340b78092) (w 0xee431582cf06c6 0x127c222848d0806 0xe5403180a5016e 0xe7c2dd83b30092)) (q (w 0x171c06485bc80c7 0x1b4170820b014a 0xe3c03185c3051a 0x9d42c584cd0a02) (w 0x11c051808500fe 0x58c0f983b30092 0x162a023c2b3073e 0x18e0508085030a))) (q (q (w 0x9c428082770b85 0xc5418b82e1059e 0x112c23b80630192 0x171c2b882470c56) (w 0x176c02482b30d66 0x11e2d185bb008e 0x174a031c28d0b85 0xb4c02e4047808e)) (q (w 0xa3c13d809d0472 0x175c155825f051a 0xb142e1405d808e 0x65c017828f0b96) (w 0x740b481d70ba6 0x11c2eb838902c6 0xba403140a38566 0x57c126867305c2))))) (q (q (q (q (w 0x6d439d81390986 0x66407080a30302 0x7342c581d70a02 0x1241c4816502d2) (w 0x19b42e38163003a 0x174c2d1816f0bb6 0x18e02385d70566 0x11a421183390b95)) (q (w 0x7740ed86cd072a 0x28e087804903be 0x97c147820f00b9 0x19b42e380a30b86) (w 0x175c159816f0bb6 0x1dc0e9405d808e 0x10f423884b303aa 0x1b34236828b0dae))) (q (q (w 0x148c178802d0b86 0x4cc0cc80e1038e 0x18c280858b03ae 0x6d40b2816702d2) (w 0x1a5c0c0817f039a 0x176c2d185d300ba 0x5bc0cb801d0b8e 0x15140ed82b30cda)) (q (w 0x1240b181dd0b9e 0x174a016c0470bae 0xb42df85cb00aa 0x1560c185d2808f) (w 0x113402382b50b8e 0x1762dd802d0b7e 0xea42e5839700bd 0x19ac01d85d707ce)))) (q (q (q (w 0x176c2e98183088e 0x77c0ee81db0d9a 0x16ec01685bf0092 0x11a01dc05d090e) (w 0xec023c5c7056a 0xb402a85be8077 0xec234844b008e 0xc7c185403b8b76)) (q (w 0xa4405283db0182 0xccc0be8299004e 0xe6c08c83890d2e 0x740d58219043a) (w 0x151401d85c3055e 0x106200ec02d02c6 0x17d400480050016 0x1cc0408418805b))) (q (q (w 0xce40a181128077 0xe7c1e84047866a 0x38c3534049858e 0x1760e186fa80ab) (w 0xf1409f81910265 0x8f4083405f8792 0x674361406382a2 0x62c26a4077859e)) (q (w 0x15040ba807d0147 0x157425586bd0a72 0x51205bc16501f2 0xc442ac84710c82) (w 0x153417882c90542 0x19b404285550a92 0x2dc27b80cd0146 0x7042b485190a82)))))) (q (q (q (q (q (w 0x158409981c30a72 0x1af40ba81730212 0x5942ae80f90956 0x62c29c40a38c5a) (w 0x2f6123858c816f 0x156205bc0b70a81 0x91c18784710152 0xb1c12a82eb0ac2)) (q (w 0xa4c2a685510a92 0x15941cd81970c62 0x135437b85190146 0x2d413640a9816e) (w 0x2fc239866b090a 0xe34163825505d6 0xacc157854d0aa2 0x5942ae80f90526))) (q (q (w 0x1bdc28c80a30aca 0x2d62a080b709aa 0x3ec1cb81ff0671 0x11c434a855901fa) (w 0x2fe123829b03a6 0xa4414682990ba1 0x2a40b2862d07b6 0x2fc2a440a9816a)) (q (w 0x15042b080a90aa2 0x1552054c6f70a32 0x2dc26a80a90d66 0xd640f783368153) (w 0x3ec2b085590726 0x2a42b4839f01fa 0x11fa051c0a30aca 0x1b405240a98566)))) (q (q (q (w 0x2de156863e816b 0x28c29e81850a71 0x7426f40a38a82 0xee042803a803b) (w 0x8c205fc0070241 0xe5c03440c38752 0x30e1f380c280d3 0xa2207cc6cf04d1)) (q (w 0x7fc14f825d0122 0x7fc19a4091872e 0x96012811281f7 0x3f61cb81ff0511) (w 0x31406380e7015d 0xbc41758608815f 0x14ac1748536818f 0xf9c35b40c7818e))) (q (q (w 0x9ac0f684d68227 0x28c1db834b04da 0x5040a1836c8233 0x49632f80888243) (w 0xa4209fc02f0521 0x1a041eb41418052 0x51605183ee8287 0x20a5c0a307f1)) (q (w 0x28c21540018146 0x28e051845282a3 0x58e15482b309cd 0x5be2f782af09c9) (w 0x19ca0b8c1850005 0x58c0b74183848e 0x5be156863a82c7 0xdb20a1c2470285))))) (q (q (q (q (w 0x2422b41ab848e 0x6ee306800b000a 0x6c20ebc14b042d 0x75a096c127025a) (w 0xd3405141d783d6 0x7760ff820c83b7 0xa320efc0370005 0x1f40d941ef8d2e)) (q (w 0x4c4095817302ee 0x5ce0ff81a48263 0x15ca0d2c0710819 0xa3a0d9c101005e) (w 0x1a540b941fb805e 0xbc0ae41738516 0x82e1ae80a2805f 0x3ea0d9c2a90365))) (q (q (w 0x494238837d0d2a 0xd641c98247062a 0x420d420f85d2 0x9942884001808e) (w 0xafc16382cf0bea 0xbc40698124808f 0xa6c174830e824b 0xa6c107421d848e)) (q (w 0xe2414c815c841f 0x88c170828d0522 0x16cc0c5858082bb 0xb840ca86728447) (w 0x1bec0898679036a 0x56c1a0834307ce 0x179c12385b30b02 0x434288422d8c3a)))) (q (q (q (w 0x19cc0ca819d02ea 0x5943168131036a 0x56c09581850b36 0x179c12385b30b02) (w 0x187c11184ed0c3a 0x1aa413f410d845a 0x17d428881ff00fe 0x11c16382cf0c06)) (q (w 0x1abc23c8317057e 0x1442023c4390876 0x6540ce859b00a2 0x6d402381d5030a) (w 0xb842e483e50732 0xd1c116861f021a 0x16cc2c0815b0686 0x13b430e85e7048e))) (q (q (w 0x11e30a83cf0446 0x97c1c581850dbd 0xa8414d85f50c06 0x16041a28347008e) (w 0x402023c5e70b66 0x199c1cc80518412 0xd0c1a381cb07be 0x32406b8531025e)) (q (w 0x88c27685b3008e 0x125c0ae86be808f 0xd6430181ab055e 0x16040ad8615041e) (w 0x18742f382470b66 0x11c310822309da 0xd643298142821b 0x56c09786150366)))))))) (q (q (q (q (q (q (w 0x188430e85b30b02 0x180c15085f5008e 0x4ae2f3810d0536 0x97c09582e10519) (w 0xa8414d85f50c06 0x4362f3810d0526 0x4e4050841d0349 0x32411184ed055e)) (q (w 0x35c29880e50992 0x16cc08680e10a22 0x6d42048172821b 0xd640d58143091a) (w 0x18742c0815b0c2a 0xba41ca85b30bce 0x11c310810d0c06 0xe4c3568088808f))) (q (q (w 0xe0420580fa821b 0xe4c044810d095e 0x1832086c1ff06b2 0xcda023c04703be) (w 0xd64044812b86fa 0x4c637b8526825f 0x4f20aec6390a2d 0x13ca09ec12f0cf6)) (q (w 0xdc2d641a582ba 0x85c115836e8367 0x152c2904223848a 0x124407f8484845b) (w 0x167c31381650d92 0x56c1b7422f808e 0x4ce02381328463 0xfd2027c047009d)))) (q (q (q (w 0x11c0d34245808e 0x68e02381a2834f 0x1af20e1c0470385 0x11c047424b808e) (w 0x9be02384a0811f 0x1212138c0470945 0x11c24d4275808e 0x16023800484ef)) (q (w 0x2a004c0470011 0x11c02f400b808e 0x11e023805c80bf 0x16e07e805b00dd) (w 0x13a202ec00508dd 0x1bdc28b406f83be 0x70c1f040fd89ea 0x2c004805c8513))) (q (q (w 0x40c07f817680bb 0x40e073852081ff 0x2be0838221015d 0x4ca078c0f109fd) (w 0xe920bbc1c70382 0x59404c41c785aa 0x7b40eb409989ba 0x186030813283af)) (q (w 0x1752156c6ed06d9 0xaee12a80530592 0x165a162c3e70cb1 0xd4c09940898112) (w 0x1f40d18178859b 0x185c164821c8347 0x87630d850d0c16 0x12fa0edc34b03b5))))) (q (q (q (q (w 0x18c1f242df81ca 0xa640f140c5818a 0xbbe0c384e88533 0xbd6123865b03ed) (w 0x7fc0fb837d00cd 0x19e1ac82e9021a 0x1b5c21184b30279 0xbde0ff828308d2)) (q (w 0x4f634a86410279 0xbda17cc66d0c15 0x1bb418a42f7872a 0xb6c0e342fb86ce) (w 0x4f61ca813c838f 0xe5412a80670b69 0x16b4183c5a70b5e 0xc6626e83118cda))) (q (q (w 0xea41ef823b09f1 0x71c1a981c30477 0xea42a186790792 0xdaa18dc06b09fe) (w 0x124c370833b023a 0x11a41a4844b0846 0x16d40fb83c5048e 0x8ec1ab82e1038e)) (q (w 0xe5c1d483df09f2 0x16bc0e1811d83fe 0xc6c0d786b30b5a 0x95403584ff0b4e) (w 0xa22035c5430ade 0x1164145828305c2 0xf241a982bf04da 0xea42a182550cf2)))) (q (q (q (w 0x72408e41af872e 0x8b208ec543034e 0xa0c0e3c2e105d6 0x13fc1ff84590516) (w 0x6bc35985ad023a 0x169c2d7839703fe 0x13742b785b900d6 0x1ae12a83910632)) (q (w 0x5e40ba8387036d 0x1654033859c823b 0x7120bcc3950b2e 0x1f416e82210572) (w 0xea406183c9023a 0x19b418885b904e2 0x13742c4854304ce 0xc1c324406b80d6))) (q (q (w 0x1ae1d9806b0cae 0xe6a061c1890005 0x7640eb411d856e 0x6be061806a8313) (w 0x6de0bb824b085d 0xa0413381df0239 0x16ba08ec06b012e 0x162431681b5092a)) (q (w 0xa1c36b84b3035e 0xecc32b82e9072a 0x148208ec11d0c92 0x254255862d036e) (w 0x1ac0d78589023a 0xe5c07d406b8a86 0x36606c850a81f7 0x1bea08ec2f909d5)))))) (q (q (q (q (q (w 0xeb41664107820e 0xd4416d83c4835f 0x8b60b8806a83af 0xd4c2e242878b1e) (w 0xf240d783cc8513 0x8ec08341af834e 0x46e1cb811a820f 0x8c20c8c1910361)) (q (w 0xd437041b18692 0x1860bb80608463 0xafc24981b10c8d 0x91c14182f508d2) (w 0x6c62cb83970952 0xbac04d81cb0a3d 0x16841d981b105c2 0x16520d8c06b04aa))) (q (q (w 0x16740d8823b83be 0x6c6143822d0ada 0x8ec12a830d02f1 0x5e6143822d0362) (w 0x3120d8c35b0415 0x59421b40c58396 0x8b607f82448417 0xaea0b9c39702e5)) (q (w 0xf3c04c423b852a 0x76e19e81da8133 0x9ba0d8c33f0361 0xe4c097424581fe) (w 0x19e1cb8066825f 0x88a143c29b05e9 0xed408c41d983b2 0x88e1f587368233)))) (q (q (q (w 0x762033c29b00cd 0xcf408c41d986d2 0xade0c584f28233 0x149413882890385) (w 0xa260b283e702fa 0x31c365810900c1 0xb2425582870496 0xadc336815d0c26)) (q (w 0x15ac2c385ed0c4a 0x95414082890c36 0x1762030c17900d6 0x62c03540c784aa) (w 0x4f4238805282bb 0x138c31c85e90a0a 0x1ac174815d0bca 0x193c31d85e280a7))) (q (q (w 0x1840bc805302ba 0x29e07780a680a7 0x13ba029c0530005 0x4f627484eb00ce) (w 0xba407082c90db9 0x95430785130c2e 0x7a40db42b7872a 0x18e415b41b782fa)) (q (w 0x5b411d42b780d6 0x18e410e850d08e2 0xe5412a82f7023a 0x1ae15b806b079e) (w 0x155c2968165036d 0x1aa08ec2e905e6 0x77c09e811d07e2 0x14c001825502ba))))) (q (q (q (q (w 0x178a029c17900c2 0x77c030c295052e 0x38c268405380a6 0x194122406b81c2) (w 0x14e030805302f2 0x184029828902f1 0x62c26d405383be 0x4f60b88003023b)) (q (w 0x133a0aec2ad0629 0x12641c2416d857e 0x2c0f041798752 0x7d40f982270012) (w 0x7ce2318172836f 0x3ee08d838101f5 0x152c28b411b86ae 0x876042826e83eb))) (q (q (w 0x436086837f05ed 0x1b22098c1310b1d 0x440f84227810a 0x13a0f8c213041a) (w 0x244000420d847e 0x6145869503fe 0x24607080e50971 0x39614d829d09c5)) (q (w 0x1712017c02f0301 0x8ee13886cb065a 0x7bc0da82e107ad 0x14c2c941818302) (w 0x14c01642718b22 0xdcc1df402d8ac6 0xaf41854289877a 0x45a14bc291051e)))) (q (q (q (w 0x15da08bc1510916 0x5840274151806e 0x3dc10c804f846a 0x98c060830b0e76) (w 0x7ec036820907b6 0x18c403e803b027e 0x5940bf84ab0c5a 0x12440e1826e83f7)) (q (w 0x17bc0b1862d03f6 0x5440b280970a9e 0x12442a7827483f7 0x8d62a7826f02ca) (w 0x83e2fb820f0bbd 0x75421a81730bbd 0x17e4175815b033a 0x19a41f385290bee))) (q (q (w 0x3242d4820f0bf6 0x43c10485f30aee 0xec316817f036a 0x5ac1cd82350cfa) (w 0x7ec0a885f102ca 0x11c40e985a88077 0xbac0b2824703e6 0x19a429485f30bee)) (q (w 0x7ec0a885f102ca 0xec04b864d0526 0x436174810c83e7 0x193414985f30bee) (w 0x5442f885fb012e 0xee01d81f303f6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,562166078355659020871272269344380792389636),(1,40),(2,119860593524869),(4,119860593524871),(5,119860593524883),(6,702641815212294172),(7,2535588436701306430498064354770969),(9,106389051208817216625811481),(14,548888),(16,12148121757),(18,1324083581899038729),(22,9335034403677772824780),(23,13826056382),(27,1843241),(29,116560380502100),(35,9445881522748464136354),(36,2576175540340953888138649257287712),(37,2576168112700238546999185020272672),(39,37056652460366963922535464760712953991),(40,972873188232134809),(41,16979255381),(42,711652310518341665),(45,3813803117797412786468537109240402816371171332),(46,981897982156111924),(47,77380587633858430155210914),(48,123151275712597),(49,1958031),(51,38387564200849228427837513),(52,124825649622825824359596054),(53,702645111263600673),(54,118761685328007),(55,10201333784),(59,2535603292888472296341775363342365),(60,118761685926095),(61,11990861078954968186946),(67,14899929301),(68,115459057173087852092440628),(71,77380661294708645384437919),(72,702640713217089569),(76,9408654712693148090391),(77,140204712902846),(78,972894631594926228),(81,262470492037476332793191841836),(83,7969700589106596290696),(84,959382182505652377),(87,4848045598081031344369510625984654),(90,972895727750684807),(91,17114603735),(92,2535588435190149223542019976560672),(94,279803768724218863351327096840),(95,14497276051),(97,434201),(98,1148555358832427167),(99,2352999702804366491169161411297300),(101,1144052860663316666),(108,8264843959344669401113),(114,83569393999959),(118,954848893111279751),(120,1013398437112578076),(121,9371954918370355814558),(124,2352987321590326626501989864341512),(125,886468435344656946282883637321),(126,815237302916988956),(127,12148039828),(128,11678310534),(129,725165861937610782),(130,124804368744580),(131,1153061709319487662),(133,118757524570133),(134,38387564200849228494987337),(137,140204713033950),(139,37480722275684918933962796),(140,3791296843711222844304677996411036128646430726),(141,886468440103916917299947954249),(142,810731500172902441),(144,1657386790648406055),(145,118757524570145),(146,2576168111189302646918382388240409),(149,13208422764408774385702),(150,103915929854108),(151,115465624213973144219402278),(152,140192564805662),(153,102266259734690),(154,972864940955279496),(156,972864940955279495),(157,9298019300196190748820),(158,12080840769),(159,999917878961823879),(160,999917878961578119),(161,314470926191611300160465256496),(162,1751936540138848260),(163,108203214796074095909396553),(164,12819161222),(165,1842008532686258180),(174,279807697917627081478013059104),(177,119302783664152),(182,106393626095928036101980185),(183,16980386007),(184,532533),(185,124825391341390493196558374),(187,105014904504479),(188,1153061709319733421),(192,14094285368042250559598),(193,18777313066952817363997813958974504992),(196,262470492295739760873408970758),(198,279807697917618074278758318112),(199,13614228611633731125286),(200,860291444757594268),(203,17181614233),(209,6678505071188846551193),(210,9372085499664435216408),(211,1139514621251829917),(213,13577312605487772540976),(215,9445872497402972487837),(216,279808000370424893023302664236),(217,6442975273),(219,119861063303365),(220,117110136520837),(221,1008926177124515936),(225,140200551743650),(226,1153061709118423246),(227,77380661434277897467256896),(230,9335025395928627650713),(232,38388006895679902000398401),(233,106389051190802268360810527),(235,1153060609606656157),(236,1010270297401675909507230244912),(237,309519165997544756919495245870),(238,99135717634043377827258436),(239,225),(240,887298196832829572),(241,896305396087570564),(242,950348591616016516),(243,80273342496808),(244,11946811551),(247,122060287959206),(248,812186592009603548624122880070),(250,77380587507724103134986268),(251,103366958043230825345597513),(258,16040575151),(259,14093884496544566927422),(260,972869339471618183),(261,12147957893),(262,4422070426331175033218964986585169),(264,972875386315767943),(266,240188780625112002195844497416),(267,15053020595190753755202),(269,923326993851793540),(270,1144031415488495769),(271,932334193106534532),(273,16980386005),(274,986377388634980484),(275,117110136406169),(278,12148007060),(279,1134988478414553140),(280,812122821504678280811744927751),(281,13577312605486631624745),(285,1153061709319413922),(290,17047134356),(293,1139514621721690274),(295,1785050137593111554417577196421128),(296,4169428084752600719427),(297,314470019017617729175188652064),(306,990910129816969369),(309,12544200349672429617172),(312,1139528367697461300),(313,1360019),(314,140199880655010),(315,140199679328418),(322,12617996333166656798742),(323,279805582297442758076450619465),(324,1711436585126035516),(325,3383639),(331,76775054659769705311027358),(332,896314193254432900),(344,990910679572979860),(352,314472436869243447634991497248),(354,140204712886460),(367,6641476438212456382497),(370,21103847432788343848839105142306635796),(375,1008889885857685557),(381,279807698323468965197577322528),(382,77380587570808037050065044),(402,79169132568617),(403,102763306749625409193877524),(423,314471832406338143370275766292),(449,108203214751035348977262601),(466,119860593524800),(507,3547421),(509,3252519),(513,14020097521899197399100),(515,3350805),(521,80273342496840),(524,954843394345042004),(526,118757994471557),(528,118757994471445),(530,99135164195684672269000729),(534,1134987379439861884),(536,1143994578694602878),(537,80273342496880),(542,3547457),(543,963850593599782998),(544,972894631594598548),(545,80273342496870),(548,15975173135897138167840),(549,3481929),(552,14610298737421724516418),(554,684627416702812184),(555,1008886589873487968),(557,14130498728526183006240),(567,810728206269186100),(573,117655261208647),(576,314474553264290111770591887408),(584,99517749108884),(585,3481969),(594,1135011021691650204),(596,98961885552692),(597,1482927),(603,98964570234932),(613,79169199677481),(624,17181630677),(641,1153061709117513823),(653,711649014467035166),(658,163),(677,1153061709319749791),(687,14093884494345342009403),(689,981902380337037398),(697,118761685950662),(710,240188176162202194881391362056),(738,140204713017532),(748,2352999702804366491168061698342932),(788,16040706239),(790,1556661),(791,14093884498194169839678),(792,17181630617),(794,3416445),(796,139100368904345),(798,102762974726247580644745236),(800,3383679),(802,140204713017564),(803,8707854093673433104436),(810,12580972226334580670496),(811,141295700901952),(814,1013401736117952647),(817,65288635654557348558962718),(819,17114120351),(820,17114218655),(821,3416405),(822,16980385945),(823,801728155047936024),(824,2393564522011669832017055712854048),(827,314474552157359355011298205716),(830,689132662241525788),(831,1914091971422290000),(835,15200554017583478210592),(837,12617949332),(838,12581116358017210253344),(842,3383655),(844,13826056329),(846,954862083559333940),(847,990910679573217485),(848,954846690396545048),(850,3121473),(855,3449161),(857,17114603673),(858,240188780625112002195978715144),(859,1153061709319880926),(864,15385147574505182036028),(865,2535603292888472296343975930331168),(866,2535603292888472287334577115463712),(868,12148048020),(869,12617949348),(877,7708157486397560741648699153154068),(880,99136086609457797950652424),(882,98959536496665),(883,4832272409),(887,279807093454708266964170965024),(889,85768416796697),(890,14362001433),(891,17114243231),(893,1153061709319880894),(895,240188780625143531241661005846),(897,16912449589),(898,14362001461),(899,14227767349),(902,972864941223780500),(904,17046683701),(905,96718234826099057001496593),(906,702630265642000437),(908,972895731307806868),(912,13208400242012121096262),(914,1482918),(915,841837009925958029095454613524),(925,139650795937950),(928,97864991113246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2613234,get4 s2613234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2613234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xee01d87070b21 0x5461d183a103b5 0x6aa0f9c3ed0735 0x5cc238418f831e) (w 0x4320d5c1d305d6 0x140c14241fb8536 0x172034c28b00d2 0x1bfa107c30305fe)) (q (w 0x8d60ff82470536 0xabc22a818b03cd 0x7940f1828e84df 0x9f20f1c26f0a4a) (w 0x78c1d2426f8552 0x1494112821b043e 0x79c0c583a483c7 0x7840f280a908aa))) (q (q (w 0x1494112821b043e 0xbac334851a8153 0xb1c03382870862 0x158c209816504aa) (w 0x89410d821f03c6 0x64c0be40678a4a 0x8404684908327 0x64c06586b304ea)) (q (w 0x106422180670376 0x78c054802d085a 0xe2c10f821b044a 0x41429281e502ca) (w 0x79c0c283a4805b 0x86c10f802d08de 0x10fa016c525044a 0xbf2033c0730102)))) (q (q (q (w 0x2046c27f0656 0x601c8033072e 0x9ba01cc2eb0469 0x6e12f801f0036) (w 0x7e27981870b71 0xa2201cc0d30071 0x6da054c1a1069a 0xfc35a40cb8602)) (q (w 0x282082c0db054e 0x19f413d41938566 0x68613382bf059e 0x65c0ddc13d0b11) (w 0x41a0f0c59f07ce 0x78e1f386fb040a 0x1a740ad82e10305 0x8642ce81c50b1e))) (q (q (w 0x56c0c641838b12 0x163c34e859d048e 0x44a0f3c5890ada 0x79c16e835705fe) (w 0x162428f80d70306 0x78c0da81cb0ada 0xc3413883e70752 0x2c42e28195057e)) (q (w 0x167c0f083cf0c8e 0xc0c1af81128163 0x75c0d382d500ba 0x191c2e280b109fa) (w 0xf9c1d483cf0a7e 0x1762cf81e104e2 0xafc18b867f08ed 0x91c1f3853f035e))))) (q (q (q (q (w 0xb7411086288163 0x147c06b80b100be 0xd5c0a78589011e 0xd4c107809b0226) (w 0x14fc1a4859d06a2 0xc342c783e70752 0x167c0f082710d3a 0x5bc2ca405d80ba)) (q (w 0x167c0f0827100ba 0x1674086859680bb 0x163c14d805d0b42 0x28c0f58268811f) (w 0x81c2af837306fe 0x11cc238866b0c82 0x63418b815702aa 0x94c17683930582))) (q (q (w 0x8ca04dc24706b2 0x28e2ce84b7048e 0x2c6097810f0301 0x7e419d810f03dd) (w 0x190405882e10522 0x123415780b18d2a 0x167425b80a3027a 0xe4c04785930b12)) (q (w 0x15b42cb805d0b42 0x88c138405d8b1e 0x5bc02e85950b3e 0x17602e85950b3e) (w 0xc3c23886410111 0x91c02e839f058e 0xb1c1c680c68113 0x28e18280ca811f)))) (q (q (q (w 0x2262c8869d0111 0xa32063c45b0c5d 0x86407940cb841e 0xbb4120830e81e7) (w 0xa60148572821b 0x2ac0d882330ad9 0x124c05980a9015a 0x11cc23b83f70c6a)) (q (w 0x1674123831308fa 0x19f40ce85970b1e 0x35c114809d00ca 0x162c2d086630196) (w 0x21c17082670502 0x165412f82ab0342 0x2762c4805d03be 0x77c1d983ed09c1))) (q (q (w 0x17404e83cf0153 0xf3c054805c813b 0x83c154869e8153 0x2a42d0825f057e) (w 0x17c0a786b68157 0x21a02fc3a907c2 0x3bc02640ab8156 0x138a026c05700b2)) (q (w 0x15e2c7850500fa 0x2b603c8699051d 0x10ca03bc0e100ed 0x9dc122402d805a) (w 0x139a059c1650922 0xc92065c4e500a6 0x1bdc10e412f8996 0x53e3528402827b)))))) (q (q (q (q (q (w 0x45a0aac3e70475 0xa540474117867a 0x2ce07f80b2811f 0x207fc29b0355) (w 0x140164001807e 0x49e09384a4800b 0x19a20abc0370b09 0xf6c0be416f870e)) (q (w 0x60e33485348303 0xa6c0fd81d30c4e 0x6860ab8611048e 0x682025c3730095) (w 0x16dc311828b08e2 0x7dc17581828343 0x55c30882550342 0x1740b286270bd6))) (q (q (w 0x17aa0c1c6190e06 0x18440c1861903f6 0x2ca0c1c62302ae 0x21412241a1810a) (w 0x69c1e7822e834f 0xa620d3c08502d6 0x6ae0b2808100e6 0x9b412b82590311)) (q (w 0xf6c1f6418984d6 0x2cc0d5862d0522 0x159c0ab8631055e 0x69c2fc81830c0e) (w 0xd740888336834f 0xb1c05585908223 0xa9c04e84da8157 0x1720d7c58f0d3a)))) (q (q (q (w 0x2ae0ef85950156 0x77c0ebc3b303e5 0x6041cd41e180ba 0x6060f0828f0712) (w 0x7861cd83db005d 0x16720c0c1810472 0x77c2ca858f0112 0x6042d080a905c2)) (q (w 0x11416f858c8113 0xa4405f81e503f2 0x2ac2c4853f051a 0x77c2ca81af0b1e) (w 0x136c04481410062 0x91c2b685890316 0x2a62c781df0b2a 0xd4335810b0311))) (q (q (w 0xc5c2c6835b08e6 0x6bc0558599031a 0x163c0ef8595048e 0x2742c8838d0152) (w 0x165c14881f900ba 0x15b42c4859d02b6 0x167405481230112 0xd62b68589023a)) (q (w 0x147a044c6e50ad9 0x165c14382eb026a 0x16742b6803d097e 0x163c018808909b6) (w 0x77c2ca805d058e 0x27601a859304aa 0x29e27e867d014d 0x1a5436283750705))))) (q (q (q (q (w 0x11c41ae835b02a2 0xb3c18b818d0dde 0xe5c05380e1033a 0x1742c585970952) (w 0xd42c9829b0062 0x77c2ca8247013a 0xf425f858902b6 0x136c2ce856d0b1e)) (q (w 0x16c31e409d8112 0x85c335828b080e 0x111c22281eb03da 0x1b8407c82e705c6) (w 0x9542ce8247050e 0x162c2cc838d058e 0xa6c04e808900ba 0x12a42cb81df0b2a))) (q (q (w 0x16e2c780350b26 0x11dc0e9870d0a3d 0x162412382130896 0x165414d84fd013a) (w 0xd42c984a903be 0x136c02d867d0b1e 0x163202dc59d0112 0xb3c2c480e1013a)) (q (w 0x164c14d805d00b6 0x16e0ef8595006a 0x16a044c37f0d81 0x16542ce82470952) (w 0x163c01a859303be 0xf941ab818e806b 0x72c3338387021e 0xb84175851f0cd2)))) (q (q (q (w 0x165c2548397050e 0x163c2c4859d02b6 0x77c2ca805d058e 0x164c159859104aa) (w 0x74202dc035055e 0x165402e85890952 0x164c159859103be 0x15b201ac035055e)) (q (w 0xd601a85a100b6 0x16e171825b0ce1 0x6ea000c00108e1 0xb3c0094035806a) (w 0x17609b81168027 0x17e204ec35902b9 0xba404740a78592 0x2a60d384f0811f))) (q (q (w 0x2ae16382cf0a0d 0x13ba07cc03b09c9 0x6142d6410b830e 0x45e02985fc821f) (w 0x47628380530a11 0x48e03f80ef0325 0x4d612f82a904f1 0xd208bc1170be1)) (q (w 0xf9c02f413782ea 0x16ac0ce850880bf 0x2c00480048283 0xa8c15385de800b) (w 0x2e33581888013 0x5d616982d70009 0x60602987270305 0x4d20c7c34b03e1))))))) (q (q (q (q (q (q (w 0x16a0c9c175036e 0x1f401a405b8586 0x6be316803480fb 0xe3423084a70db5) (w 0x6a60d48034836f 0xd2042c0850069 0x20401a407380e6 0x22e04580348103)) (q (w 0xd20b2c1650069 0x6b401a41098212 0x6ee3658034835b 0xd20e8c22d0069) (w 0x1bdc01a41d38d92 0x4ee09d803483c7 0xd20f3c24b0069 0x9d401a41eb848a))) (q (q (w 0x7be255803483db 0xd20f8c68b0069 0x82c01a40218042 0x4b60b5812c83f3) (w 0xd20d2c1a50069 0x1c9401a42058c72 0x26604c8034840f 0xd207ec0fd0069)) (q (w 0x5ac0c841a38346 0x5560aa803482d7 0xd2059c0b30069 0x6e401a413d827a) (w 0x69e0d380348323 0xd20d0c1a10069 0x89c01a41ab8356 0x2a605480348373)))) (q (q (q (w 0xd2033c0670069 0x1440bf40358562 0x4ae1bc812a80a3 0x82e0ce838d0775) (w 0x1de1bb837f00ed 0x7c20c1c0530305 0x53c0ea41f1810a 0x56c0a185e0829f)) (q (w 0x15e417885ab037a 0x77c2fe85ff06b2 0x552107c60503ab 0x83c30485530e0a) (w 0x112423e42138c0e 0xa8401083170282 0x17840da81c3048e 0x15e40ad8553035e))) (q (q (w 0x77c2fe82c70b56 0x32438281a10bde 0x18220e1c6050426 0x78a0e1c1c3041e) (w 0x70c29585ab02e2 0x31c0da81ae841f 0x83c304839302e2 0x13140ac80c90bfe)) (q (w 0x5042d5857901d2 0x31e0e1852b01ce 0x17bc0da838d029d 0x154c0b8813d035e) (w 0x3a426281590192 0xb3c2d581410af2 0x77c2fe80e70a12 0x2ba074c1c30a56))))) (q (q (q (q (w 0x5a41f28063029a 0x72c333838702ce 0x3a430480638cd2 0x31c17081c30a56) (w 0xb24150809a815f 0x182404dc5ef036a 0x1c140aa813d035e 0x170c2a986010c0a)) (q (w 0x3240ef85fd0bfe 0x14ac07385090b56 0x178405786070386 0x17bc0b18034815f) (w 0xafc16782c70cfa 0xd60ef85fd012e 0xa4c0708449036d 0x82428481410bde))) (q (q (w 0x194033807d010a 0x6bc059817f036a 0x5c4057803502ca 0x18140ad81df0bfa) (w 0x26c0be40358af2 0x3840ea852b027a 0x8140b286090a12 0x170c2a9860102aa)) (q (w 0x5c40ef85fd0bfe 0xd430385e10c0a 0x6b403e8136806b 0xd601a85aa80cf) (w 0xa2c34a87210505 0x26e173835b0406 0x79c09981090375 0xb4410540af83de)))) (q (q (q (w 0x39e090812a818f 0xea4083812d0791 0x41e03c817481d3 0x1452084c0150e31) (w 0x16d2053c0ab014e 0x88416e410b8216 0x1bd4273412b8432 0x6d4129412d806a)) (q (w 0xe34055834e8267 0xabc05f40ab8306 0x50601b860e827b 0x1b120a6c2990ae5) (w 0x7b20a7c2cf01b6 0x1f40b281370352 0x3f629283cf01fa 0x35c07e81e300a9))) (q (q (w 0x1be03780fd81c2 0x7bc103865d0201 0x3f406480cd0a5a 0x142a0acc06f03c6) (w 0x82404f807d056a 0x7bc1038101004e 0x32407e806f02b2 0x77c0f1852c80df)) (q (w 0x38e03780d101c6 0x15429680d109d1 0x115c070800c80ab 0x38406b84f4801b) (w 0x1ac06c84e881a3 0x9540ce867680d7 0x131c06e850a81b3 0x5c0f781a30122)))))) (q (q (q (q (q (w 0x324040809f008a 0x2ca040c1df0a4a 0x38c0f5409f80fa 0x17f406c81a681fb) (w 0xabc06cc5f1022e 0x1cc00681390526 0x131c07e8065010a 0x184c04f850b01ba)) (q (w 0x2040ef80e30a5a 0x15c0ff80aa813f 0x4e428682af0a12 0x3440488517001a) (w 0x1f404280730cfa 0x77c04b80e300ca 0x27c0f580e10102 0x1f40f5400d81c6))) (q (q (w 0x3406680d70a16 0x5da006c0e303be 0x15429281af0042 0x1aa02ac1df001a) (w 0x36006805503be 0x1617f83030009 0x60a004c0090d41 0xe5c04d4055811e)) (q (w 0x594292827680d7 0x2d4038802c80e7 0xba038c0a1083a 0xbe12f857300f2) (w 0xa3a040c3030519 0x206040828d03c2 0x7241ed813f0201 0x23e1cd817f02fa)))) (q (q (q (w 0xa4c040c0810712 0x13a414f85e28137 0x2ca04fc09b0bfa 0x17c4001810f00fe) (w 0x27c04d85fd00c2 0x984108802c8137 0x4040bd409f8712 0x7c4108813b024e)) (q (w 0x2141cd83e702ca 0x26e04d8293021e 0x1842fe8165011d 0x26c2f88293021e) (w 0x62c274408f8006 0x16b4047809b8006 0x2ae15285e2811f 0x16b2058c3590161))) (q (q (w 0x27c22040b582e2 0x3da04fc0850372 0x3cc1198161041a 0x123409481c104c6) (w 0x2c4057828f0522 0x6bc14c802d03de 0x29404f8117027a 0x5940fc81f300ce)) (q (w 0xe4c14985570006 0x184c1ac85ad016a 0x19e307860b011e 0x6e045801b03a5) (w 0x59400d80bf0299 0xa7c15285fd0be2 0x13a414985570bc6 0x19c177401b80ce))))) (q (q (q (q (w 0x42200dc01b0b5a 0x2fc22b40198032 0xa4c00d80190052 0x6c149806c8033) (w 0xc0c281d28053 0x4f40168017002a 0x56014801b0b5a 0x5a4139814902f9)) (q (w 0x6e0c585ac802f 0x17c400a80ab09d1 0xa4c0eb40158032 0x7e404f4019811e) (w 0x16b414981850053 0x5400c8611022e 0x56001801b09d2 0x19403e80d90a15))) (q (q (w 0x67432a4019802a 0x6d4032850b0302 0x1cc0d780b30042 0x56c2f1809700de) (w 0x16b40c1838d0006 0x16b42f881850c1e 0x2d4014401b8006 0x7aa00dc01b0566)) (q (w 0x2ca014c01b010a 0x16b414080290032 0xc0c2801b0c26 0xa604d80198b5a) (w 0x312033c0190bf9 0x19c274406d82de 0x1ce100823080df 0x1c52041c0830059)))) (q (q (q (w 0x33c29040858336 0x50a045c0d109fe 0xe1c1e5408f86b2 0x17c1a880048137) (w 0xd540b5409f8c8a 0xb141f3800501d2 0x16292864500be 0x138c0ad82470901)) (q (w 0x272055c39309de 0x1c204ec15b048e 0xabc0404071855e 0x1e00380168103) (w 0x16da00bc73b02d5 0x16a405fc5ad058e 0x33e06184dc819b 0x5741d381bf00b9))) (q (q (w 0x34c092825305f6 0x33a02ec2f106b2 0x149404f40d782e2 0xf2c00b802e813f) (w 0x28c19581930756 0x1e40028135010e 0x16dc002c2af04be 0x13fc16482cf0b52)) (q (w 0x35c0b885ad057e 0xdb4058848c802f 0x16e4017c39306b2 0x9342d785b5055e) (w 0x16d407784c1025e 0x33415f809f00e2 0x16b4001801704ca 0x77c0b880d7057e)))))))) (q (q (q (q (q (q (q (w 0x1e629281e6802f 0x11a043c52503c9 0x14940bb40478a4a 0x36629281548147) (w 0x17a06ec5250355 0x1494057405f8a4a 0x38e292814c815f 0x3be1c7819f029d)) (q (w 0x8040498033049d 0x24e0c284dc8067 0x138a07ec1870b51 0x61c2d741098dce) (w 0x7340838004822f 0xabc12f84e107da 0x6240648420800b 0x11c4039810d062e))) (q (q (w 0xa84058844508b2 0xe4c00285a90722 0xabc2dc85af0b62 0x160878185048e) (w 0x67c04280f100e1 0x127c1c7839f0776 0xabc33680b102ae 0x6142dc85af0726)) (q (w 0x5c06b8003000a 0x140c285b4800b 0x1606b80810006 0xc00281850b4d) (w 0x1ac1218686800b 0x63c1ad807a802f 0x11ca035c36f06da 0x91c18782870112)))) (q (q (q (w 0x10c022808680e3 0x31417080708087 0x1ee0ff86b4808b 0x1ea03ac0750105) (w 0x19c201ec03d0492 0x1de07082cf00ee 0xe3c0cf82cf0d89 0x21e0fd84e28107)) (q (w 0x7ec2d3408989de 0x13aa058c5b50b5e 0x7c05881870112 0x16b200fc005025a) (w 0x4b400f80298052 0xa9c273401f800a 0x2c2044c0e50bc2 0x1401a801902e2))) (q (q (w 0x169a00cc711003e 0xdf4000401f82e2 0x2c42dc4001817a 0x35e08b84ea818b) (w 0x13740e381050005 0x12ea072c1ff07ce 0x54c0af803100b2 0x3d411b818d017a)) (q (w 0x7141ab823d057e 0xbac089805f0a96 0x91c1d483e705c2 0x1c4c0ad80408063) (w 0x5140da81d9080a 0xd5c00886fb0296 0x77412d825d030e 0x1abc24981f701f6))))) (q (q (q (q (w 0x8c21e828b0d2a 0x11f4238847508ee 0x94411a80170d6a 0x3940cc8031062a) (w 0x4b412380d703fe 0x64002808907ce 0xc240ba80e88023 0x46008810a8047)) (q (w 0xc606d80e109b9 0x5b402f40118022 0x8d403482e108e2 0x1060ff83a907ce) (w 0x13d40fa81cb0045 0xf9c1e78041012a 0x14342688513023a 0x13443798005025a))) (q (q (w 0x1404480190022 0x65c01d40118212 0x641f380530022 0x4b40148005025a) (w 0x1a540884011800a 0xb9c23881db0006 0x1c418b837d0746 0xb3c04180b900b6)) (q (w 0x16dc011c38f033e 0xa60ff82470536 0x36c009800101dd 0xb3c0ff82470536) (w 0x76c0d880e68003 0xd3434a8493028e 0xde41be83a10746 0x2e4007847108ee)))) (q (q (q (w 0x67c16783170106 0x91c04480db071e 0x170c2ff84e70c0e 0x3e0028605006a) (w 0x61c2db85a30001 0x7401184f08003 0x35c1cb81ff0002 0x42c01882470536)) (q (w 0x16ba000c011001e 0x5c4014401382e2 0x25c00e8013072e 0x8e0008011001e) (w 0x67c16783870089 0x22c2db8669071e 0x4c01180c901c2 0x44007829b0032))) (q (q (w 0xbac03185328027 0x16d41cb807705c2 0x4c30b862308f6 0x14007829b0002) (w 0x13fa000c0110032 0x18c27a400f830e 0x92009c2e105d6 0x1ac09083fb02b6)) (q (w 0x5cc357849308a2 0xc54238847508ee 0xa6c02d80170d6a 0x5e0ff8397048e) (w 0x344050813900e9 0xacc00b80c90122 0x1c405382cb058e 0x134427f80850026)))))) (q (q (q (q (q (w 0x143c14d838f001e 0x144c28685150a02 0x6400280010a12 0x77c05a801f0022) (w 0x3e01a84e68003 0x11c14586950235 0x460ff8425088a 0x137403f82b30119)) (q (w 0x17c0bc82e10022 0x91c14d865705b2 0x2c42d785b7018a 0x4b400085ad0b4e) (w 0x60c2d48003000a 0x5c42da8005025a 0x4e11181568023 0x4b40c180fd0022))) (q (q (w 0xec0654017800a 0x440ab80170026 0x46002812d0306 0xf2009c0b10b59) (w 0xacc049401781aa 0x148200cc0030186 0x5c260401f8e1a 0xa6c00f82eb0246)) (q (w 0x16bc067807f0b4e 0x30c037800f0002 0x6140018019000a 0x5e00180370006) (w 0x1374290810300d9 0xa1c2dc82e105d6 0x16bc16381fb04aa 0x1bc00785a701f2)))) (q (q (q (w 0x4400080050186 0x5c42da8171002e 0x1ba000c003006e 0x4540e74005806e) (w 0xf2c0bf817d075a 0x40d040118136 0x6600380e2802f 0x16e200fc08709d5)) (q (w 0x3a011c00101b2 0x64413381630032 0x78a012c00102ca 0x5c26e40298002) (w 0x59415480188063 0x47c03d40198002 0xa426982eb01fe 0x13bc00f824709e6))) (q (q (w 0x1bc27184eb0536 0x5c006818b004a 0x5940c88019006e 0xc400fc0010006) (w 0x64400c85aa804b 0x66000801f02ca 0x1482018c01f0b69 0x31404c80290072)) (q (w 0x169c01880010b5e 0x7c00b80250032 0xc01b801f0b5a 0x6615780a0802f) (w 0x130405280430159 0x7e06484ff01be 0x4f400f807d0031 0x6600080c9055e))))) (q (q (q (q (w 0x7e15f809f017d 0x592012c001026d 0x40d740318002 0xe600081d0806b) (w 0x7ba01dc00100f1 0x4010403d8002 0x10600081f88043 0x812021c0010349)) (q (w 0x409840458002 0x1660008206808f 0x15a02dc00101b1 0x405940578002) (w 0x18e00080dc80bf 0x2ba034c0010151 0x4006406b8002 0xc9c1bf80c68003))) (q (q (w 0x3e2006c66b0c6a 0x1b600b80030316 0x3dc10c8221009d 0xa5c39d8291004e) (w 0x18c016805100b2 0xabc027c035007a 0x13bc02f8041008a 0x1c6003803100b6)) (q (w 0x1d604083ed0c61 0x1de05d807109de 0xd403881c100d5 0x3b401080a280e3) (w 0x1d403cc01709a6 0x16401e810100e2 0x1c603b803500be 0x28c080802101d9)))) (q (q (q (w 0xe401a8059007a 0x62c0384075802e 0x13a038c1df0006 0x540048041008a) (w 0x1c01880170526 0x10a027c05b00be 0x42021c6130592 0xec14b83490256)) (q (w 0xf403186ef005a 0x91c0208045055e 0x17b430984f30086 0x1c0368001002e) (w 0x16c001805f02b6 0x1432008c071009e 0x15c04e84eb008a 0x1c402f80010006))) (q (q (w 0xb941b8804a8077 0x4178803b0592 0x6f402f806500da 0x584079804c8077) (w 0xac01380f7047e 0x144017873b0522 0xf4031802d00b2 0x10402282af006a)) (q (w 0x4401d860b09d2 0x1c018805b009e 0xc038805f02b6 0x2041f640078176) (w 0xa4c00a839b0012 0xbc40554009802e 0x18c427984eb09d2 0x1c034800307da))))))) (q (q (q (q (q (w 0x1abc0398118802b 0x11cc23a86c50cd6 0xc5c1ae835b02a2 0xb1c123818d0dde) (w 0x20427584e909c6 0x1a41c68009002a 0x1b4000801d000e 0x17c032800302b6)) (q (w 0x1e001818b00e2 0x14b4297808f0a4d 0xfb417080c10022 0xabc31880a5027e) (w 0x40403c80270102 0xd402c803d036a 0xc038805f02b6 0xdc001818b000e))) (q (q (w 0x19402f40078006 0xa541c682c70bb2 0xbac07c818304aa 0x3c000801700de) (w 0x460018037000e 0x5603281950049 0x46001818b0021 0x1c001818b001d)) (q (w 0xb1c00a86c2801f 0xe7c01882e900aa 0x60c1c682950306 0x7a40758050802b) (w 0x540a0401d856a 0x3c03680010006 0x18940148532804b 0x72012c011004a)))) (q (q (q (w 0x1c002401d8062 0x3c03680150006 0x16001818b0002 0x91c032868d04d9) (w 0x184023805f058e 0x134c29b86b30036 0x9412a80110002 0x1b40078183071a)) (q (w 0x342394011800a 0x8403283170a2e 0x17b40518039048e 0x4018817d0052) (w 0xb1c14a8005004a 0x6007806d0306 0x4400280310cdd 0x740008066800b))) (q (q (w 0x62c0038011000a 0x162da80018006 0x137401a80190265 0x169c00b85a90542) (w 0x8ac02e40078002 0x34c10a804905f6 0xbc41238007007e 0x169c00b85a90542)) (q (w 0x141ac83930006 0x16ac0d980010b5e 0xfb2002c0010006 0x18c400e81c100d6) (w 0x142908075006a 0x1600085ab079e 0xcc0fe800b08e5 0x34c032858d062e))))) (q (q (w 0x17c2908247007e 0x16b400484dd0b6a 0x204334801f071a 0x8c2dc85b7016e) (w 0xc42d585a7000a 0x16c400b85a90006 0x4c002c0010b5e 0x1e00180370002)) (q (w 0x33417582870b4d 0x16a412a80530b5a 0x16d42d78005002e 0x1d0400180370002) (w 0x8031000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h75 h91 h96 h114 h116 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u114 Z2675 114) 116) 124)
  have u120 := (R u124 (R u116 (R u114 Z2684 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u84 := (R u124 (R u116 (R u114 Z2688 114) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613234 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1775,Z3339,Z4127⟩,⟨Z499,Z2170,Z3786,Z499⟩,⟨(R u85 (R u65 Z868 65) 85),Z2421,Z3947,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u57 Z2926 57),(R Z4029 u84 84),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z88,(R u101 Z1895 101),Z3512,Z4161⟩,⟨(R (R Z614 u75 75) u92 92),Z2234,Z3874,(R (R Z614 u75 75) u92 92)⟩,⟨(R u28 Z1006 28),Z2477,(R Z3966 u96 96),(R u28 Z1006 28)⟩,⟨Z1520,(R u57 Z3111 57),Z4049,Z1520⟩⟩,⟨⟨Z162,Z2016,Z3633,Z162⟩,⟨Z760,Z2330,(R Z3903 u96 96),Z760⟩,⟨(R u21 Z1130 21),(R u101 (R u85 Z2736 85) 101),(R Z3987 u96 96),(R u21 Z1130 21)⟩,⟨(R u91 Z1591 91),Z3187,Z4082,(R u91 Z1591 91)⟩⟩,⟨⟨(R u65 Z441 65),(R u121 Z2100 121),Z3715,(R u65 Z441 65)⟩,⟨Z793,Z2382,Z3927,Z793⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z2855 u115 115) u120 120),(R Z4009 u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3260 u123 123),(R Z4104 u100 100),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1815 u100 100) u115 115),Z3432,Z4132⟩,⟨Z504,Z2194,Z3792,Z504⟩,⟨(R u114 Z927 114),Z2428,Z3951,(R u114 Z927 114)⟩,⟨(R u28 Z1408 28),(R u121 Z2944 121),(R Z4035 u96 96),(R u28 Z1408 28)⟩⟩,⟨⟨(R u65 Z118 65),Z1905,Z3524,(R u65 Z118 65)⟩,⟨Z619,(R u124 Z2252 124),Z3880,Z619⟩,⟨(R u85 Z1062 85),(R u116 (R u114 Z2571 114) 116),Z3970,(R u85 Z1062 85)⟩,⟨Z1543,(R u121 Z3132 121),(R Z4068 u96 96),Z1543⟩⟩,⟨⟨Z247,Z2029,Z3654,Z247⟩,⟨Z777,Z2342,Z3913,Z777⟩,⟨(R u85 Z1166 85),Z2753,(R Z3993 u100 100),(R u85 Z1166 85)⟩,⟨(R u91 Z1597 91),(R Z3207 u122 122),Z4086,(R u91 Z1597 91)⟩⟩,⟨⟨Z472,Z2138,Z3721,Z472⟩,⟨Z808,Z2388,Z3931,Z808⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2881 u52 52) u64 64),Z4015,(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1712,(R u124 Z3296 124),(R (R Z4110 u100 100) u120 120),Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1842 u52 52),Z3452,Z4139⟩,⟨Z516,(R (R Z2221 u75 75) u123 123),Z3828,Z516⟩,⟨Z943,(R Z2458 u64 64),Z3956,Z943⟩,⟨(R u85 Z1475 85),(R u57 Z2956 57),Z4039,(R u85 Z1475 85)⟩⟩,⟨⟨Z141,(R u101 Z1939 101),Z3596,Z141⟩,⟨Z671,(R u124 Z2261 124),Z3884,Z671⟩,⟨(R u85 Z1073 85),(R u114 Z2586 114),Z3976,(R u85 Z1073 85)⟩,⟨(R Z1547 u96 96),Z3155,(R Z4073 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z335,(R (R Z2058 u100 100) u120 120),Z3665,Z335⟩,⟨Z783,Z2348,Z3918,Z783⟩,⟨(R u85 Z1171 85),(R u114 Z2796 114),Z3997,(R u85 Z1171 85)⟩,⟨Z1609,(R Z3232 u64 64),Z4094,Z1609⟩⟩,⟨⟨Z486,Z2143,Z3758,Z486⟩,⟨Z816,Z2392,Z3938,Z816⟩,⟨Z1331,(R u57 Z2914 57),(R Z4020 u84 84),Z1331⟩,⟨(R Z1737 u50 50),Z3318,Z4115,(R Z1737 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1889 101),Z3501,(R Z4152 u115 115)⟩,⟨(R u28 Z579 28),Z2227,Z3854,(R u28 Z579 28)⟩,⟨(R u28 Z991 28),Z2462,Z3961,(R u28 Z991 28)⟩,⟨Z1512,(R u124 (R u116 Z3095 116) 124),Z4044,Z1512⟩⟩,⟨⟨Z156,(R u101 Z1995 101),Z3616,Z156⟩,⟨Z713,(R u101 Z2304 101),Z3896,Z713⟩,⟨(R u21 Z1086 21),(R Z2618 u52 52),(R Z3981 u84 84),(R u21 Z1086 21)⟩,⟨Z1561,(R Z3180 u64 64),(R Z4078 u96 96),Z1561⟩⟩,⟨⟨Z404,(R u57 Z2074 57),Z3707,Z404⟩,⟨Z789,Z2374,(R Z3922 u84 84),Z789⟩,⟨Z1199,Z2811,(R Z4003 u115 115),Z1199⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3236 u64 64),Z4100,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z495,(R Z2164 u122 122),Z3762,Z495⟩,⟨Z830,Z2413,Z3942,Z830⟩,⟨(R (R Z1340 u92 92) u122 122),(R u57 Z2919 57),(R Z4024 u84 84),(R (R Z1340 u92 92) u122 122)⟩,⟨Z1765,Z3327,Z4122,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1782,Z3341,Z4128⟩,⟨Z500,Z2191,Z3787,Z500⟩,⟨(R u85 (R u65 Z873 65) 85),Z2425,Z3948,(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u57 Z2927 57),(R (R Z4030 u84 84) u120 120),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩,⟨⟨(R u1 Z90 1),(R u101 Z1896 101),Z3515,(R Z4163 u120 120)⟩,⟨(R (R Z615 u75 75) u92 92),Z2236,Z3875,(R (R Z615 u75 75) u92 92)⟩,⟨(R Z1012 u52 52),Z2483,Z3967,(R Z1012 u52 52)⟩,⟨Z1532,(R u57 Z3112 57),(R Z4065 u96 96),Z1532⟩⟩,⟨⟨Z172,Z2019,Z3635,Z172⟩,⟨(R Z773 u75 75),Z2332,Z3904,(R Z773 u75 75)⟩,⟨(R u21 Z1142 21),(R u101 (R u85 Z2742 85) 101),(R Z3988 u96 96),(R u21 Z1142 21)⟩,⟨(R u91 Z1592 91),Z3200,Z4083,(R u91 Z1592 91)⟩⟩,⟨⟨(R Z455 u75 75),(R u121 Z2102 121),Z3716,(R Z455 u75 75)⟩,⟨Z796,Z2383,(R Z3928 u100 100),Z796⟩,⟨Z1235,Z2862,(R Z4010 u120 120),Z1235⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z3262 u123 123),(R Z4105 u100 100),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1819,Z3433,(R Z4134 u115 115)⟩,⟨Z505,Z2195,Z3817,Z505⟩,⟨(R u114 Z929 114),Z2432,Z3952,(R u114 Z929 114)⟩,⟨(R u28 Z1411 28),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4036,(R u28 Z1411 28)⟩⟩,⟨⟨(R u65 Z126 65),(R u37 Z1911 37),Z3525,(R u65 Z126 65)⟩,⟨Z621,Z2253,Z3881,Z621⟩,⟨(R u85 Z1064 85),(R u116 (R u114 Z2579 114) 116),Z3971,(R u85 Z1064 85)⟩,⟨Z1544,(R u121 Z3137 121),(R Z4069 u96 96),Z1544⟩⟩,⟨⟨Z261,Z2030,Z3656,Z261⟩,⟨Z778,Z2343,(R Z3914 u120 120),Z778⟩,⟨(R u85 Z1167 85),Z2767,(R Z3994 u100 100),(R u85 Z1167 85)⟩,⟨(R u91 Z1598 91),(R Z3209 u122 122),(R Z4089 u115 115),(R u91 Z1598 91)⟩⟩,⟨⟨Z478,Z2139,Z3722,Z478⟩,⟨Z810,Z2389,(R Z3933 u115 115),Z810⟩,⟨Z1288,(R Z2882 u52 52),Z4016,Z1288⟩,⟨Z1723,(R u124 Z3302 124),(R Z4112 u100 100),Z1723⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1843 u52 52),Z3458,Z4140⟩,⟨Z517,Z2223,Z3829,Z517⟩,⟨(R Z957 u27 27),(R Z2459 u64 64),(R Z3957 u120 120),(R Z957 u27 27)⟩,⟨(R u85 Z1488 85),(R u57 Z3010 57),Z4040,(R u85 Z1488 85)⟩⟩,⟨⟨Z150,(R u101 Z1985 101),Z3613,Z150⟩,⟨Z694,(R u124 Z2265 124),Z3885,Z694⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u114 Z2592 114) u122 122),(R Z3977 u120 120),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1550 u96 96),Z3158,(R Z4074 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨Z359,Z2064,Z3668,Z359⟩,⟨Z784,Z2361,Z3919,Z784⟩,⟨Z1182,(R u114 Z2797 114),Z3998,Z1182⟩,⟨(R u28 Z1612 28),(R Z3233 u64 64),(R Z4095 u120 120),(R u28 Z1612 28)⟩⟩,⟨⟨Z488,Z2150,Z3759,Z488⟩,⟨Z821,Z2401,Z3939,Z821⟩,⟨(R (R Z1336 u92 92) u122 122),(R u57 Z2915 57),(R Z4021 u84 84),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u114 Z1755 114),Z3321,(R Z4117 u115 115),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1890 101),Z3505,(R Z4153 u115 115)⟩,⟨Z587,Z2228,Z3861,Z587⟩,⟨(R u28 Z994 28),Z2464,Z3962,(R u28 Z994 28)⟩,⟨Z1513,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4045,Z1513⟩⟩,⟨⟨Z158,(R u101 Z1998 101),Z3618,Z158⟩,⟨Z724,(R u101 Z2311 101),Z3897,Z724⟩,⟨(R u85 Z1107 85),(R Z2619 u52 52),(R Z3982 u84 84),(R u85 Z1107 85)⟩,⟨Z1562,(R Z3181 u64 64),(R Z4079 u100 100),Z1562⟩⟩,⟨⟨(R u1 Z408 1),(R u57 Z2076 57),Z3708,(R u1 Z408 1)⟩,⟨Z790,Z2375,Z3923,Z790⟩,⟨Z1200,Z2812,(R Z4004 u115 115),Z1200⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3247,Z4101,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z496,(R Z2166 u122 122),Z3763,Z496⟩,⟨(R u21 (R u1 Z842 1) 21),Z2415,(R Z3943 u84 84),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R u57 Z2921 57),(R Z4025 u84 84),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z1770,Z3328,Z4123,Z1770⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1809,Z3351,(R Z4129 u120 120)⟩,⟨Z501,Z2192,Z3789,Z501⟩,⟨(R u85 (R u65 Z875 65) 85),Z2426,(R Z3949 u100 100),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u28 Z1405 28),(R u121 Z2940 121),(R Z4032 u84 84),(R u28 Z1405 28)⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1898 101),Z3519,(R Z4164 u120 120)⟩,⟨(R (R Z616 u75 75) u92 92),Z2238,Z3876,(R (R Z616 u75 75) u92 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2485,Z3968,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1533,(R u57 Z3117 57),(R Z4066 u96 96),Z1533⟩⟩,⟨⟨Z178,Z2025,Z3652,Z178⟩,⟨(R Z775 u75 75),Z2333,Z3908,(R Z775 u75 75)⟩,⟨(R u21 Z1144 21),(R u101 (R u85 Z2745 85) 101),Z3991,(R u21 Z1144 21)⟩,⟨Z1595,(R Z3205 u122 122),Z4084,Z1595⟩⟩,⟨⟨Z459,(R u121 Z2106 121),Z3718,Z459⟩,⟨Z797,Z2385,Z3929,Z797⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2869,Z4013,(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z3263 u123 123),(R (R Z4107 u100 100) u115 115),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1839 u52 52),Z3436,Z4136⟩,⟨Z507,(R (R Z2219 u75 75) u123 123),Z3826,Z507⟩,⟨(R Z930 u84 84),Z2435,(R Z3954 u115 115),(R Z930 u84 84)⟩,⟨(R u21 Z1461 21),(R u57 Z2952 57),Z4037,(R u21 Z1461 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1915 37),Z3566,(R u65 Z127 65)⟩,⟨Z622,(R u124 Z2255 124),Z3882,Z622⟩,⟨(R u85 Z1066 85),(R u116 (R u114 Z2580 114) 116),Z3972,(R u85 Z1066 85)⟩,⟨Z1545,(R u121 Z3138 121),(R Z4070 u96 96),Z1545⟩⟩,⟨⟨(R Z298 u69 69),Z2031,Z3658,(R Z298 u69 69)⟩,⟨Z780,Z2344,Z3916,Z780⟩,⟨(R u85 Z1168 85),Z2768,Z3995,(R u85 Z1168 85)⟩,⟨Z1599,(R Z3210 u122 122),(R Z4090 u115 115),Z1599⟩⟩,⟨⟨Z479,Z2140,Z3724,Z479⟩,⟨Z812,Z2390,Z3935,Z812⟩,⟨(R u28 Z1300 28),(R (R Z2884 u52 52) u64 64),(R Z4017 u84 84),(R u28 Z1300 28)⟩,⟨Z1727,(R (R Z3314 u96 96) u120 120),(R Z4113 u100 100),Z1727⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1844 u52 52),Z3467,(R Z4149 u115 115)⟩,⟨Z519,Z2224,Z3830,Z519⟩,⟨(R u91 Z979 91),(R Z2460 u64 64),Z3959,(R u91 Z979 91)⟩,⟨Z1500,(R u57 Z3011 57),Z4041,Z1500⟩⟩,⟨⟨Z151,(R u101 Z1986 101),Z3614,Z151⟩,⟨Z697,(R u124 Z2268 124),Z3886,Z697⟩,⟨Z1076,(R Z2615 u52 52),Z3979,Z1076⟩,⟨Z1553,Z3176,(R (R Z4075 u96 96) u120 120),Z1553⟩⟩,⟨⟨Z400,(R u57 Z2067 57),Z3670,Z400⟩,⟨Z786,Z2365,Z3920,Z786⟩,⟨Z1191,Z2799,Z3999,Z1191⟩,⟨(R Z1630 u64 64),(R Z3234 u64 64),(R Z4096 u120 120),(R Z1630 u64 64)⟩⟩,⟨⟨Z489,Z2152,Z3760,Z489⟩,⟨(R Z826 u96 96),Z2409,Z3940,(R Z826 u96 96)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u57 Z2916 57),(R (R Z4022 u84 84) u100 100),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u114 Z1758 114),Z3322,Z4119,(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1891 101),Z3508,(R Z4155 u120 120)⟩,⟨Z602,Z2230,Z3868,Z602⟩,⟨Z995,Z2469,(R Z3963 u84 84),Z995⟩,⟨Z1516,Z3105,(R Z4046 u120 120),Z1516⟩⟩,⟨⟨Z160,(R u101 Z2000 101),Z3619,Z160⟩,⟨Z736,(R u101 Z2313 101),(R Z3900 u84 84),Z736⟩,⟨(R u85 Z1110 85),(R u37 (R u21 Z2710 21) 37),Z3983,(R u85 Z1110 85)⟩,⟨Z1563,(R Z3182 u64 64),(R Z4080 u100 100),Z1563⟩⟩,⟨⟨(R u65 Z437 65),(R u57 Z2080 57),Z3710,(R u65 Z437 65)⟩,⟨Z791,Z2377,(R Z3925 u96 96),Z791⟩,⟨Z1201,Z2813,Z4006,Z1201⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z3258 u123 123),Z4102,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z497,(R Z2167 u122 122),Z3764,Z497⟩,⟨(R u21 (R u1 Z849 1) 21),Z2416,Z3944,(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u57 Z2923 57),(R (R Z4027 u84 84) u115 115),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩,⟨Z1771,Z3331,Z4124,Z1771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1814 u100 100) u115 115),Z3420,Z4131⟩,⟨Z502,Z2193,Z3791,Z502⟩,⟨Z883,Z2427,Z3950,Z883⟩,⟨(R u28 Z1406 28),(R u121 Z2941 121),(R Z4033 u84 84),(R u28 Z1406 28)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R Z1904 u69 69) 101),Z3521,Z4167⟩,⟨(R Z617 u92 92),Z2241,Z3879,(R Z617 u92 92)⟩,⟨(R u85 Z1060 85),Z2488,(R Z3969 u100 100),(R u85 Z1060 85)⟩,⟨Z1536,(R u57 Z3118 57),(R (R Z4067 u96 96) u100 100),Z1536⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z2028,Z3653,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z776 u75 75),Z2341,Z3909,(R Z776 u75 75)⟩,⟨(R u85 Z1157 85),(R u101 (R u85 Z2746 85) 101),Z3992,(R u85 Z1157 85)⟩,⟨(R u91 Z1596 91),(R Z3206 u122 122),Z4085,(R u91 Z1596 91)⟩⟩,⟨⟨Z469,Z2117,Z3719,Z469⟩,⟨Z804,Z2387,Z3930,Z804⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2880 u52 52) u64 64),Z4014,(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u124 Z3291 124),(R Z4109 u100 100),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1841 u52 52),Z3439,(R Z4137 u120 120)⟩,⟨Z510,(R (R Z2220 u75 75) u123 123),Z3827,Z510⟩,⟨Z936,(R Z2456 u64 64),Z3955,Z936⟩,⟨Z1470,(R u57 Z2953 57),(R Z4038 u100 100),Z1470⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1936 101),Z3570,(R u65 Z130 65)⟩,⟨(R Z669 u69 69),(R u124 Z2259 124),Z3883,(R Z669 u69 69)⟩,⟨(R u85 Z1068 85),(R u116 (R u114 Z2583 114) 116),(R Z3974 u115 115),(R u85 Z1068 85)⟩,⟨Z1546,(R u121 Z3144 121),(R (R Z4072 u96 96) u115 115),Z1546⟩⟩,⟨⟨Z333,Z2033,Z3660,Z333⟩,⟨Z781,Z2345,Z3917,Z781⟩,⟨(R u85 Z1170 85),(R Z2778 u50 50),Z3996,(R u85 Z1170 85)⟩,⟨(R Z1603 u96 96),Z3211,Z4092,(R Z1603 u96 96)⟩⟩,⟨⟨Z480,Z2141,Z3756,Z480⟩,⟨Z814,Z2391,(R Z3936 u120 120),Z814⟩,⟨Z1313,(R (R Z2885 u52 52) u64 64),(R (R Z4019 u84 84) u96 96),Z1313⟩,⟨(R Z1735 u50 50),Z3317,Z4114,(R Z1735 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 (R Z1888 u5 5) 37),Z3500,(R (R Z4150 u115 115) u120 120)⟩,⟨Z565,Z2225,Z3831,Z565⟩,⟨(R (R Z985 u84 84) u115 115),(R Z2461 u64 64),Z3960,(R (R Z985 u84 84) u115 115)⟩,⟨Z1504,(R u57 Z3013 57),(R Z4043 u115 115),Z1504⟩⟩,⟨⟨Z155,(R u101 Z1987 101),Z3615,Z155⟩,⟨Z701,(R Z2271 u100 100),Z3895,Z701⟩,⟨(R u21 Z1080 21),(R Z2616 u52 52),Z3980,(R u21 Z1080 21)⟩,⟨Z1557,Z3178,(R Z4077 u96 96),Z1557⟩⟩,⟨⟨Z402,(R u57 Z2070 57),Z3690,Z402⟩,⟨Z787,Z2372,Z3921,Z787⟩,⟨Z1197,Z2806,Z4000,Z1197⟩,⟨Z1659,(R Z3235 u64 64),Z4099,Z1659⟩⟩,⟨⟨Z491,Z2156,Z3761,Z491⟩,⟨(R Z827 u96 96),Z2411,Z3941,(R Z827 u96 96)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u57 Z2917 57),(R Z4023 u84 84),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z1760 u100 100),Z3325,(R Z4120 u120 120),(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1894 101),Z3509,Z4159⟩,⟨(R (R Z612 u75 75) u92 92),Z2232,Z3873,(R (R Z612 u75 75) u92 92)⟩,⟨(R u28 Z997 28),Z2471,Z3964,(R u28 Z997 28)⟩,⟨Z1519,(R u57 Z3106 57),Z4048,Z1519⟩⟩,⟨⟨Z161,Z2011,Z3620,Z161⟩,⟨Z749,Z2329,Z3901,Z749⟩,⟨(R u85 Z1111 85),(R u37 (R u21 Z2716 21) 37),Z3984,(R u85 Z1111 85)⟩,⟨Z1573,(R Z3184 u64 64),Z4081,Z1573⟩⟩,⟨⟨(R u65 Z440 65),(R u121 Z2093 121),Z3712,(R u65 Z440 65)⟩,⟨Z792,Z2379,Z3926,Z792⟩,⟨Z1202,Z2852,Z4008,Z1202⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z3259 u123 123),(R Z4103 u100 100),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z498,(R Z2169 u122 122),Z3784,Z498⟩,⟨(R u85 (R u65 Z862 65) 85),Z2420,(R Z3946 u96 96),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u57 Z2924 57),(R Z4028 u84 84),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩,⟨Z1773,Z3333,(R Z4126 u115 115),Z1773⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
