import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2506725 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 14027432133) (lf 3416479) (lf 9518817198302440767492)) (node (lf 118208171532435) (lf 140202833862871) (lf 15033401440) (lf 118208171532435)) (node (lf 1384489) (lf 8255135803) (lf 1384489) (lf 1384489)) (node (lf 12685107357) (lf 3473719) (lf 12685107357) (lf 12685107357))) (node (node (lf 4765048839) (lf 123709085573265) (lf 10604118046) (lf 4765048839)) (node (lf 120407194837147) (lf 57731273252903) (lf 120407194837147) (lf 120407194837147)) (node (lf 15906218125) (lf 8523817057) (lf 15906218125) (lf 15906218125)) (node (lf 140200551768223) (lf 3490121) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 110510650499205) (lf 122060287959238) (lf 11275272232) (lf 110510650499205)) (node (lf 18144022437905) (lf 66528037642313) (lf 18144022437905) (lf 18144022437905)) (node (lf 797232803100295312) (lf 3178761) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 56630687899719) (lf 3178845) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 7674638256168252833928) (lf 68725987057749) (lf 983107) (lf 7674638256168252833928)) (node (lf 29139809902597) (lf 110621361578709332567638062) (lf 29139809902597) (lf 29139809902597)) (node (lf 1499289) (lf 3227941) (lf 1499289) (lf 1499289)) (node (lf 12101532530700077023300) (lf 3285391) (lf 12101532530700077023300) (lf 12101532530700077023300)))) (node (node (node (lf 1597573) (lf 1062963875027648652) (lf 9664692240) (lf 1597573)) (node (lf 153933775577108) (lf 140202699612375) (lf 1925232) (lf 153933775577108)) (node (lf 10920940892388331929636) (lf 8389369917) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 69823216705591) (lf 3178813) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 7305658333200028598407) (lf 941365585509941392) (lf 983075) (lf 7305658333200028598407)) (node (lf 51131384569883) (lf 13208364209916567142438) (lf 51131384569883) (lf 51131384569883)) (node (lf 91277957943850287122137102) (lf 8121098337) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 565315) (lf 3260747) (lf 565315) (lf 565315))) (node (node (lf 9887797121271134789636) (lf 123709622509721) (lf 876596) (lf 9887797121271134789636)) (node (lf 123705863938201) (lf 15638257865) (lf 123705863938201) (lf 123705863938201)) (node (lf 3691405331) (lf 3522833) (lf 3691405331) (lf 3691405331)) (node (lf 98531217785703672605851654) (lf 3211615) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 29138736029715) (lf 1826911) (lf 126457259802696) (lf 29138736029715)) (node (lf 1368103) (lf 7584194665) (lf 1368103) (lf 1368103)) (node (lf 8254890043) (lf 3457321) (lf 8254890043) (lf 8254890043)) (node (lf 114912455614601) (lf 3359091) (lf 114912455614601) (lf 114912455614601)))) (node (node (node (lf 1335443) (lf 6375989263) (lf 10201464856) (lf 1335443)) (node (lf 10268893333) (lf 123709958062288) (lf 983152) (lf 10268893333)) (node (lf 10994736881380318609442) (lf 69827243532351) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 11732696719070832476190) (lf 3547567) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 22541666164741) (lf 51132995510293) (lf 11274715176) (lf 22541666164741)) (node (lf 846764701413179532) (lf 130857387475110) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819226767) (lf 3227907) (lf 12819226767) (lf 12819226767)) (node (lf 1630403) (lf 3391829) (lf 1630403) (lf 1630403))) (node (node (lf 112711552966797) (lf 6376104027) (lf 109963377180726) (lf 112711552966797)) (node (lf 15100813465) (lf 1007723) (lf 15100813465) (lf 15100813465)) (node (lf 1387137825643986964) (lf 3408153) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 127008023109831) (lf 3162467) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 29138736029701) (lf 69825364451415) (lf 917588) (lf 29138736029701)) (node (lf 56628540153895) (lf 811091) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685107355) (lf 3309867) (lf 12685107355) (lf 12685107355)) (node (lf 745551) (lf 3408249) (lf 745551) (lf 745551)))) (node (node (node (lf 4630585349) (lf 16040714383) (lf 10469670940) (lf 4630585349)) (node (lf 14563877001) (lf 123709555343520) (lf 17046683768) (lf 14563877001)) (node (lf 4094009381) (lf 140203706269886) (lf 4094009381) (lf 4094009381)) (node (lf 17114325167) (lf 3293511) (lf 17114325167) (lf 17114325167))) (node (node (lf 40134926016521) (lf 1531274456545656852) (lf 123156577386536) (lf 40134926016521)) (node (lf 8191210140627843104910) (lf 62129454243881) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11879702673) (lf 3326211) (lf 11879702673) (lf 11879702673)) (node (lf 13758963909) (lf 3408215) (lf 13758963909) (lf 13758963909))) (node (node (lf 1187857) (lf 14899962010) (lf 12214829110) (lf 1187857)) (node (lf 811043) (lf 130307833036972) (lf 811043) (lf 811043)) (node (lf 170427993702438) (lf 3277083) (lf 170427993702438) (lf 170427993702438)) (node (lf 1646665) (lf 3359079) (lf 1646665) (lf 1646665))) (node (node (lf 46732801122309) (lf 105785658228184424664121374) (lf 14362280022) (lf 46732801122309)) (node (lf 127005875314855) (lf 8389615707) (lf 127005875314855) (lf 127005875314855)) (node (lf 33538661785629) (lf 3506485) (lf 33538661785629) (lf 33538661785629)) (node (lf 1053962173398220994) (lf 3219847) (lf 1053962173398220994) (lf 1053962173398220994))))) (node (node (node (node (lf 1106053) (lf 15906513101) (lf 3539325) (lf 1106053)) (node (lf 118208171532423) (lf 123710025162911) (lf 15435956326) (lf 118208171532423)) (node (lf 22542605918217) (lf 114248139091603012690067514) (lf 22542605918217) (lf 22542605918217)) (node (lf 12684992669) (lf 3506487) (lf 12684992669) (lf 12684992669))) (node (node (lf 10134610055) (lf 123709085556937) (lf 10604183582) (lf 10134610055)) (node (lf 102814874558611) (lf 56631493189671) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228259887) (lf 8389599345) (lf 4228259887) (lf 4228259887)) (node (lf 1564861) (lf 3162443) (lf 1564861) (lf 1564861))) (node (node (lf 110511187370117) (lf 122060287959190) (lf 11275305000) (lf 110511187370117)) (node (lf 10625756950164884652056) (lf 66528037642281) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 3691421747) (lf 3178765) (lf 3691421747) (lf 3691421747)) (node (lf 47833655336967) (lf 3244381) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 1204243) (lf 68725718556749) (lf 1597560) (lf 1204243)) (node (lf 10773096719422698307588) (lf 140203773452495) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1384601) (lf 3309861) (lf 1384601) (lf 1384601)) (node (lf 12101532530700077023240) (lf 3342703) (lf 12101532530700077023240) (lf 12101532530700077023240)))) (node (node (node (lf 1204359) (lf 6376005711) (lf 92369177608216) (lf 1204359)) (node (lf 153933305774088) (lf 140202699579551) (lf 983147) (lf 153933305774088)) (node (lf 10920940892388331929608) (lf 14020088513050138345532) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 34638307647519) (lf 3244349) (lf 34638307647519) (lf 34638307647519))) (node (node (lf 1122313) (lf 5839167571) (lf 1335416) (lf 1122313)) (node (lf 6936696433977169445004) (lf 130857454854342) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11879702671) (lf 3162371) (lf 11879702671) (lf 11879702671)) (node (lf 581699) (lf 3293515) (lf 581699) (lf 581699))) (node (node (lf 95118293082253) (lf 123709622395033) (lf 917556) (lf 95118293082253)) (node (lf 10805813393) (lf 15638257833) (lf 10805813393) (lf 10805813393)) (node (lf 33538661720085) (lf 3490067) (lf 33538661720085) (lf 33538661720085)) (node (lf 127007486189767) (lf 3318163) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 46730922074131) (lf 53332690034775) (lf 13422690376) (lf 46730922074131)) (node (lf 30239724216359) (lf 7584194641) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228341787) (lf 3522857) (lf 4228341787) (lf 4228341787)) (node (lf 8560226109437932765320) (lf 3391859) (lf 8560226109437932765320) (lf 8560226109437932765320)))) (node (node (node (lf 1597587) (lf 14966989007) (lf 10201530392) (lf 1597587)) (node (lf 14563877015) (lf 123709958062240) (lf 1015920) (lf 14563877015)) (node (lf 1532077) (lf 69826438225983) (lf 1532077) (lf 1532077)) (node (lf 12819325111) (lf 3178821) (lf 12819325111) (lf 12819325111))) (node (node (lf 40133852209157) (lf 1531274456545771588) (lf 100066832859176) (lf 40133852209157)) (node (lf 34636831121435) (lf 1908841) (lf 34636831121435) (lf 34636831121435)) (node (lf 16040583343) (lf 3252619) (lf 16040583343) (lf 16040583343)) (node (lf 46734412161093) (lf 3490133) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 9961593105864873598982) (lf 8255152219) (lf 12214689846) (lf 9961593105864873598982)) (node (lf 15100813457) (lf 1941739) (lf 15100813457) (lf 15100813457)) (node (lf 1387141674136010772) (lf 3473689) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 127007486173319) (lf 3228003) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 46730922074117) (lf 52232909938719) (lf 983124) (lf 46730922074117)) (node (lf 56627600613383) (lf 679987) (lf 56627600613383) (lf 56627600613383)) (node (lf 104466222637210) (lf 3522863) (lf 104466222637210) (lf 104466222637210)) (node (lf 12175328519692063703106) (lf 3506553) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 4630814725) (lf 1712209) (lf 10469900316) (lf 4630814725)) (node (lf 7969714099905612644488) (lf 13060772241828601151522) (lf 17046683772) (lf 7969714099905612644488)) (node (lf 4094009357) (lf 8523849849) (lf 4094009357) (lf 4094009357)) (node (lf 17114325151) (lf 3342663) (lf 17114325151) (lf 17114325151))) (node (node (lf 40134926082057) (lf 1761367) (lf 126455112319016) (lf 40134926082057)) (node (lf 8191210140627843072142) (lf 66527500755017) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11879686313) (lf 3350935) (lf 11879686313) (lf 11879686313)) (node (lf 1630279) (lf 3473751) (lf 1630279) (lf 1630279))) (node (node (lf 82209907429036952849072140) (lf 53332555817045) (lf 15033172035) (lf 82209907429036952849072140)) (node (lf 1351843) (lf 1957999) (lf 1351843) (lf 1351843)) (node (lf 170428463505446) (lf 3326235) (lf 170428463505446) (lf 170428463505446)) (node (lf 57729259987013) (lf 3408231) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 86321931657363) (lf 123710025195735) (lf 14362312790) (lf 86321931657363)) (node (lf 127005875364007) (lf 8389615675) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723570810925) (lf 3522869) (lf 68723570810925) (lf 68723570810925)) (node (lf 5436448837) (lf 3277179) (lf 5436448837) (lf 5436448837))))) (node (node (node (node (lf 1204357) (lf 14027432077) (lf 3383707) (lf 1204357)) (node (lf 7896026205551422750854) (lf 140202833862863) (lf 15436021862) (lf 7896026205551422750854)) (node (lf 57727112241161) (lf 68727731888189) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564735) (lf 3522871) (lf 1564735) (lf 1564735))) (node (node (lf 11208351879) (lf 123709085556881) (lf 917539) (lf 11208351879)) (node (lf 120407060603027) (lf 13208364209916567371846) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243495) (lf 8389599329) (lf 4228243495) (lf 4228243495)) (node (lf 1548465) (lf 3195211) (lf 1548465) (lf 1548465))) (node (node (lf 110512261177481) (lf 122060220711062) (lf 13422362676) (lf 110512261177481)) (node (lf 15100813471) (lf 62129453998121) (lf 15100813471) (lf 15100813471)) (node (lf 3959857203) (lf 3211535) (lf 3959857203) (lf 3959857203)) (node (lf 56630687948871) (lf 3277149) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 10109185075051814354963) (lf 68725718556701) (lf 1015875) (lf 10109185075051814354963)) (node (lf 11611218085) (lf 140203773452463) (lf 11611218085) (lf 11611218085)) (node (lf 12215189656) (lf 3211559) (lf 12215189656) (lf 12215189656)) (node (lf 12101532530700077006856) (lf 3457393) (lf 12101532530700077006856) (lf 12101532530700077006856)))) (node (node (node (lf 1335431) (lf 6375989319) (lf 100065759117336) (lf 1335431)) (node (lf 153933775577096) (lf 1843297) (lf 1925240) (lf 153933775577096)) (node (lf 10920940892388331913224) (lf 2089087) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 69823216672815) (lf 3277119) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 22541666164743) (lf 6107603027) (lf 1015843) (lf 22541666164743)) (node (lf 720662262378037388) (lf 130857454854310) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11745419407) (lf 3187075) (lf 11745419407) (lf 11745419407)) (node (lf 680003) (lf 3342667) (lf 680003) (lf 680003))) (node (node (lf 112710479126669) (lf 119311374549144) (lf 983092) (lf 112710479126669)) (node (lf 123705863938193) (lf 909419) (lf 123705863938193) (lf 123705863938193)) (node (lf 1387141674136125476) (lf 3522835) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 127008023060679) (lf 3342687) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 46732801122323) (lf 53332690001999) (lf 13422755912) (lf 46732801122323)) (node (lf 56628003282983) (lf 111225344864161882050265136) (lf 56628003282983) (lf 56628003282983)) (node (lf 8254906427) (lf 3244331) (lf 8254906427) (lf 8254906427)) (node (lf 647245) (lf 3252619) (lf 647245) (lf 647245)))) (node (node (node (lf 873787397950718084) (lf 14027448463) (lf 10201563160) (lf 873787397950718084)) (node (lf 10268876937) (lf 123709957996704) (lf 17046683760) (lf 10268876937)) (node (lf 1053944579064430754) (lf 17114710238) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 17114325179) (lf 3260741) (lf 17114325179) (lf 17114325179))) (node (node (lf 22541666230281) (lf 1531274456545771540) (lf 11274838056) (lf 22541666230281)) (node (lf 52231030448159) (lf 66528037642343) (lf 52231030448159) (lf 52231030448159)) (node (lf 16040452239) (lf 3260675) (lf 16040452239) (lf 16040452239)) (node (lf 46734143692805) (lf 3539285) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 927837191354318991) (lf 6376087635) (lf 12214730806) (lf 927837191354318991)) (node (lf 303139) (lf 1958123) (lf 303139) (lf 303139)) (node (lf 1396149973036711974) (lf 3490073) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 127008023044231) (lf 3309923) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 46732801155093) (lf 69825364418639) (lf 1015892) (lf 46732801155093)) (node (lf 56628540137479) (lf 1666398938913718322) (lf 56628540137479) (lf 56628540137479)) (node (lf 33539064504349) (lf 3375413) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794253) (lf 3539321) (lf 1794253) (lf 1794253)))) (node (node (node (lf 2617319431) (lf 62127843385361) (lf 10469965852) (lf 2617319431)) (node (lf 10404368998033204142098) (lf 129757942939812) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12684992677) (lf 8523849841) (lf 12684992677) (lf 12684992677)) (node (lf 140200551866527) (lf 3408201) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 79791760533807327459983364) (lf 188022797295698) (lf 11275165736) (lf 79791760533807327459983364)) (node (lf 1318945) (lf 66527500754985) (lf 1318945) (lf 1318945)) (node (lf 11879686289) (lf 3547567) (lf 11879686289) (lf 11879686289)) (node (lf 47834058006599) (lf 3490135) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 6493974569610265067656) (lf 68725718605909) (lf 917571) (lf 6493974569610265067656)) (node (lf 1368227) (lf 62129856897103) (lf 1368227) (lf 1368227)) (node (lf 104465886920854) (lf 3178785) (lf 104465886920854) (lf 104465886920854)) (node (lf 40136939708425) (lf 3457383) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 86321931657349) (lf 140202833862875) (lf 15033303136) (lf 86321931657349)) (node (lf 127005875298439) (lf 8523833435) (lf 127005875298439) (lf 127005875298439)) (node (lf 68723570810909) (lf 3359031) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241787981) (lf 3309947) (lf 6241787981) (lf 6241787981))))) (node (node (node (node (lf 1335429) (lf 15906480269) (lf 9664659472) (lf 1335429)) (node (lf 1261025489527668744) (lf 140202833862815) (lf 917611) (lf 1261025489527668744)) (node (lf 26940786647049) (lf 8389501021) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638576148511) (lf 3359035) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 13355901063) (lf 123709085524113) (lf 1335408) (lf 13355901063)) (node (lf 981886983952621714) (lf 13208337187768711561254) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7449600047) (lf 8389533793) (lf 7449600047) (lf 7449600047)) (node (lf 104466222547104) (lf 3244363) (lf 104466222547104) (lf 104466222547104))) (node (node (lf 7379454313395251101828) (lf 123709622509769) (lf 15033172020) (lf 7379454313395251101828)) (node (lf 88521223381137) (lf 66527500509225) (lf 88521223381137) (lf 88521223381137)) (node (lf 3557187603) (lf 3244303) (lf 3557187603) (lf 3557187603)) (node (lf 56630687883271) (lf 3342685) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 10403111059) (lf 105181121531399715726917660) (lf 1597564) (lf 10403111059)) (node (lf 774711505958748292) (lf 1076488969238724782) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4228358203) (lf 3309863) (lf 4228358203) (lf 4228358203)) (node (lf 114912455614661) (lf 3482023) (lf 114912455614661) (lf 114912455614661)))) (node (node (node (lf 1597575) (lf 7449862223) (lf 123155503644696) (lf 1597575)) (node (lf 1261025489527668744) (lf 6510338141) (lf 1925244) (lf 1261025489527668744)) (node (lf 385069) (lf 8523604031) (lf 385069) (lf 385069)) (node (lf 69823216672799) (lf 3350935) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 40133852209159) (lf 5704933395) (lf 1335420) (lf 40133852209159)) (node (lf 846764701413228692) (lf 127558852591782) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16040452263) (lf 3195139) (lf 16040452263) (lf 16040452263)) (node (lf 811075) (lf 3375445) (lf 811075) (lf 811075))) (node (node (lf 112710479093893) (lf 1794139) (lf 1015860) (lf 112710479093893)) (node (lf 15100813469) (lf 876643) (lf 15100813469) (lf 15100813469)) (node (lf 1387141674136125460) (lf 3375385) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 127007083520135) (lf 3514795) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 29139004497941) (lf 69825498701911) (lf 13422788680) (lf 29139004497941)) (node (lf 30239321546759) (lf 1007699) (lf 30239321546759) (lf 30239321546759)) (node (lf 94905178124558541550665754) (lf 3260715) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 745549) (lf 3375481) (lf 745549) (lf 745549)))) (node (node (node (lf 2483101701) (lf 16040714439) (lf 92369446043676) (lf 2483101701)) (node (lf 14563877013) (lf 1013431976446263456) (lf 1015928) (lf 14563877013)) (node (lf 4094042157) (lf 17114579134) (lf 4094042157) (lf 4094042157)) (node (lf 17114325175) (lf 3342661) (lf 17114325175) (lf 17114325175))) (node (node (lf 40133852274697) (lf 1531270608053633044) (lf 109962437656616) (lf 40133852274697)) (node (lf 105014031999119) (lf 62129454243913) (lf 105014031999119) (lf 105014031999119)) (node (lf 62125695639569) (lf 3293443) (lf 62125695639569) (lf 62125695639569)) (node (lf 11953832472922519257092) (lf 3359063) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 927837191354310790) (lf 8255168603) (lf 12214796342) (lf 927837191354310790)) (node (lf 319523) (lf 15906480301) (lf 319523) (lf 319523)) (node (lf 170428463505458) (lf 3522841) (lf 170428463505458) (lf 170428463505458)) (node (lf 7896134315035445444742) (lf 3342691) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 46732801187861) (lf 52232641437727) (lf 14362214486) (lf 46732801187861)) (node (lf 88859811084653856798556166) (lf 25233924200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570860085) (lf 3391797) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794255) (lf 3187075) (lf 1794255) (lf 1794255)))) (node (node (node (lf 4764803079) (lf 123709085573321) (lf 109961766567966) (lf 4764803079)) (node (lf 10404369013426501156891) (lf 1892455) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11611185293) (lf 8523817073) (lf 11611185293) (lf 11611185293)) (node (lf 140200551833759) (lf 3457353) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 92918464454789) (lf 188022327492678) (lf 11275206696) (lf 92918464454789)) (node (lf 18144022470681) (lf 57731273269289) (lf 18144022470681) (lf 18144022470681)) (node (lf 11879653521) (lf 3383707) (lf 11879653521) (lf 11879653521)) (node (lf 56630151028807) (lf 3539287) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 7674566190327676371080) (lf 53332555767885) (lf 1597552) (lf 7674566190327676371080)) (node (lf 29140078370853) (lf 62129856897071) (lf 29140078370853) (lf 29140078370853)) (node (lf 1499305) (lf 3178789) (lf 1499305) (lf 1499305)) (node (lf 57729259970569) (lf 3539303) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 83572884127876) (lf 123710025162959) (lf 15033368672) (lf 83572884127876)) (node (lf 6715398561535624495238) (lf 8523833403) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11658900734477227884572) (lf 3408183) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 6241755205) (lf 3342715) (lf 6241755205) (lf 6241755205))))))
set_option maxRecDepth 65536 in
private def p2506725 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f2181c2d10605 0x47c055449d8456 0x66408a40ab823a 0x1d40a7411d832a) (w 0x10141db411f8286 0x127e202837c832b 0x224250c157069e 0x129603a84a38286)) (q (w 0x4440c680eb02a9 0xccc1af836d01c6 0x41958331065a 0x2c40b880a686bf) (w 0x6541a740a7815a 0x129e179823c82e3 0x8d2254c14302ad 0x8ac11f44ab8456))) (q (q (w 0xedc20283ae895b 0x12be0b18440876f 0xfa619f83e905e9 0x12c606282870525) (w 0x10ca1d8c4010761 0x542259c16102c6 0xf2c1d544b58286 0x12de08881f306e2)) (q (w 0xdda25cc19b0175 0x118c00a44bb8802 0xf3c1bc44638856 0xf3c1d944bd8766) (w 0xf6620283d88767 0x44225fc2f3046d 0x29412c437186e2 0x31414384b8814b)))) (q (q (q (w 0x12e6179814e84b3 0x41b683ed0661 0x5560a181548983 0xef219cc33b0671) (w 0xef61c1833b879e 0x130e1968393036d 0x562262c1f30746 0xf3c1d044c7877a)) (q (w 0xd5e19e83568743 0xcc619983310001 0xe12199c33d06d5 0x1d425a436b867a) (w 0xcf619e837a870b 0x4421bdc4c10221 0xe9c0f9436d86da 0xf961f383e4874f))) (q (q (w 0xdde1bb840106a1 0xe7a0c7c18f0949 0x13061a9839f87ce 0xd3c19f837d02b1) (w 0xdf61d88350867f 0xcb6196832b0001 0xcaa1b4c3e706d1 0x8fa195c0010986)) (q (w 0xdf404444c3898e 0xbcc11f437d846a 0x4b609680568993 0x132e24b831d0921) (w 0x2c2266c2650469 0x9ec12044cf8096 0x65c140831684f7 0x12741db823489a3))))) (q (q (q (q (w 0x6040c18114876f 0x134e14383168303 0x21e0f184c1010d 0xf72260c2230531) (w 0xa0c14b43dd87ce 0x13560dd82b087cf 0x126226bc19507dd 0xc7424b44d9863a)) (q (w 0xce619c800089b7 0x113c26ec3230895 0x138603b84cc89bf 0x11aa1dbc22b076d) (w 0xc5a163c2c70586 0x126a0cec115033a 0x124a271c323063e 0x4b2266c41b099a))) (q (q (w 0xb541734025804a 0x75e0d881d6825b 0xb6206ec0dd01fd 0x36c07340ff85a6) (w 0x35e06b80f681b7 0x722073c1a9036d 0xb3417040f78356 0x726167829a836f)) (q (w 0xd7a071c0d501c5 0xcdc00040d581aa 0xb4e19780008537 0x192000c3350001) (w 0xd3403242d58696 0x4461b7811080cb 0x5ba094c3730251 0xe8c0f9416f870e)))) (q (q (q (w 0xb861d281f285b3 0x7ca173c3a903e5 0xeb40f9432f8756 0xcd61e981c883e7) (w 0x72219bc3d70391 0xf440e4434b87aa 0xbd61f582f48393 0xc0a1a6c3fb0605)) (q (w 0xff4181435f87fe 0x5be202816e8607 0xd5217ac40105e9 0xf3c16a4355879e) (w 0xd261c8834885ab 0x4a2032c39100c9 0xfdc16c41298722 0x7261fb81c885b3))) (q (q (w 0xb82169c3f905a5 0xfb41b042e187f2 0xcd61f6833486c3 0x21b7c3e10729) (w 0xf84088400187c2 0xb9e1f082e68223 0xa6a1b9c3cb0731 0xf2c197429b8796)) (q (w 0xd6e1c7835a865f 0x520d8c1b10029 0x117c00a438788ce 0x4e00981f8802b) (w 0x7e2004c00903f1 0x36419b400f801e 0xcde06c834a83f3 0xcd20e4c0d90391)))))) (q (q (q (q (q (w 0x10bc1c340d981b2 0x562138014866b 0x24007801308c5 0x3e4157434b891a) (w 0x9dc139832e870f 0xec425f814e871f 0x3cc1bd43918976 0x4e408a40ed81da)) (q (w 0x10ac2468407027a 0x4e60a4815681e7 0x55a09ec06b0111 0xec424f823505e6) (w 0x5260448351069e 0x172077c0ef02b1 0x4441c6437b8096 0x78a088c1670322))) (q (q (w 0xd5c1fa41918376 0xe561168232871b 0x521ccc36b07bd 0xe8e2448013001e) (w 0xabc155812f01b9 0x4be099812c81bb 0x10fa099c04d0161 0xc2a1d2c4430646)) (q (w 0x71415442ef85de 0xb740df82a48617 0xea6160843e854b 0xeae13f821f0521) (w 0x95612882550469 0x2221d6c0d10525 0x12f40a743cb80de 0xc6409a80ba879f)))) (q (q (q (w 0xf460ca823e8177 0xf4e232832308b9 0x72e17181cb0555 0xc62027c04f014d) (w 0x1dc0a743d5850a 0xf461e883ee87af 0xa521efc2870631 0x4bc18b43e1819e)) (q (w 0x50c17a412f862a 0xc560a1814e85eb 0xa521e9c3d308c1 0x48407f43eb850e) (w 0x48606884c081ff 0xbda1f6c0d10531 0x6b40d583d187a2 0x6b615b82a48357))) (q (q (w 0xa9603680790671 0xfde10f8223001d 0xaee15d82c10905 0xe8e24480090745) (w 0xe1a05fc0bf0795 0x3bc07143cb8596 0xdc41b6829b06c2 0x4d410c812c81df)) (q (w 0x564010823e825b 0xfd41f7836b032a 0xe0c19d849c87f3 0xc8c21243fb8952) (w 0xe361c6808e87fb 0x12aa07dc0fb0559 0x85c0eb43ff84c2 0xa620ebc387055a))))) (q (q (q (q (w 0xa041d642138426 0x10a41fe842c842f 0xcde0d78336870f 0x7e206cc1af01b1) (w 0x6bc0e441f9835e 0x3fe10380fe835f 0x101a0e4c2470755 0x7ca022c441008a)) (q (w 0xfa2103c25b04be 0xe1c195425b83f2 0x2240b8849c84bf 0x124c18d849482e3) (w 0xf2413c432b89c6 0x70411f42e185c2 0x127426b82f68757 0xc9419484928793))) (q (q (w 0x84e109829287fb 0x9ea200c19b09a5 0xe6c07b427b839a 0x3b61c380ec8737) (w 0x2196c3870659 0xe1c1694001870e 0xce61c3833885a7 0xa6a198c3870661)) (q (w 0xe1c1b8429b870e 0xdb61c3836c86e3 0x442202c387096d 0xe1c1524111870e) (w 0x3be1c380ee854b 0xe1e03d807d08c5 0xd02212c36701ad 0xa6c1b14341865a)))) (q (q (q (w 0xce40f9442981c6 0x1d403784188857 0x70c15281f88833 0x9ac1d3442d8382) (w 0x6cc215426b84da 0x117e07484d4885f 0x123a06cc0d9074d 0x3c40aa44658646)) (q (w 0x123e060808e88cf 0x22a24fc0750115 0xce41cd44b786ae 0x12f626481588737) (w 0x3b60a2814701d9 0xdb201ec3410079 0xb7c202434186c2 0x1234232848885bf))) (q (q (w 0x7c00e84bc86c3 0xa4c113824c803b 0x5ac04f4227852a 0xb6016808a813f) (w 0xe520b5c25f0465 0xe5c0f980e704a2 0x119612983e8872b 0xb9e17383c504cd)) (q (w 0xfa2244c1f104cd 0x77412f43038606 0x774262448d8032 0x8fc045820d0032) (w 0x7fc24e82550033 0x12f61158235046e 0x6218fc31f0895 0x660d481950892))))))) (q (q (q (q (q (q (w 0xb44167814707d1 0x8fc04584bd091a 0x95401681950032 0x8d411b81ff0352) (w 0xec41fa83570456 0xf2417b83ef07e2 0x123603a84de8033 0xc404540198032)) (q (w 0xd5c25e403180e6 0x10d41f7819507ea 0x642188075087a 0x6617b83f10762) (w 0x10ae0da81bd0855 0xaba21ac16907d1 0xb3c1f444bf81fa 0x6cc0f944c985a2))) (q (q (w 0x10b417e83e889a7 0x1b411581b30856 0x13560b0845485fb 0x43401ec05b0079) (w 0x16e1e981170236 0xdb402980df029a 0xe6c233818d0312 0xbf407381ed03f6)) (q (w 0xcc41a382a5072e 0x13241e9806d00f2 0x35208dc22b0286 0x11620c6c14301be) (w 0x39a17ec41502c2 0xf1416c836f037a 0xb660ff82670782 0x3660de81c101b1)))) (q (q (q (w 0x13141c981c5035d 0xc141f480d901ce 0xc0a0d7c1ff05b2 0x7160de80d9065e) (w 0xc0e131825d074d 0x1222197c4d50821 0xf4085434783da 0xcdc232403d87a6)) (q (w 0x8d411b81ff0856 0x70411581430992 0x55408181e486db 0x8dc0ff825e86df) (w 0xd1c0b5425f846a 0x5a41af416b83da 0x12d21d3c2530727 0xdba1e0c07901c2))) (q (q (w 0x99c1af81fd02da 0x1dc1e3823104a6 0x554091810a83fb 0x7cc18080ef01d6) (w 0x7f411981dd0366 0x6f40a1822b01be 0x45c0ee810c83fb 0x5a41d3817f0466)) (q (w 0x50c11581fd029a 0x134c119411780ee 0xfa408b830305f2 0x8ac0a184c9085a) (w 0x5aa08bc1bd0716 0x53a0b5c339078e 0x10ac0a381c5086a 0x3660e1822b01b2))))) (q (q (q (q (w 0x8fc0d981c30855 0x6f6139806d0456 0x36626280d9047d 0x8fa0e2c01905f9) (w 0xaa419b41dd85b2 0x7cc07583e9041e 0x634077834d06da 0x414d825f0672)) (q (w 0xfcc0ba80a905aa 0x13241e083d906d6 0x53c12a83f907de 0x8d411b81ff0286) (w 0x37c1f883b10456 0xbdc1fa833d096a 0x9b413780d882eb 0x9540ff817503ba))) (q (q (w 0xfc41d88235046e 0xfd419e83c1032a 0xbdc0a183ef0992 0x3c41cd40d98456) (w 0x63611f815902eb 0x50c1158277037a 0x49c0db41bd80da 0xcdc07884670552)) (q (w 0x95c1ca83e9085a 0x13241ec81f103de 0x49e1f1822b0286 0x7e41f4816d06bd) (w 0x50c1ec81550552 0x5341c983e882db 0x5b4078810303f2 0x82c107816b03c6)))) (q (q (q (w 0xf340a18279041a 0xb6c18c849a82d7 0x3c423382a9030a 0xe541f4842d066e) (w 0x5ac0f881ef04ae 0xa9403b83d904d2 0x13240de806d0536 0x5ae0ca822b0286)) (q (w 0x3540c482ff02dd 0x3560a180df0296 0x3c423383130551 0x43c029805a82db) (w 0x7e41f4816902fe 0x7ec06a814d02da 0x9d404e81f30366 0x30c0b5811b04e2))) (q (q (w 0x13241ec8195037a 0xa9403b822b0286 0xd64196838906ba 0x1b416983450002) (w 0x45c0ba400187a6 0x654115823f02b2 0x1b419882a50286 0x3c4188825a80a7)) (q (w 0xd1c029815902ae 0xccc1b580010466 0xe841f883b10692 0xf1c03b83ef07e6) (w 0xf041e480d9054a 0x50c1fc83f5067a 0xf4c0e2822b05ee 0x6cc0c640018032)))))) (q (q (q (q (q (w 0x9b413582070466 0x1b415283310002 0xdac1e483d301b2 0xf040ca83f10762) (w 0xfbc26483f5067a 0x8ac17b814307f2 0x65c18b4001838a 0x4191832e80a7)) (q (w 0x6bc11f405b8032 0x8dc12a814f04c2 0xec42708195046a 0xfd419e83c107e2) (w 0xbdc0a183ef0992 0x3c4154409d8456 0x554091803c81ab 0x37c02480ef01d6))) (q (q (w 0xf4c19683430286 0xf4182814c807b 0x3540fc83e905f6 0x83c13b81e10186) (w 0xc0c106820b0422 0xdac130823104c6 0xe841ec83490666 0xfc41d884e107e6)) (q (w 0xcc415283ef0992 0x274036832d06ba 0xf4c115814307f2 0xbdc1fa833d0782) (w 0xdac1918126807b 0xf04036829b0762 0xa9418d83f5067a 0xfbc0a183f9013a)))) (q (q (q (w 0x12617b83f10456 0x30e1e6832504f1 0x61419183170929 0x41c08180ef0252) (w 0x9a41e9814d01be 0x8440a1833d06d6 0x48c08440d9841e 0x5ec1b880eb02aa)) (q (w 0xfa417d80d90296 0x39c0f180d503f2 0x7b4106820b041e 0x8cc0de80490186) (w 0xa6c1cb831b007a 0xf4c04e806d054a 0xccc1b583c90032 0xfcc1d083d9032a))) (q (q (w 0xf041f883b10002 0xfbc26483f5067a 0x8ac17b814307f2 0x70c11f400180b6) (w 0x1261b0811c807b 0x60202dc3610229 0xd840ce409d86c2 0x261b080088187)) (q (w 0x4a007c361001d 0xd841fb401386c2 0x36611583d081ab 0x113c080800109b9) (w 0x1042000c1010002 0x6420540e78646 0x50c1fc40198002 0x83410581e0820f))))) (q (q (q (q (w 0x43e08382a48213 0x123408ac0e70829 0xec41f882f6822f 0x46e1158117046a) (w 0xc5a08ec0010749 0x58c08e41238092 0xc8c19a411b8236 0x44003800d023b)) (q (w 0x43e115810e824f 0x111a094c2a301ad 0x2ea0a5c40f00ea 0x1d422540bb8342) (w 0x2ec061414d8822 0x556147811a8187 0x4f4039801d0671 0x12f200ec089011a))) (q (q (w 0x56c010833100e6 0x65400e80b50272 0xfbc1b583570762 0x36417b83f507e2) (w 0x98c18181f305c2 0x83408d825104c2 0x27c16a401d81b2 0x8dc00d83310272)) (q (w 0x41c0a1810f02a2 0xcf41b583f30456 0xd6c1f883b107ea 0x3660ca84bc813f) (w 0xd5c1f883b107de 0x52c22d82f707ea 0x8da09cc155081e 0x9e40ff83cd054a)))) (q (q (q (w 0xf0a09ec25105c2 0x4f41a383c7013e 0xec4115810704a2 0x58c21c409f87e2) (w 0x4e6000813902aa 0x3620a5c15f0819 0xfbc0d583570762 0x1d417b83f507e2)) (q (w 0x6600c814b09be 0x6600c80010965 0x7940f0801f0279 0xe841f883b10212) (w 0xc240a7401f87e6 0xfd419e801f0462 0xeac0c58424803f 0x7c254838f02b2))) (q (q (w 0xa54125821b086e 0x41c14680010526 0xfd41b581430456 0x98c17b83ef032a) (w 0xf4c00e80e701a2 0x9a408d84df0032 0x58c073401f8272 0x7c00c83d3003a)) (q (w 0xd9409483e8803b 0x1b408782d306be 0x61c0ff823700f2 0xb9c0ac823f0316) (w 0x7404f82770952 0xa3408d82510002 0x50c11581070272 0xec41fa836b07a6)))))))) (q (q (q (q (q (q (q (w 0xbdc1f7819507e2 0x10a200ec4df0032 0x6c054817905aa 0x1dc25a814f046e) (w 0xfcc19e83b1003a 0x50c1e983f507e2 0x137c00c82f7020e 0xf2408d80010456)) (q (w 0x54c00d825e803b 0x1b609280d6803f 0x10ba03cc31f0039 0x1cc19c409f836a) (w 0x6a4262406b80d6 0x2a6190847c80e7 0x55a06bc11901c5 0xfd41b58143061e))) (q (q (w 0x7400c807905ee 0x7622480198792 0x50c17b84c907dd 0x1e40af845280f3) (w 0x400c843d003a 0x8941a540018456 0xcec25e40198442 0xe0c1d88355003b)) (q (w 0x12dc1df407986fe 0x9f4142834a81b3 0x41e017808a81cf 0x53a084c0790951) (w 0x494088410f894e 0x46e193847e8223 0x4a601581bb03d5 0x130a09cc17b0221)))) (q (q (q (w 0xe4209ec0f5038e 0x7e25d83b1003e 0x4220a5c4c70479 0x36424e410980ea) (w 0x55616d82ec81b3 0x36603a803b01b1 0x56204fc1a9013d 0x12420b4c14300f2)) (q (w 0xb0c208416b858a 0xb1c21b416d8816 0x105c161841a82df 0x10ec161848282eb) (w 0x112c161843082f3 0x6060b1841082ff 0x62621e82c3090d 0x35e1c280d7023d))) (q (q (w 0x12f20c6c2f50891 0x65426483550766 0x50c08f837506f2 0x67603a83d30456) (w 0x2c405080510695 0xb9407d40af815e 0x68616e82de81f7 0x9120d4c24704f5)) (q (w 0xb340d041ab8512 0x88c10f80088343 0x6ce1cc82a6835f 0x10fa0dbc27d01a9) (w 0x5ba0dec2b5057a 0x11520b7c2c70752 0xe8a0e1c4330586 0xad423441c584fa))))) (q (q (q (q (w 0x3e40eb41c788d6 0x5160a2814e81f3 0xf4c0a180df01dd 0x75e052801281df) (w 0x74c15882190051 0x101c01b846c83a7 0x56417881b2806f 0xaec0e341b38986)) (q (w 0x1c40348338838f 0x7761b9836680d3 0x78622a82c108a1 0x5ca0e2c2850389) (w 0x91c12041738326 0xe3417b41938502 0x7b605a808883d7 0x720f7c4b90469))) (q (q (w 0x138200ec3550766 0x7a03bc077079e 0x14a00fc2f3028e 0x5ac236414784fa) (w 0xb8c0e882aa82d7 0x6c60d8824083a3 0x118a0f8c0c507cd 0x44003800d024e)) (q (w 0x3601d849e800f 0x56a008c11d08c5 0x24008411d877a 0x35400980098746) (w 0x5f403b40d58446 0x18410a805c80ef 0x7040d940cb8196 0xcfc046412781e2)))) (q (q (q (w 0x43a017c02f01ea 0xd441a784bb032a 0x2ae05580da811b 0x15a027c1f5009d) (w 0x2040d840db826a 0xeda040c2430106 0x2740d3408384de 0x28605080b881eb)) (q (w 0x112a05cc21901b5 0xeb206dc4450582 0x15a087c299036e 0x19c05641318262) (w 0x6c60e784be834f 0x52003c007084d 0xc8c22140118022 0x124408d8496802b))) (q (q (w 0x5760cb815c8237 0x6ce23b832308f5 0x5720dbc22b00ed 0x1102013c02701fa) (w 0x1b207ec16f02d6 0x12207bc0f703ba 0x1b40ac415d800e 0x6f40bc406d82ae)) (q (w 0x13e002804e82d7 0x30a010c02101ed 0xafc09340c3800e 0x17c095805681ef) (w 0xb0c249405f80c2 0x79c14e41278886 0x2ac05680ff0532 0x73c00882b300ce)))))) (q (q (q (q (q (w 0xa62033c00102d6 0x1ec033809b03d2 0x34412581cf0022 0x50c03b817502d6) (w 0x49c11581610386 0x19e0b1800102fe 0x5ac159800b01b9 0x43c195407b8002)) (q (w 0x92c033807b0022 0x19e0b1816101a2 0x26c04284010655 0x14001804300fa) (w 0x50c03b817500ce 0x5fc09381610386 0x4115823b02c6 0x114a002c0d10496))) (q (q (w 0x10e16882cf031a 0xc2422a83150895 0x59c1a040678646 0x6c0ac80e3024a) (w 0xe1403c811902ae 0x113c22c819d0286 0x10c11b823500ce 0xf4c11584bb0762)) (q (w 0x8610680208037 0x12a40ac823f093a 0x124c22c82b50286 0xdfc1158001089e) (w 0xa8401040438772 0x12a40ac823f093a 0xc8c22a844b0286 0x41bf83b90086)))) (q (q (q (w 0x6c20a40438456 0xec411a84bb00ce 0x404002801b8456 0x19e0af8005022e) (w 0x404033815f0085 0x414010404383b2 0xee4045823f093a 0x86115800106a2)) (q (w 0xec408f83090469 0x5640ab80210976 0x8ac03a814300f2 0x5b41e981c302fe) (w 0x6240de8127000a 0x86000804303b2 0x8ac24f8129047d 0xee41a880010566))) (q (q (w 0x9a4046802c80cf 0xc2414a814f003e 0xec42668235019e 0x6e411180670976) (w 0x51c21f845d0746 0x8ac19583230396 0x1d409381d90566 0x5b40b5802102fe)) (q (w 0x1600280010086 0x3e200fc0d10499 0x124a010c3cb004e 0x48a013c46f0582) (w 0x48a016c29d01ca 0xacc003802d05ae 0xb6000800501fa 0xa42021c32308d5))))) (q (q (q (q (w 0xb41008295003e 0x127200fc23b000a 0x58c0a6801b0772 0xb04210401b8646) (w 0x9a400d402d883e 0xacc11d8021003e 0x9c0e382c701fa 0x36a00dc001000a)) (q (w 0xc5c0c2801f8952 0xefc1b58323038a 0x40028027093a 0x3f40af81e10036) (w 0x602010c001000a 0x8dc13181f300d6 0x56c1bf83b10466 0x6ec0ed82af01d2))) (q (q (w 0xacc11584ad007a 0x117423581c701fa 0x40138323090e 0xefc1b5801e807b) (w 0xb40c28277007a 0x9a41278401062e 0x7e00080050042 0x6ec074811d0959)) (q (w 0xc6415582ad030a 0xacc00f83a305c6 0x84134801b038e 0x1400080270646) (w 0x6c0af81e08037 0xcac002800101fa 0xa0c0d780808003 0x6e0d4824703e2)))) (q (q (q (w 0x125a00fc3fd0901 0x7e24b801f0002 0xe12010c0f102d1 0xd5c19e808b0206) (w 0x1d424e814b077e 0x27a016c1430456 0x8e411a822d045e 0x112c191844c807b)) (q (w 0x1ae101829c80cf 0x4ba019c03303c9 0x19c227407983ee 0x1ee13e83ac80cf) (w 0x1f623d801f08e9 0x442040c28900f1 0x56411e84c903da 0xc54254817b0106))) (q (q (w 0xdac11582610286 0x6541da833d06ae 0x20e03a83ff075e 0x4ba042c32b0921) (w 0xff423e82810392 0x26e0028470811b 0x23423b83fd08fa 0x216248846b010a)) (q (w 0x64a046c3fd0921 0x4238409f839a 0x11f404f84770157 0x2142358491011a) (w 0x63c05e84c0815b 0x6a413f84210746 0x11c400284770036 0x11da00dc495000e))))))) (q (q (q (q (q (q (w 0x90204dc2470136 0x11c40028477039a 0x1254054809b0036 0x12442358085015a) (w 0x13040e283ac800b 0x11f412580d10656 0x1244002808d0822 0x11f2002c06708d6)) (q (w 0x2ac248401b811a 0x1244268832a810b 0x6c22a808508ee 0x9f418b4005800a) (w 0x21611282988037 0x12a40ac8139029d 0x2360a1838306f2 0x2204dc2e307a9))) (q (q (w 0x212004c013001e 0xddc18a400f819a 0x9f400440138112 0x3e00782930426) (w 0x21614d836301ad 0x5621f80150881 0xf5a044c0b70261 0x117c0f140a98286)) (q (w 0x37c0a940ab8216 0x2de10f80d4815b 0xa5c05b81a900f1 0x3cc1bd40798502) (w 0x7ba06ac113080e 0x8d206bc4bb0762 0xcf41d9840305de 0xc9c24b40db86f2)))) (q (q (q (w 0x54206fc49101bb 0xa42071c10301da 0x58c00a40ed816e 0xac409a805481e3) (w 0x11c2014c02903a6 0xb0424240558646 0x3141f540f3856e 0x8e0118088818b)) (q (w 0x1e2044c32901b9 0x92410b4079848e 0x3e066800e81bb 0x52066c0e101dd) (w 0x4fc00a40e18276 0x3e6165801481df 0x5207ec15f0029 0x39400a403f807e))) (q (q (w 0x3960808140802b 0x592023c101008d 0x5c0a840ff8202 0x11ba00bc0710116) (w 0x3bc03040438086 0x4c07e845680e3 0x4060bb814481df 0xff423e83230901)) (q (w 0x1f400080548207 0x12a2000c1030366 0xdac1408317030a 0x9c02ac2f707ea) (w 0x19c081832b0002 0x154000402788b2 0xc8c22a81030656 0x77c11c4055804e))))) (q (q (q (q (w 0xd5408f849f0612 0xdfc1c184bb0762 0x15418b81850952 0x11c4140804300ea) (w 0xcac00080f10822 0x9c19184550206 0x37407f80fd00ce 0x14c081832b0002)) (q (w 0xcac08180010502 0x26c00d8008804f 0x15606780f48087 0x9c08180790001) (w 0x61418b407d8656 0x11d407e8459094a 0x408a83230502 0x2f401381d9000a))) (q (q (w 0x6081807d01a2 0x1064204803503d5 0x1408a83230586 0x33c05e802703b2) (w 0x403e80d301a2 0x6033832b0206 0x16145819f062d 0x2e2013c08101d9)) (q (w 0x9415682af03aa 0xfc052807e804b 0x12c02e80090162 0x31c0994035844a) (w 0x6ac0ea8010807f 0x1c2004c00903ae 0x18c008405d809a 0x18e13284728023)))) (q (q (q (w 0x1012038c17b0159 0x4c25181770316 0x4a03ec1f300d2 0x7cc03e806902f6) (w 0x1a626584988027 0x1072019c1b50065 0x4a031c49700c6 0x3040178087037e)) (q (w 0x108c20380370286 0x20407984010032 0x125c230848b090a 0x1e4236821b0922) (w 0x8a4100806a805f 0x60c00a8025006a 0xc5c024819b01c2 0xa0401780f903a2))) (q (q (w 0x11cc03a80cf00f2 0x1c07e84570826 0xf84239825d04c6 0x125c034828100c6) (w 0xe7c05540158236 0x14c22b402586d2 0x3fa017c281005e 0x51c07f4005800a)) (q (w 0xa041f084070032 0xf940aa8024806b 0x304047830706a6 0x142118035026e) (w 0x1d412e8263005e 0x11b401d82c508e6 0x33c1f080790436 0x54034828100c6)))))) (q (q (q (q (q (w 0x46c24b84130922 0x125c1308472800b 0x37426c401588fe 0x54248802f892e) (w 0x2c0534005800a 0xd9c036400b808e 0xcc01e829b035a 0xecc17482eb020e)) (q (w 0xdfc1a8839d07b6 0xde406d82f1045e 0x50c054807701ae 0x5f403784610916) (w 0x11cc07e84570922 0x125c2098005083a 0xdc247401588da 0xc0044033880e))) (q (q (w 0x89401180570102 0x18406a80cb0032 0x61425040038056 0xa004c143062e) (w 0xcc04580c10096 0x66c07084230292 0xc5c0c280490332 0x115c23980750012)) (q (w 0xc7424c828101fa 0x104c0028015019e 0x1c248811b092e 0x126426880fe8007) (w 0x46c24b8003063a 0x27c01340038922 0x125c18e84990502 0x46c00182470922)))) (q (q (q (w 0x16003805a8007 0x152004c0070139 0xbc08d4007800e 0x22001c4910006) (w 0x3ba00ac31905ca 0x101c13480c101b2 0x108c067800f0526 0x1d413284b1083a)) (q (w 0xc2423f8473049a 0x11b424884790112 0x1a424b84130006 0xdf405a808c8047) (w 0x8ac084801d076e 0x118422b847300ea 0x1a418684790916 0x8c24b84130006))) (q (q (w 0xd5c00680fc803b 0x11cc03a84ab076a 0x11b423c8023003a 0x11ca006c4130006) (w 0x11e422b84970106 0x304211401d8006 0x10c0c2819b094a 0xf841138223080e)) (q (w 0x10740678069001a 0x8ac0a1849700ee 0x104c001847908e6 0x101c022805c8047) (w 0x5c420e80bd0182 0x1d4115802d00ee 0x39c21180b708e6 0x8c134828704fa))))) (q (q (q (q (w 0x115c0a1801d08fe 0x125c00680690826 0x760018479090a 0x8e02882d70411) (w 0x134231804100bd 0x1407281730146 0x6c400380090046 0x26c16480fb0372)) (q (w 0x2dc06281970086 0x107406780fd028e 0x121424b8265000b 0x37c23f801d00d2) (w 0x12003c473001a 0xd5c2008423017e 0x8ac0038235076a 0x37c23f847300ea))) (q (q (w 0xc23c8485003a 0x1600680690826 0x31409680a1016d 0x1e067828707be) (w 0x4e13b80b50025 0xd5c19e80170109 0x127405983bf00ca 0x1c211801302e2)) (q (w 0x11840848021030a 0x11fc03a829f0916 0x1074115813d0106 0xc23c8143036e) (w 0x125c239826304ba 0x104c034800d000a 0x2340f684a8800f 0xed41d9836b06ae)))) (q (q (q (w 0x1d41158235076e 0x122c24b800708e6 0x11e4034830d0826 0xc2c03940078006) (w 0x1c411b80e30342 0xf74018808b0202 0xeec1ab833d0762 0x9a424e83bf0772)) (q (w 0x3f405b82b907c2 0x97423f841d028e 0x8ac130826504c6 0x118424b847300ea) (w 0x76424884130916 0xc23c8005001a 0x16034800708ae 0x1d41db826900a5))) (q (q (w 0x1c22b800508e6 0x1a4209800308f2 0x5740d184ce800b 0x42c07580cc800f) (w 0xb1401c8137021a 0x4e2578004801b 0x3a41cf81910051 0x8ac24e814b0776)) (q (w 0x5c13483ac802f 0xb1402c8039043a 0x3dc24283870922 0x3c203401d8962) (w 0x25404b801d0043 0x2410c80ae803b 0x96405d80c307be 0x12a2004c2870336))))))))) (q (q (q (q (w 0xb8c0c280250702 0x68c00a40238136 0xf8411482050162 0x3400b8010802b) (w 0x61c1df836b0666 0x39c1fd849d009e 0x874011801504d2 0xb1402c8039026e)) (q (w 0x2421180f7090a 0x107400280c9003a 0x11fc0a18069036e 0x122c22b846d01be) (w 0xc23c8473003e 0x182006c0130922 0x64026803f034a 0x101c003801b0086))) (q (q (w 0x7407b8485001a 0x6dc20e80050192 0x11fc0a18069003e 0x11b4239845701be) (w 0x1e009800308f2 0x39c102804f0015 0x8c00a807b07da 0xb1402c8137043a)) (q (w 0x3dc24280c90922 0x11e406f847f0286 0xac009846d0006 0x26401080050132) (w 0x1a400e8009000e 0x11b40db841d0192 0x7c22b81430026 0x11fc001847908e6)))) (q (q (q (w 0x12003c00501be 0x12c2004c0070122 0x69c053400b8126 0x1ec14c80e7040a) (w 0x2c0688093002a 0x4dc10e80090046 0x121416284070072 0x4c0db841d01ee)) (q (w 0x11cc00184790286 0x136c24c849708ae 0x11fc003846d0922 0x3a004c00501be) (w 0x6dc20e80090126 0x125c26d849908e6 0x11fc002800308f2 0x124422b814301be))) (q (w 0x5840024003800e 0x92c1d640038006 0x1c09080e6800f 0x37c23f80690496) (w 0x19c0008003000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2506725 : (runProg 5 (evenMask 217) (s2506725,get4 s2506725 0) p2506725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h44 h59 h64 h92 h96 h110 h114 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506725 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1932 101),Z3875,(R (R u1 Z18 1) u5 5)⟩,⟨Z551,Z2414,(R Z4139 u126 126),Z551⟩,⟨Z989,(R u57 Z3124 57),Z989,Z989⟩,⟨(R u96 Z1529 96),Z3577,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u1 Z104 1),Z2046,(R Z3977 u120 120),(R u1 Z104 1)⟩,⟨Z648,Z2604,Z648,Z648⟩,⟨(R u85 Z1112 85),(R u64 Z3270 64),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1599,Z3658,Z1599,Z1599⟩⟩,⟨⟨Z180,(R (R Z2217 u105 105) u123 123),(R Z4031 u124 124),Z180⟩,⟨Z782,Z2664,Z782,Z782⟩,⟨(R Z1231 u120 120),Z3351,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1773,Z3742,Z1773,Z1773⟩⟩,⟨⟨Z405,Z2341,(R Z4097 u124 124),Z405⟩,⟨Z897,Z2830,Z897,Z897⟩,⟨(R u96 (R u92 Z1426 92) 96),Z3491,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R Z1839 u44 44),Z3823,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1957 u110 110),(R Z3916 u126 126),(R u65 Z23 65)⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z2420,(R Z4155 u120 120),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,⟨(R Z1011 u28 28),(R u64 Z3174 64),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1566,Z3598,Z1566,Z1566⟩⟩,⟨⟨Z139,(R Z2060 u120 120),(R Z4011 u124 124),Z139⟩,⟨Z681,(R Z2619 u59 59),Z681,Z681⟩,⟨Z1154,(R u64 Z3281 64),Z1154,Z1154⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3666,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R Z272 u5 5),Z2256,(R Z4044 u90 90),(R Z272 u5 5)⟩,⟨Z816,(R u114 Z2676 114),Z816,Z816⟩,⟨(R u57 Z1251 57),Z3399,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1788,Z3752,Z1788,Z1788⟩⟩,⟨⟨Z462,Z2382,Z4107,Z462⟩,⟨Z936,(R u64 Z2870 64),Z936,Z936⟩,⟨(R u21 Z1456 21),Z3512,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z1851,Z3833,Z1851,Z1851⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1973 37),(R Z3936 u120 120),(R u65 Z31 65)⟩,⟨(R u92 Z594 92),(R (R Z2482 u110 110) u128 128),(R (R Z4162 u120 120) u124 124),(R u92 Z594 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3227,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1577 u32 32),Z3620,(R Z1577 u32 32),(R Z1577 u32 32)⟩⟩,⟨⟨Z155,Z2135,(R Z4017 u90 90),Z155⟩,⟨(R Z723 u110 110),(R (R Z2646 u113 113) u123 123),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u85 Z1169 85),Z3321,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3708,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z293,(R u37 Z2278 37),Z4053,Z293⟩,⟨(R u96 Z822 96),(R u37 (R u21 Z2720 21) 37),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3433,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1808,Z3765,Z1808,Z1808⟩⟩,⟨⟨Z473,Z2394,(R (R Z4120 u106 106) u120 120),Z473⟩,⟨Z945,(R u57 Z2926 57),Z945,Z945⟩,⟨(R u85 Z1481 85),Z3524,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z1879 37),Z3859,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z2000 101),(R Z3950 u106 106),(R u1 Z39 1)⟩,⟨(R u92 Z611 92),(R (R Z2487 u110 110) u128 128),(R Z4166 u124 124),(R u92 Z611 92)⟩,⟨(R u21 Z1081 21),(R (R Z3261 u125 125) u128 128),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u96 Z1588 96),Z3649,(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨Z160,(R (R Z2143 u44 44) u58 58),Z4025,Z160⟩,⟨Z774,Z2654,Z774,Z774⟩,⟨(R u96 Z1216 96),Z3327,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u114 Z1750 114),Z3718,(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩,⟨⟨Z353,(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z4063 u126 126),Z353⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2803 u120 120) u126 126),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R (R Z1365 u11 11) u28 28) u59 59),Z3446,(R (R (R Z1365 u11 11) u28 28) u59 59),(R (R (R Z1365 u11 11) u28 28) u59 59)⟩,⟨Z1818,Z3784,Z1818,Z1818⟩⟩,⟨⟨Z479,Z2406,(R Z4130 u124 124),Z479⟩,⟨Z971,(R u57 Z3111 57),Z971,Z971⟩,⟨Z1517,Z3569,Z1517,Z1517⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3868,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1934 101),Z3879,(R u65 Z19 65)⟩,⟨Z556,Z2415,(R Z4150 u120 120),Z556⟩,⟨Z992,Z3129,Z992,Z992⟩,⟨(R u96 Z1540 96),Z3578,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R u65 Z125 65),Z2048,(R Z3978 u124 124),(R u65 Z125 65)⟩,⟨Z650,Z2610,Z650,Z650⟩,⟨(R u21 Z1131 21),(R u64 Z3275 64),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u96 (R u92 Z1633 92) 96),Z3661,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩⟩,⟨⟨Z182,(R (R Z2219 u105 105) u123 123),(R Z4032 u126 126),Z182⟩,⟨(R Z800 u32 32),Z2665,(R Z800 u32 32),(R Z800 u32 32)⟩,⟨(R u57 Z1239 57),Z3372,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1774,Z3745,Z1774,Z1774⟩⟩,⟨⟨Z406,Z2346,(R Z4098 u124 124),Z406⟩,⟨(R Z906 u50 50),Z2849,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z3495,(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩,⟨(R Z1843 u44 44),Z3825,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 Z1960 37),Z3922,(R u65 Z25 65)⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z2427,(R Z4156 u124 124),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,⟨(R Z1014 u28 28),(R Z3183 u58 58),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1570,Z3601,Z1570,Z1570⟩⟩,⟨⟨Z141,(R u57 Z2067 57),(R Z4012 u124 124),Z141⟩,⟨Z718,(R (R Z2641 u113 113) u123 123),Z718,Z718⟩,⟨(R u85 Z1158 85),Z3317,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3668,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z287,Z2267,(R (R Z4046 u90 90) u120 120),Z287⟩,⟨(R u96 Z817 96),(R u114 Z2677 114),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨Z1305,Z3408,Z1305,Z1305⟩,⟨Z1797,Z3756,Z1797,Z1797⟩⟩,⟨⟨Z463,Z2383,(R Z4110 u120 120),Z463⟩,⟨Z941,(R u64 Z2873 64),Z941,Z941⟩,⟨(R u21 Z1461 21),Z3515,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z1867,Z3835,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1986 101),(R Z3937 u124 124),(R u65 Z32 65)⟩,⟨(R u92 Z601 92),(R (R Z2484 u110 110) u128 128),(R (R Z4163 u120 120) u126 126),(R u92 Z601 92)⟩,⟨(R u85 Z1062 85),Z3231,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u96 Z1580 96),Z3632,(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩,⟨⟨Z156,(R (R Z2138 u44 44) u58 58),Z4018,Z156⟩,⟨Z727,Z2647,Z727,Z727⟩,⟨(R u85 Z1170 85),Z3322,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1723,Z3713,Z1723,Z1723⟩⟩,⟨⟨(R Z326 u5 5),(R u37 Z2284 37),Z4059,(R Z326 u5 5)⟩,⟨(R u96 Z823 96),(R u101 (R u85 Z2736 85) 101),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R (R Z1314 u28 28) u58 58),Z3436,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1810,Z3769,Z1810,Z1810⟩⟩,⟨⟨Z474,Z2395,(R (R Z4121 u106 106) u124 124),Z474⟩,⟨Z946,(R u57 Z2928 57),Z946,Z946⟩,⟨(R (R Z1496 u89 89) u125 125),Z3543,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3863,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2011,(R Z3957 u120 120),(R u1 Z45 1)⟩,⟨Z613,(R Z2511 u50 50),(R Z4167 u126 126),Z613⟩,⟨(R u21 Z1084 21),(R u64 Z3265 64),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u96 Z1589 96),Z3651,(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩,⟨⟨Z161,Z2170,Z4027,Z161⟩,⟨Z775,Z2655,Z775,Z775⟩,⟨(R u96 Z1219 96),Z3328,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1765,Z3721,Z1765,Z1765⟩⟩,⟨⟨Z377,Z2330,Z4085,Z377⟩,⟨(R u85 (R u65 Z862 65) 85),Z2806,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1366 u11 11) u28 28) u59 59),Z3449,(R (R (R Z1366 u11 11) u28 28) u59 59),(R (R (R Z1366 u11 11) u28 28) u59 59)⟩,⟨Z1821,Z3786,Z1821,Z1821⟩⟩,⟨⟨Z486,Z2409,(R Z4131 u126 126),Z486⟩,⟨Z980,(R u57 Z3112 57),Z980,Z980⟩,⟨Z1518,Z3570,Z1518,Z1518⟩,⟨(R u37 Z1906 37),Z3870,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1935 101),Z3881,(R u65 Z21 65)⟩,⟨Z564,Z2416,(R Z4151 u124 124),Z564⟩,⟨Z999,Z3168,Z999,Z999⟩,⟨Z1553,Z3579,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z126 65),Z2052,(R Z4009 u120 120),(R u65 Z126 65)⟩,⟨Z651,(R Z2615 u59 59),Z651,Z651⟩,⟨(R u21 Z1140 21),(R u64 Z3276 64),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z3663,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩⟩,⟨⟨Z186,(R (R Z2222 u105 105) u123 123),(R Z4038 u90 90),Z186⟩,⟨(R u96 Z813 96),Z2666,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u57 Z1242 57),Z3384,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1782,Z3746,Z1782,Z1782⟩⟩,⟨⟨(R Z429 u11 11),Z2348,(R Z4099 u126 126),(R Z429 u11 11)⟩,⟨(R u114 Z922 114),Z2850,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R (R u92 (R Z1444 u90 90) 92) u124 124),Z3500,(R (R u92 (R Z1444 u90 90) 92) u124 124),(R (R u92 (R Z1444 u90 90) 92) u124 124)⟩,⟨(R Z1844 u44 44),Z3829,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z1969 37),Z3924,(R u65 Z26 65)⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z2435,(R Z4157 u124 124),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,⟨(R Z1015 u28 28),Z3211,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1571,Z3610,Z1571,Z1571⟩⟩,⟨⟨Z149,(R u57 Z2070 57),(R Z4013 u126 126),Z149⟩,⟨(R Z719 u110 110),(R (R Z2642 u113 113) u123 123),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u85 Z1167 85),Z3318,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3670,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z288,(R (R Z2273 u106 106) u124 124),(R (R Z4047 u90 90) u124 124),Z288⟩,⟨Z818,(R u37 (R u21 Z2716 21) 37),Z818,Z818⟩,⟨(R (R Z1310 u28 28) u58 58),Z3410,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1799,Z3757,Z1799,Z1799⟩⟩,⟨⟨Z469,Z2387,(R Z4111 u124 124),Z469⟩,⟨Z943,Z2882,Z943,Z943⟩,⟨(R u21 Z1462 21),Z3521,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u37 Z1873 37),Z3854,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1988 101),(R Z3938 u126 126),(R (R u65 Z34 65) u69 69)⟩,⟨(R u92 Z605 92),(R (R Z2485 u110 110) u128 128),(R Z4164 u120 120),(R u92 Z605 92)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 Z1583 96),Z3637,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨Z158,(R (R Z2140 u44 44) u58 58),Z4020,Z158⟩,⟨Z734,Z2652,Z734,Z734⟩,⟨(R u85 Z1171 85),Z3323,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1727,Z3715,Z1727,Z1727⟩⟩,⟨⟨(R Z350 u69 69),(R u37 Z2287 37),(R Z4061 u120 120),(R Z350 u69 69)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u85 Z2742 85) 101),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3437,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z1811,Z3773,Z1811,Z1811⟩⟩,⟨⟨Z475,Z2399,(R (R Z4122 u106 106) u126 126),Z475⟩,⟨Z956,(R (R (R u57 Z2929 57) u58 58) u59 59),Z956,Z956⟩,⟨Z1506,Z3563,Z1506,Z1506⟩,⟨(R u101 Z1891 101),Z3864,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2030,(R Z3958 u124 124),(R u1 Z91 1)⟩,⟨(R Z640 u5 5),(R u114 (R Z2590 u113 113) 114),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u85 Z1107 85),(R u64 Z3266 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1595,Z3653,Z1595,Z1595⟩⟩,⟨⟨Z163,(R (R (R Z2193 u11 11) u44 44) u59 59),Z4028,Z163⟩,⟨Z777,Z2656,Z777,Z777⟩,⟨(R u96 Z1222 96),Z3339,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1770,Z3722,Z1770,Z1770⟩⟩,⟨⟨Z400,Z2335,(R Z4095 u120 120),Z400⟩,⟨(R u85 (R u65 Z868 65) 85),Z2812,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3469,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z1822,Z3789,Z1822,Z1822⟩⟩,⟨⟨Z496,Z2411,(R Z4137 u120 120),Z496⟩,⟨Z982,(R u57 Z3117 57),Z982,Z982⟩,⟨Z1519,Z3572,Z1519,Z1519⟩,⟨(R u37 Z1907 37),Z3871,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1941 101),(R Z3915 u124 124),(R u65 Z22 65)⟩,⟨(R (R Z587 u11 11) u44 44),Z2418,(R Z4154 u120 120),(R (R Z587 u11 11) u44 44)⟩,⟨Z1001,(R u64 Z3172 64),Z1001,Z1001⟩,⟨Z1565,Z3589,Z1565,Z1565⟩⟩,⟨⟨(R u65 Z129 65),Z2055,(R Z4010 u120 120),(R u65 Z129 65)⟩,⟨(R Z670 u69 69),(R Z2618 u59 59),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u21 Z1144 21),(R u64 Z3278 64),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R u96 Z1656 96) u128 128),Z3665,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩⟩,⟨⟨Z190,Z2254,(R Z4041 u90 90),Z190⟩,⟨Z814,Z2667,Z814,Z814⟩,⟨(R u57 Z1245 57),Z3385,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1785,Z3749,Z1785,Z1785⟩⟩,⟨⟨(R u65 Z443 65),Z2353,(R Z4100 u126 126),(R u65 Z443 65)⟩,⟨(R Z930 u90 90),(R Z2855 u120 120),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u21 Z1449 21),Z3505,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1845,Z3830,Z1845,Z1845⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1972 37),Z3931,(R u65 Z27 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R u64 Z2438 64),(R Z4159 u126 126),(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1044 21),(R u64 Z3221 64),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1572,Z3613,Z1572,Z1572⟩⟩,⟨⟨Z150,(R u57 Z2074 57),(R Z4014 u126 126),Z150⟩,⟨(R Z720 u110 110),(R (R Z2644 u113 113) u123 123),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u85 Z1168 85),Z3319,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3707,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z291,Z2276,(R (R Z4048 u90 90) u126 126),Z291⟩,⟨(R u96 Z819 96),(R u37 (R u21 Z2719 21) 37),(R u96 Z819 96),(R u96 Z819 96)⟩,⟨(R (R Z1311 u28 28) u58 58),Z3432,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1801,Z3763,Z1801,Z1801⟩⟩,⟨⟨Z471,Z2388,(R Z4112 u126 126),Z471⟩,⟨Z944,(R u57 Z2924 57),Z944,Z944⟩,⟨Z1470,Z3522,Z1470,Z1470⟩,⟨(R u37 Z1875 37),Z3858,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1996 101),Z3943,(R u1 Z38 1)⟩,⟨(R u92 Z607 92),(R Z2486 u128 128),(R (R Z4165 u124 124) u126 126),(R u92 Z607 92)⟩,⟨(R u21 Z1078 21),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u96 Z1586 96),Z3641,(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨Z159,(R (R Z2141 u44 44) u58 58),Z4022,Z159⟩,⟨Z767,Z2653,Z767,Z767⟩,⟨Z1201,Z3325,Z1201,Z1201⟩,⟨(R Z1735 u50 50),Z3716,(R Z1735 u50 50),(R Z1735 u50 50)⟩⟩,⟨⟨(R Z352 u69 69),(R u37 Z2290 37),(R Z4062 u124 124),(R Z352 u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 Z2798 114),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R Z1364 u11 11) u28 28) u59 59),Z3439,(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R (R Z1364 u11 11) u28 28) u59 59)⟩,⟨Z1813,Z3774,Z1813,Z1813⟩⟩,⟨⟨Z478,Z2400,(R Z4129 u120 120),Z478⟩,⟨Z959,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z959,Z959⟩,⟨Z1507,Z3564,Z1507,Z1507⟩,⟨(R u101 Z1895 101),Z3866,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2042,Z3969,(R u1 Z92 1)⟩,⟨(R Z642 u5 5),Z2594,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u85 Z1108 85),(R u64 Z3269 64),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1598,Z3656,Z1598,Z1598⟩⟩,⟨⟨Z179,(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z4030 u120 120),Z179⟩,⟨Z778,Z2657,Z778,Z778⟩,⟨(R u96 Z1225 96),Z3341,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1771,Z3724,Z1771,Z1771⟩⟩,⟨⟨Z401,Z2340,(R Z4096 u120 120),Z401⟩,⟨Z894,Z2813,Z894,Z894⟩,⟨(R u96 (R u92 Z1425 92) 96),Z3488,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z1834,Z3792,Z1834,Z1834⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z2413,(R Z4138 u124 124),(R (R Z509 u90 90) u106 106)⟩,⟨Z983,(R u57 Z3118 57),Z983,Z983⟩,⟨(R Z1524 u32 32),Z3574,(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u37 Z1910 37),Z3872,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2506725 ok2506725)
