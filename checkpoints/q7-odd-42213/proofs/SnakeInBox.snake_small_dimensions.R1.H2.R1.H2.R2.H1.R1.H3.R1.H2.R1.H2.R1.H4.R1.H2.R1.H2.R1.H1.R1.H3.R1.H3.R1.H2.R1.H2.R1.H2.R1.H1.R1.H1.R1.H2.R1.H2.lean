import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473689) (lf 155655) (lf 155655)) (node (lf 2214846493) (lf 16643981379) (lf 2214846493) (lf 2214846493)) (lf 96114251527134608856825886) (lf 8255135771)) (node (node (lf 92919001325701) (lf 3490121) (lf 92919001325701) (lf 92919001325701)) (lf 127005338427527) (lf 113812943986823) (lf 13060772241828601151522)) (node (node (lf 46732801155093) (lf 3211649) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 14027432077) (lf 15973843152)) (node (node (lf 84628054252200188107210772) (lf 14227767331) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9076653868811560468630) (lf 990910679573102740) (lf 2040024))) (node (node (node (lf 4630814725) (lf 3227941) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631633) (lf 136353669906516) (lf 88521357631633) (lf 88521357631633)) (lf 140200551768223) (lf 8389369933)) (node (node (lf 112710479126669) (lf 3539287) (lf 112710479126669) (lf 112710479126669)) (lf 96768366002340) (lf 57729796874311) (lf 108203214782563847118569510)) (node (node (lf 99516339626117) (lf 92369177608216) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 16040714439) (lf 811091)) (node (node (lf 972865490711134344) (lf 11275165736) (lf 972865490711134344) (lf 972865490711134344)) (lf 66524279119897) (lf 9076798002144061571270) (lf 139105000063196))) (node (node (node (lf 4765048839) (lf 3178801) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 17046683755) (lf 1351717) (lf 1351717)) (lf 1614019) (lf 8523604059)) (node (node (lf 927837190414786694) (lf 3506535) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288703013) (lf 119310502109321) (lf 1007723)) (node (node (lf 47830836371475) (lf 10469269532) (lf 47830836371475) (lf 47830836371475)) (lf 12550840499) (lf 14027399313) (lf 8121131093)) (node (node (lf 981886983952629915) (lf 139650057355316) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953542813) (lf 66526426882073) (lf 1040505))) (node (node (node (lf 22541666164741) (lf 3211577) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 117111747289221) (lf 1144036915530088654)) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 1695939) (lf 1957999)) (node (node (lf 118207768879239) (lf 98966650126366) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 51132995510293) (lf 17114800375)) (node (node (lf 52231030431767) (lf 117660629778496) (lf 52231030431767) (lf 52231030431767)) (lf 1135012671697354924) (lf 136903762026697) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 2214846481) (lf 17046683715) (lf 2214846481) (lf 2214846481)) (lf 106115691372719) (lf 14832853147)) (node (node (lf 110511187435657) (lf 3342667) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531652230) (lf 127008023109831) (lf 15906414757)) (node (node (lf 83417800140907063963435012) (lf 98965710602256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416605737) (lf 15906611405) (lf 15973613744)) (node (node (lf 88520954929301) (lf 16643981347) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136309) (lf 103367511432038939215151174) (lf 8255135803))) (node (node (node (lf 11074117765) (lf 3227943) (lf 11074117765) (lf 11074117765)) (node (lf 106113677910161) (lf 15772336214) (lf 106113677910161) (lf 106113677910161)) (lf 4362477601) (lf 68725718556701)) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (lf 96768365985928) (lf 57729796874249) (lf 1108016365720846502)) (node (node (lf 6641530511650192507012) (lf 10201096216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460905) (lf 16040714383) (lf 2056439)) (node (node (lf 32437673631771) (lf 139649252048936) (lf 32437673631771) (lf 32437673631771)) (lf 66524279021593) (lf 9076798002144061472918) (lf 115457101795695841518534718))) (node (node (node (lf 11208302727) (lf 3309875) (lf 11208302727) (lf 11208302727)) (node (lf 10773132750418740527108) (lf 139654889193596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1613893) (lf 6376054815)) (node (node (lf 26940249612297) (lf 3211631) (lf 26940249612297) (lf 26940249612297)) (lf 1450157) (lf 936859236700815496) (lf 2056427)) (node (node (lf 47832447049751) (lf 105563585773596) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 6107603027) (lf 7852433461)) (node (node (lf 10478164982626875818004) (lf 109963377180726) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16980074653) (lf 48933972287513) (lf 1024065))) (node (node (node (lf 40134926016521) (lf 3326271) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 1630279) (lf 1144036915261587614)) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (lf 7449600047) (lf 1925339) (lf 17114718439)) (node (node (lf 118209782145171) (lf 116558836432926) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 102762974708232082422267924) (lf 17114783975)) (node (node (lf 86441664369572614550765582) (lf 136352327729216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1135012671294636188) (lf 1117012018962530504) (lf 3457287)))) (node (node (node (node (lf 106662426886276) (lf 3522845) (lf 106662426886276) (lf 106662426886276)) (node (lf 2214830105) (lf 126457259802696) (lf 2214830105) (lf 2214830105)) (lf 140200686117039) (lf 1810525)) (node (node (lf 7379454313395251101828) (lf 3424597) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89464347826477860678582308) (lf 7896134315035445444742) (lf 129757540286628)) (node (node (lf 117108525670547) (lf 109960827043856) (lf 117108525670547) (lf 117108525670547)) (lf 11215841098488869093392) (lf 6376005711) (lf 958547)) (node (node (lf 119307280507017) (lf 100066832859176) (lf 119307280507017) (lf 119307280507017)) (lf 31339772715033) (lf 103367511432038939215052822) (lf 16980598971))) (node (node (node (lf 13221798021) (lf 3457321) (lf 13221798021) (lf 13221798021)) (node (lf 106113677861009) (lf 15435915366) (lf 106113677861009) (lf 106113677861009)) (lf 106115691323553) (lf 139103053717709)) (node (node (lf 9961593105863934074886) (lf 3539297) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 876603) (lf 99135754527527676485877768) (lf 9076870067985174806694)) (node (node (lf 30238247673875) (lf 117657945423896) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 5436465169) (lf 2056419)) (node (node (lf 87421711769747) (lf 13087703092) (lf 87421711769747) (lf 87421711769747)) (lf 8254873627) (lf 48934106603593) (lf 1148555360443678910))) (node (node (node (lf 13355835527) (lf 3473717) (lf 13355835527) (lf 13355835527)) (lf 12148088997) (lf 11953868503918561476612) (lf 69825364418591)) (node (node (lf 7674638247921714299016) (lf 3482023) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1417357) (lf 647245) (lf 1941709)) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11363446580124630417428) (lf 14430150867) (lf 8121147479)) (node (node (lf 10805813397) (lf 12214689846) (lf 10805813397) (lf 10805813397)) (lf 12953428125) (lf 8120901657) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (lf 100617059377319) (lf 56630687899719) (lf 778321)) (node (node (lf 29138736029715) (lf 3391869) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 7315529805) (lf 17114718383)) (node (node (lf 118209782145159) (lf 136350046027806) (lf 118209782145159) (lf 118209782145159)) (lf 93696104703966975552176150) (lf 119311307530389) (lf 16577781943)) (node (node (lf 7010483411371519295630) (lf 13423370312) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356211743) (lf 1117012018828214424) (lf 3293455)))) (node (node (node (node (lf 4630585349) (lf 3211553) (lf 4630585349) (lf 4630585349)) (node (lf 2214797329) (lf 139651399532616) (lf 2214797329) (lf 2214797329)) (lf 140200551866527) (lf 51133398294557)) (node (node (lf 42333143965709) (lf 3359063) (lf 42333143965709) (lf 42333143965709)) (lf 97318121824421) (lf 1646665) (lf 61029808365607)) (node (node (lf 117108525703317) (lf 139647641436176) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783057) (lf 14027448519) (lf 974899)) (node (node (lf 720660063086346376) (lf 109962437656616) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953542169) (lf 119311441649815) (lf 9372081034554964132026))) (node (node (node (lf 4764803079) (lf 3195179) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 16643981419) (lf 303139) (lf 303139)) (lf 565315) (lf 995415378645057692)) (node (node (lf 113810124972175) (lf 3342691) (lf 113810124972175) (lf 113810124972175)) (lf 1925293) (lf 114912455614601) (lf 66527500509225)) (node (node (lf 30238247673863) (lf 136349643374616) (lf 30238247673863) (lf 30238247673863)) (lf 3959873587) (lf 14027448521) (lf 1859763)) (node (node (lf 120407194820755) (lf 126455917625396) (lf 120407194820755) (lf 120407194820755)) (lf 1532059) (lf 8120901719) (lf 9408965512754617893054))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148056197) (lf 14295834821) (lf 140202699579599)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 1695949) (lf 15906480301)) (node (node (lf 87421443301511) (lf 136349911810076) (lf 87421443301511) (lf 87421443301511)) (lf 11363716796102272647188) (lf 14430134419) (lf 8523800631)) (node (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (lf 16980025517) (lf 119311441764505) (lf 3260675))) (node (node (node (lf 110511187370119) (lf 3342663) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 56630687883271) (lf 729121)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 7315496973) (lf 140203773255855)) (node (node (lf 18143619768341) (lf 12080021539) (lf 18143619768341) (lf 18143619768341)) (lf 1107989974220161190) (lf 990910679573217476) (lf 16712122584)) (node (node (lf 8191210140077751713934) (lf 14362894422) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823216705567) (lf 6241869851) (lf 3211543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022437905) (lf 16644595832) (lf 18144022437905) (lf 18144022437905)) (lf 106115691405495) (lf 14967087323)) (node (node (lf 110511187370117) (lf 3162443) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298439) (lf 127008023060679) (lf 1892579)) (node (node (lf 46731190509573) (lf 85771570872336) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622121) (lf 14832738501) (lf 15973843120)) (node (node (lf 84628054252196339615170568) (lf 14362001443) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558581) (lf 1761367) (lf 2056315))) (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 138552693194836) (lf 106113677910173) (lf 106113677910173)) (lf 7084410014100092207262) (lf 8389369885)) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (lf 792726454291169416) (lf 44535120453641) (lf 108203214782563297027211302)) (node (node (lf 117108525670533) (lf 98966247473176) (lf 117108525670533) (lf 117108525670533)) (lf 12953460909) (lf 13893165199) (lf 811059)) (node (node (lf 972865490711117960) (lf 15771959336) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737953443865) (lf 8191327264458147414166) (lf 2089087))) (node (node (node (lf 79187223900077411688054791) (lf 3211569) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 29140078370853) (lf 17047576702) (lf 29140078370853) (lf 29140078370853)) (lf 1630403) (lf 6376087583)) (node (node (lf 927837191354310790) (lf 3539303) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288702989) (lf 119311039013001) (lf 1941739)) (node (node (lf 47832446984211) (lf 92369446043676) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 941365585509941392) (lf 8121131061)) (node (node (lf 981886983818403986) (lf 105565330604086) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980123835) (lf 5973385289) (lf 8523817025))) (node (node (node (lf 40133852209157) (lf 3359035) (lf 40133852209157) (lf 40133852209157)) (lf 30239321546759) (lf 13758931077) (lf 1004422578034032798)) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (lf 3154436111) (lf 1794255) (lf 69826438291535)) (node (node (lf 118209782161559) (lf 100066161770526) (lf 118209782161559) (lf 118209782161559)) (lf 34638441930803) (lf 102762974726248130400632900) (lf 16712130791)) (node (node (lf 52231030431759) (lf 126456722931776) (lf 52231030431759) (lf 52231030431759)) (lf 1135012671697354908) (lf 119311307448473) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1204359) (lf 1204359)) (node (lf 4362346527) (lf 17047249022) (lf 4362346527) (lf 4362346527)) (lf 106115691372703) (lf 16846151899)) (node (node (lf 110512261177481) (lf 3293521) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 118211393151111) (lf 15839543492)) (node (node (lf 86321931657363) (lf 100065222246416) (lf 86321931657363) (lf 86321931657363)) (lf 26941055115281) (lf 14832738445) (lf 15839396016)) (node (node (lf 119307280507029) (lf 16912449571) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558569) (lf 103366625961301253300994070) (lf 114248139091603012690067514))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (node (lf 88521223381137) (lf 136353804124246) (lf 88521223381137) (lf 88521223381137)) (lf 11806208975238511067168) (lf 139103053766869)) (node (node (lf 17043571204103) (lf 3473761) (lf 17043571204103) (lf 17043571204103)) (lf 385069) (lf 99135754527527676485877828) (lf 1071983720075411622)) (node (node (lf 7822230220957683957892) (lf 13087473688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879653521) (lf 8781650092566125265038) (lf 2023651)) (node (node (lf 50029859676187) (lf 100067638165556) (lf 50029859676187) (lf 50029859676187)) (lf 94298575369917379513745432) (lf 9076798001593970114710) (lf 140204578824415))) (node (node (node (lf 13355786375) (lf 3375413) (lf 13355786375) (lf 13355786375)) (lf 95119098552453) (lf 46734412161093) (lf 8523604047)) (node (node (lf 82209907429036952849072140) (lf 3244399) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1417381) (lf 972888033719779464) (lf 1941613)) (node (node (lf 47832446984199) (lf 10469531676) (lf 47832446984199) (lf 47832446984199)) (lf 837769598330101906) (lf 5704933395) (lf 2023543)) (node (node (lf 10478164982626875817996) (lf 116560447045686) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12953493677) (lf 66526426865689) (lf 991297))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (lf 56628540137479) (lf 47834058006599) (lf 778333)) (node (node (lf 7748434236364146507923) (lf 3309947) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 100615985488007) (lf 117658348077086) (lf 100615985488007) (lf 100615985488007)) (lf 93694038668630720082395158) (lf 102762974726246480931749908) (lf 17114783959)) (node (node (lf 88521357582479) (lf 138551351017536) (lf 88521357582479) (lf 88521357582479)) (lf 1564735) (lf 977398781112287384) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3359007) (lf 1089541) (lf 1089541)) (node (lf 2214830097) (lf 13422649416) (lf 2214830097) (lf 2214830097)) (lf 140200686117023) (lf 6241869909)) (node (node (lf 7379454317793297612932) (lf 3473749) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 89464347826474012186542088) (lf 8486430125394151096454) (lf 15839297700)) (node (node (lf 117110136283283) (lf 117657408552976) (lf 117110136283283) (lf 117110136283283)) (lf 11215908654132681342992) (lf 6375989319) (lf 958515)) (node (node (lf 88520954912905) (lf 105564391079976) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136297) (lf 122610110881991) (lf 17114816731))) (node (node (node (lf 7231862348606289805445) (lf 3506473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 725166411895472272) (lf 136354877866086) (lf 725166411895472272) (lf 725166411895472272)) (lf 12953460897) (lf 121510330736797)) (node (node (lf 9961593105864873598982) (lf 3195235) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 10994736881380318609442) (lf 99135754527527676485861384) (lf 66527500755017)) (node (node (lf 47830433718291) (lf 126454038577176) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 5436448841) (lf 2056403)) (node (node (lf 120407194837147) (lf 109963242962996) (lf 120407194837147) (lf 120407194837147)) (lf 11585104751532957909018) (lf 66526426882133) (lf 1148555360443547838))) (node (node (node (lf 11208417415) (lf 3506485) (lf 11208417415) (lf 11208417415)) (lf 11342749829) (lf 117111747322053) (lf 140202699612375)) (node (node (lf 7674638256168252850316) (lf 3359091) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1941677) (lf 876621) (lf 1941677)) (node (node (lf 87421443301523) (lf 117658213859356) (lf 87421443301523) (lf 87421443301523)) (lf 11363716797751741530148) (lf 14698586323) (lf 8121147447)) (node (node (lf 10537312397) (lf 136351656640566) (lf 10537312397) (lf 10537312397)) (lf 16980123821) (lf 66526426767385) (lf 3195139))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (lf 96218610196615) (lf 47833655336967) (lf 778273)) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 5436448781) (lf 16040714415)) (node (node (lf 7895918115861830975622) (lf 138549069316126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93696104730989123407757334) (lf 121510599237829) (lf 16577650871)) (node (node (lf 8191075032088930599054) (lf 14227767363) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823350956087) (lf 1794139) (lf 3457297)))) (node (node (node (node (lf 2483134469) (lf 3244321) (lf 2483134469) (lf 2483134469)) (node (lf 4362346521) (lf 117661971955796) (lf 4362346521) (lf 4362346521)) (lf 105015642808479) (lf 6241820749)) (node (node (lf 9887797121270329483268) (lf 3408215) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 92919941079177) (lf 44535120453701) (lf 108203214782563847118798918)) (node (node (lf 99516071190661) (lf 85772107743256) (lf 99516071190661) (lf 99516071190661)) (lf 12953460911) (lf 14966989007) (lf 1007715)) (node (node (lf 7969714099905612644488) (lf 116559507521576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023605) (lf 135804250415255) (lf 2072701))) (node (node (node (lf 4764852231) (lf 3244331) (lf 4764852231) (lf 4764852231)) (node (lf 319523) (lf 16644923512) (lf 319523) (lf 319523)) (lf 581699) (lf 1135028616763637916)) (node (node (lf 96217938911367) (lf 3359079) (lf 96217938911367) (lf 96217938911367)) (lf 1532079) (lf 119310502125705) (lf 893035)) (node (node (lf 47830433718279) (lf 138548666662936) (lf 47830433718279) (lf 47830433718279)) (lf 3691405331) (lf 14027448465) (lf 1728691)) (node (node (lf 120409073901723) (lf 12080472116) (lf 120409073901723) (lf 120409073901723)) (lf 2056379) (lf 5973401625) (lf 8523849849))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (lf 810742502202318980) (lf 117111478853765) (lf 122609976598687)) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 1679555) (lf 16980484301)) (node (node (lf 100615985504407) (lf 138548935098396) (lf 100615985504407) (lf 100615985504407)) (lf 11363716797751741415444) (lf 14698569875) (lf 7986798679)) (node (node (lf 52231030448159) (lf 13087801408) (lf 52231030448159) (lf 52231030448159)) (lf 16980025501) (lf 136903762043081) (lf 3293443))) (node (node (node (lf 110512261111943) (lf 3375433) (lf 110512261111943) (lf 110512261111943)) (lf 127004935774343) (lf 98531217785703672605851654) (lf 663585)) (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 13745439023113) (lf 12214255651) (lf 13745439023113) (lf 13745439023113)) (lf 1107989974220161174) (lf 990910679573217428) (lf 2040054)) (node (node (lf 1318945) (lf 15435874371) (lf 1318945) (lf 1318945)) (lf 34638307647519) (lf 6376087635) (lf 3277079))))) (node (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 16912449603) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 14832853203)) (node (node (lf 110512261111941) (lf 3244363) (lf 110512261111941) (lf 110512261111941)) (lf 819750800968704134) (lf 118210990497927) (lf 15906660517)) (node (node (lf 46732801187861) (lf 86871082516496) (lf 46732801187861) (lf 46732801187861)) (lf 26941189333009) (lf 15906480325) (lf 130857723101360)) (node (node (lf 84628054252200188107210760) (lf 15435874339) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772813353) (lf 52232641470535) (lf 8523849851))) (node (node (node (lf 11074084997) (lf 3326245) (lf 11074084997) (lf 11074084997)) (node (lf 88521357598865) (lf 139652204838996) (lf 88521357598865) (lf 88521357598865)) (lf 9371806279240076607646) (lf 68725718556749)) (node (node (lf 918828892453732493) (lf 3375457) (lf 918828892453732493) (lf 918828892453732493)) (lf 92919873962120) (lf 57729796874309) (lf 131407143297191)) (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (lf 11879686289) (lf 16040845519) (lf 679987)) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (lf 66524816023593) (lf 9076798002144061571222) (lf 8523735103))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 29139809902597) (lf 138555109113976) (lf 29139809902597) (lf 29139809902597)) (lf 1728707) (lf 6376054863)) (node (node (lf 26939175837705) (lf 3178861) (lf 26939175837705) (lf 26939175837705)) (lf 7315234829) (lf 972891882211819716) (lf 1958123)) (node (node (lf 30238650327047) (lf 98966515908636) (lf 30238650327047) (lf 30238650327047)) (lf 12550856883) (lf 1728595) (lf 8389566549)) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (lf 12550840477) (lf 8120901717) (lf 1040449))) (node (node (node (lf 22541666230281) (lf 3162431) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 14295801989) (lf 1144036915530088606)) (node (node (lf 12013707411) (lf 3539321) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 1925327) (lf 69826438291503)) (node (node (lf 100615985488019) (lf 105563719991326) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680295) (lf 102762089264516544363790356) (lf 16712130775)) (node (node (lf 86441664369572614550798358) (lf 12885778496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1135012671697289372) (lf 136903762026649) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (lf 140200686117047) (lf 14967070875)) (node (node (lf 110512261243017) (lf 3375445) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663461) (lf 127008023044231) (lf 15839543460)) (node (node (lf 99516071190675) (lf 105562780467216) (lf 99516071190675) (lf 99516071190675)) (lf 35737416572945) (lf 15906480269) (lf 974965)) (node (node (lf 88520954929289) (lf 17046683683) (lf 88520954929289) (lf 88520954929289)) (lf 35737953558553) (lf 103367511432038939215151126) (lf 17114833147))) (node (node (node (lf 11074183301) (lf 3375401) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893785) (lf 138552827412566) (lf 106113677893785) (lf 106113677893785)) (lf 12953575601) (lf 121510733455517)) (node (node (lf 25840603766799) (lf 3490145) (lf 25840603766799) (lf 25840603766799)) (lf 483373) (lf 99135164195684672269221896) (lf 1108012517094375590)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 1712209) (lf 2023635)) (node (node (lf 10404369013426366930962) (lf 105565196386356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341787) (lf 1777753) (lf 140203773386943))) (node (node (node (lf 10134610055) (lf 3391797) (lf 10134610055) (lf 10134610055)) (lf 11611218085) (lf 46734143692805) (lf 8523603999)) (node (node (lf 82209907429036952849072136) (lf 3285391) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11611185293) (lf 972891882211819656) (lf 1639370194860736556)) (node (node (lf 84022336846697872777953286) (lf 13087506460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 6107619411) (lf 8523817079)) (node (node (lf 10478164982626875768844) (lf 117659958689846) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12953493661) (lf 8120901705) (lf 1729451534465302592))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88858040197222780681601030) (lf 56630151028807) (lf 6376103969)) (node (node (lf 1220629) (lf 3342715) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 1679437) (lf 16040911023)) (node (node (lf 118208171532423) (lf 126454441230366) (lf 118208171532423) (lf 118208171532423)) (lf 93696104730989123407855654) (lf 102762974726248130400518164) (lf 17114783927)) (node (node (lf 122606352326807) (lf 139650862661696) (lf 122606352326807) (lf 122606352326807)) (lf 35738356244535) (lf 1117012018962530456) (lf 3178765)))) (node (node (node (node (lf 872488965) (lf 3490079) (lf 872488965) (lf 872488965)) (node (lf 4362346525) (lf 136352864600136) (lf 4362346525) (lf 4362346525)) (lf 105015911309471) (lf 8389369947)) (node (node (lf 15944059559941) (lf 3490133) (lf 15944059559941) (lf 15944059559941)) (lf 89464347826477860678582280) (lf 8486466154191170060422) (lf 1892455)) (node (node (lf 86321931657349) (lf 136349106503696) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 5302181903) (lf 1007735)) (node (node (lf 119307817394325) (lf 11274838056) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136281) (lf 122610110881943) (lf 17114816699))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 864779649745649816) (lf 138553901154406) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115624206496) (lf 139103053717661)) (node (node (lf 87420906365063) (lf 3228003) (lf 87420906365063) (lf 87420906365063)) (lf 1433773) (lf 114912455614661) (lf 66527500754985)) (node (node (lf 30238650343447) (lf 10201423896) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 5436416017) (lf 2056371)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (lf 1564859) (lf 48934106603545) (lf 1148555359906676926))) (node (node (node (lf 13355901063) (lf 3522869) (lf 13355901063) (lf 13355901063)) (lf 12148121765) (lf 13758963909) (lf 122610245099679)) (node (node (lf 7674638256168252850312) (lf 3391859) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 876635) (lf 16980484301)) (node (node (lf 100615582834835) (lf 126454307012636) (lf 100615582834835) (lf 100615582834835)) (lf 11363716797751741530132) (lf 14295916691) (lf 8523800679)) (node (node (lf 14832345237) (lf 138550679928886) (lf 14832345237) (lf 14832345237)) (lf 16980123805) (lf 119311441764553) (lf 3227907))) (node (node (node (lf 110510650499207) (lf 3342661) (lf 110510650499207) (lf 110510650499207)) (lf 127005338443943) (lf 56629748359175) (lf 761945)) (node (node (lf 46732801122323) (lf 3441021) (lf 46732801122323) (lf 46732801122323)) (lf 11745419407) (lf 6241755205) (lf 140203773452495)) (node (node (lf 7896026205551422750854) (lf 139648580960286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93696104730988573316399126) (lf 121510599237781) (lf 2039929)) (node (node (lf 8191210140627843104918) (lf 14228676692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576148511) (lf 6376104027) (lf 3522833)))) (node (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 87045020344130017658339344) (lf 126458065109076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551833775) (lf 8389369941)) (node (node (lf 86321394720901) (lf 3473751) (lf 86321394720901) (lf 86321394720901)) (lf 97318121808009) (lf 57729259987013) (lf 108203214782563847118798886)) (node (node (lf 117108257235077) (lf 86871619387416) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766697) (lf 16040730831) (lf 1007699)) (node (node (lf 972865490711134356) (lf 117659019165736) (lf 972865490711134356) (lf 972865490711134356)) (lf 31339638497305) (lf 135804653068487) (lf 14020088513050675347548))) (node (node (node (lf 2617434119) (lf 3260715) (lf 2617434119) (lf 2617434119)) (node (lf 417827) (lf 16912449643) (lf 417827) (lf 417827)) (lf 680003) (lf 1826911)) (node (node (lf 113811198828687) (lf 3408231) (lf 113811198828687) (lf 113811198828687)) (lf 128655344124076) (lf 119311039013061) (lf 909419)) (node (node (lf 47832447000599) (lf 139648178307096) (lf 47832447000599) (lf 47832447000599)) (lf 92484965266054652776169490) (lf 14027432137) (lf 1126035161941164210)) (node (node (lf 837756402579759250) (lf 136351522422836) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845889723) (lf 66526426882121) (lf 1040509))) (node (node (node (lf 22541666164743) (lf 3506487) (lf 22541666164743) (lf 22541666164743)) (lf 1368103) (lf 13490495621) (lf 140202699579551)) (node (node (lf 3422724115) (lf 3408249) (lf 3422724115) (lf 3422724115)) (lf 3288719375) (lf 1794253) (lf 16980484269)) (node (node (lf 118208171548823) (lf 139648446742556) (lf 118208171548823) (lf 118208171548823)) (lf 12148056213) (lf 8043744303020015894674) (lf 7986798647)) (node (node (lf 34636696870935) (lf 109964048269376) (lf 34636696870935) (lf 34636696870935)) (lf 16979959965) (lf 119311441666201) (lf 3326211))) (node (node (node (lf 92918464454789) (lf 3424585) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360903) (lf 118211393167559) (lf 12986931216839938277408)) (node (node (lf 29138736029701) (lf 3506559) (lf 29138736029701) (lf 29138736029701)) (lf 16040452239) (lf 14832771277) (lf 16040960209)) (node (node (lf 84626873552489231146975240) (lf 12885426211) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1107986125593821334) (lf 972894631594852500) (lf 16712122584)) (node (node (lf 18144022470681) (lf 15436636262) (lf 18144022470681) (lf 18144022470681)) (lf 69823216672815) (lf 6376087579) (lf 3375385))))) (node (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 2214846489) (lf 16913031292) (lf 2214846489) (lf 2214846489)) (lf 140200686117051) (lf 16846135515)) (node (node (lf 92919001391241) (lf 3293515) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487942) (lf 127007083520135) (lf 15235326117)) (node (node (lf 46732801122309) (lf 92368640737296) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622097) (lf 13758931085) (lf 130857723101360)) (node (node (lf 84628054252200188107194376) (lf 1925155) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772813337) (lf 52232641372183) (lf 8523833435))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910169) (lf 126458199326806) (lf 106113677910169) (lf 106113677910169)) (lf 1581121) (lf 51132995575837)) (node (node (lf 918828892453707908) (lf 3408225) (lf 918828892453707908) (lf 918828892453707908)) (lf 96768366002312) (lf 44535120437257) (lf 1108016365720846534)) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (lf 106114751733905) (lf 14966972559) (lf 111830139851395718072385586)) (node (node (lf 17044376608787) (lf 138549740404776) (lf 17044376608787) (lf 17044376608787)) (lf 66524816023577) (lf 9076770979996205891734) (lf 8523604031))) (node (node (node (lf 10134560903) (lf 3277107) (lf 10134560903) (lf 10134560903)) (node (lf 10773096719422698307588) (lf 139654620758136) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1859779) (lf 8523604055)) (node (node (lf 44531361882121) (lf 3309933) (lf 44531361882121) (lf 44531361882121)) (lf 11879686309) (lf 7969930299079227113608) (lf 1925347)) (node (node (lf 47830836371463) (lf 100066027552796) (lf 47830836371463) (lf 47830836371463)) (lf 12282388627) (lf 5839167571) (lf 8389566517)) (node (node (lf 10477894764999764770828) (lf 13087719478) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 16980074677) (lf 5973385241) (lf 1024121))) (node (node (node (lf 40133852274697) (lf 3309887) (lf 40133852274697) (lf 40133852274697)) (lf 56627600613383) (lf 7822338331541218279556) (lf 1144036915530023070)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 4228243471) (lf 1794243) (lf 13503584176538449985582)) (node (node (lf 118208171532435) (lf 109961766567966) (lf 118208171532435) (lf 118208171532435)) (lf 30239992635415) (lf 102762974726248130400632852) (lf 16712130743)) (node (node (lf 86441664369572614550798350) (lf 15772155968) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1135009372759752860) (lf 136903761928345) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3490077) (lf 1597587) (lf 1597587)) (node (lf 35736342732825) (lf 117661166649416) (lf 35736342732825) (lf 35736342732825)) (lf 106115691307167) (lf 9224371956933029675162)) (node (node (lf 6198790635083801870468) (lf 3391829) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663433) (lf 8486466157489772093634) (lf 15168209060)) (node (node (lf 117108257235091) (lf 9664225296) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681343016) (lf 8707854109071898083468) (lf 958563)) (node (node (lf 119307817394327) (lf 98967321215016) (lf 119307817394327) (lf 119307817394327)) (lf 66524816023607) (lf 103367511405016791359471638) (lf 16980599003))) (node (node (node (lf 13221666949) (lf 3408169) (lf 13221666949) (lf 13221666949)) (node (lf 106113677893777) (lf 139652339056726) (lf 106113677893777) (lf 106113677893777)) (lf 12953575585) (lf 139103053766813)) (node (node (lf 43432789811215) (lf 3514795) (lf 43432789811215) (lf 43432789811215)) (lf 483375) (lf 99135754527523827993837576) (lf 1108016365720617126)) (node (node (lf 17044108140563) (lf 116558433779736) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 5436465225) (lf 2023603)) (node (node (lf 10404369013426501148690) (lf 12080144436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254906427) (lf 5973401685) (lf 1148555360443678942))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 11953832472922519257092) (lf 69825364418639)) (node (node (lf 6493974569610265067656) (lf 3342703) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218149) (lf 972891882211803272) (lf 2072813)) (node (node (lf 84023517438318590189256710) (lf 109961632350236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 5839151123) (lf 8121147495)) (node (node (lf 14832345243) (lf 126456051843126) (lf 14832345243) (lf 14832345243)) (lf 16980123829) (lf 5973286937) (lf 3162371))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811120685952352403462) (lf 43435608825863) (lf 778329)) (node (node (lf 15944596496403) (lf 3375485) (lf 15944596496403) (lf 15944596496403)) (lf 11879702671) (lf 5436448837) (lf 17114718415)) (node (node (lf 118209782210711) (lf 10604077086) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407855638) (lf 121510599237843) (lf 16577781975)) (node (node (lf 122606218043535) (lf 13422362691) (lf 122606218043535) (lf 122606218043535)) (lf 35738356211759) (lf 1117012018962432152) (lf 3211535)))) (node (node (node (node (lf 2483101701) (lf 3522847) (lf 2483101701) (lf 2483101701)) (node (lf 35736342700049) (lf 138551887888456) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866551) (lf 68725718605909)) (node (node (lf 24740957921293) (lf 3539285) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826477860678565896) (lf 8486466157489704943750) (lf 57731273252903)) (node (node (lf 99516339658901) (lf 138548129792016) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 7449862223) (lf 974931)) (node (node (lf 119307817394313) (lf 13087604776) (lf 119307817394313) (lf 119307817394313)) (lf 35737953542185) (lf 135804250415303) (lf 16846119099))) (node (node (node (lf 1543577607) (lf 3162411) (lf 1543577607) (lf 1543577607)) (node (lf 864779649745649808) (lf 139653412798566) (lf 864779649745649808) (lf 864779649745649808)) (lf 1597507) (lf 139103053652125)) (node (node (lf 96217938927759) (lf 3309923) (lf 96217938927759) (lf 96217938927759)) (lf 1532077) (lf 119311039013063) (lf 57731273269289)) (node (node (lf 47830836387863) (lf 15771828248) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 120407060603027) (lf 117659824472116) (lf 120407060603027) (lf 120407060603027)) (lf 1532083) (lf 5973401673) (lf 1148553160883421374))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (lf 11611185285) (lf 112713432342661) (lf 140202699612319)) (node (node (lf 7674638256168252833928) (lf 3506547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 118207768879251) (lf 10469859356) (lf 118207768879251) (lf 118207768879251)) (lf 93091568007182266614972436) (lf 14698602707) (lf 8523800663)) (node (node (lf 8117288054694580748428) (lf 139650191573046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12148121757) (lf 136903762043093) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 3211591) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 56630687948871) (lf 761889)) (node (node (lf 15944596496389) (lf 3359103) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 5167947789) (lf 140203773452463)) (node (node (lf 1253401) (lf 11274616867) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 119311307415701) (lf 113643491687329514818043960)) (node (node (lf 8191210140627843072142) (lf 14362001475) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823216705591) (lf 8255152219) (lf 3178773)))) (node (node (node (node (lf 4630683653) (lf 3195173) (lf 4630683653) (lf 4630683653)) (node (lf 88521357631641) (lf 15772319828) (lf 88521357631641) (lf 88521357631641)) (lf 140200551833759) (lf 6241820701)) (node (node (lf 112709673787525) (lf 3490135) (lf 112709673787525) (lf 112709673787525)) (lf 792726454291169416) (lf 40136939708425) (lf 108203214755541699262988326)) (node (node (lf 117110136316053) (lf 10200834072) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 14966972615) (lf 1007667)) (node (node (lf 972861642219094152) (lf 126455112319016) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279119913) (lf 122609976533143) (lf 16980484317))) (node (node (node (lf 4764917767) (lf 3309867) (lf 4764917767) (lf 4764917767)) (node (lf 811043) (lf 16913358972) (lf 811043) (lf 811043)) (lf 811075) (lf 6376087639)) (node (node (lf 927828394321764486) (lf 3457383) (lf 927828394321764486) (lf 927828394321764486)) (lf 1417261) (lf 114912455598217) (lf 876643)) (node (node (lf 30238650327059) (lf 86871887822876) (lf 30238650327059) (lf 30238650327059)) (lf 12282405043) (lf 14027432081) (lf 8389599349)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953542837) (lf 48934106505241) (lf 8523849793))) (node (node (node (lf 40133852209159) (lf 3522871) (lf 40133852209159) (lf 40133852209159)) (lf 30239724216359) (lf 14295867589) (lf 140202699514015)) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 1925325) (lf 15906480301)) (node (node (lf 100615582834823) (lf 92369580261406) (lf 100615582834823) (lf 100615582834823)) (lf 99517749035156) (lf 1744981) (lf 7986667575)) (node (node (lf 52228882915351) (lf 116561118134336) (lf 52228882915351) (lf 52228882915351)) (lf 864793395117523100) (lf 136903762043033) (lf 3350935))) (node (node (node (lf 110510650499205) (lf 3457353) (lf 110510650499205) (lf 110510650499205)) (lf 127005875364007) (lf 127007486189767) (lf 1859683)) (node (node (lf 46730922074117) (lf 3178881) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715618958) (lf 15906513101) (lf 15906513073)) (node (node (lf 84628054144109948558278664) (lf 13422362659) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1107989974220062870) (lf 990909030104334484) (lf 16712122584)) (node (node (lf 18144022470673) (lf 1925187) (lf 18144022470673) (lf 18144022470673)) (lf 69823216672799) (lf 6107586587) (lf 3408153))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26423c5c6c10f15 0x1622525c3a5071e 0x1622526c4710b6e 0x286a527c4770c8a) (w 0xdfa528c5c50b72 0xdea1bbc3770e5e 0x151c2c6437f867e 0x101c20882bc94a7)) (q (w 0x164438b858a880f 0x1ff43f388990b17 0x16ec52ac1850b23 0x16ec2c54a578c92) (w 0x4041aa4a598c92 0x168252dc3330e92 0x226252ec76b0cb2 0x298643d8a5f91f2))) (q (q (w 0x298e34f872306e1 0x1f843f188bf10ba 0x9942c5889d113e 0x1f863af84710d6e) (w 0x1ff4532c8f910ad 0xccc0c0836f14cf 0x23c2535c10114d3 0x97c1b648f191e6)) (q (w 0x20ec12382b307fa 0x1f543e887d7103a 0x29b63ac80030f9e 0x1aa2537c2fd0181) (w 0x602538c72f0e72 0x1eba539c13d0b6a 0x1e8253ac72d0e66 0x29e63c78a778d9e)))) (q (q (q (w 0x1ff2071c0e30379 0x29ee2c681bd94be 0x29f638c87250b19 0x29fe3d087330af5) (w 0x2a060a4833306dd 0x159a541c78d0f41 0x1692542c5470b62 0x2a260ae8a878ed6)) (q (w 0x163a47bc8f911ed 0x151c3af85b10292 0x168c39685a89517 0x49c22d857c8b47) (w 0x2a3e07c8354951b 0x2a4639287110732 0x26fa52cc13714b1 0x1b3c5114a938d9e))) (q (q (w 0x2a5e39487a0952b 0x1016202840f0579 0x277a54cc2270341 0x2a6e4f489dd0bc2) (w 0x2a762f285e71419 0x2a7450a85e31441 0x24b42f0892e953f 0x202a550ca9f1272)) (q (w 0x47c2bd480b91e6 0x226447c888c9547 0x151c2c48565154b 0x213c46f880c954f) (w 0x2aae479886e9553 0x27b4556c6cf1505 0x104c0f84aaf93d6 0x2ace47c88a49563))))) (q (q (q (q (w 0x234e3f388d30e4d 0x1eca427c8df109d 0x2ade32e8ab58826 0x22fc55cc8d11139) (w 0x2af6532884a9577 0x1e3420686e90f61 0x25cc4ba8abf8ee2 0xdda560c96312da)) (q (w 0x107c1bd4ac3883e 0x23cc4474ac58eda 0x1594563c8a7111f 0x2b262a385af0cfa) (w 0x132a565c8a50cf9 0x1b3c3454acd88b2 0x27742f189de959f 0x2266559889895a3))) (q (q (w 0xe241ab4ab38cfa 0x734554835895a7 0x22b645788ac95ab 0x2aae2158aab1099) (w 0x180630083b1035d 0x270a56bc77306f5 0x169a56cc9ed158a 0x237c4484adb8906)) (q (w 0x15ac56ec80d1123 0x89c5584adf839a 0x2b1e563867c9563 0x16a2570c4530af1) (w 0x16a63b5865d090a 0x532571c22d127d 0x17e433e414d8ff2 0xc7415e45f98bfa)))) (q (q (q (w 0x17f63b0877a863b 0x1fe650f84071449 0xdb2572c4530b01 0xccc5694ae790ae) (w 0xd6c389835095a7 0x1d843b28a2e86a3 0x26f408f8a2086b7 0x1f8e3f1880e95d3)) (q (w 0x221a407c2510551 0xacc26b883f1146 0x2bb637882bc95d7 0xf0c1e98aef8d8a) (w 0x1df2579c70315e3 0x12140084af58ece 0x2be6378870295ef 0x1c442b64afb8d9e))) (q (q (w 0x104c21a45658aca 0x23cc46e456d844e 0x15442bd4afd909a 0x2c063b6837a95ff) (w 0x102c581c27706ed 0x2c1e3ab8a46960b 0x15ea544c65d1511 0xb1c15e4b098c6a)) (q (w 0x2c36479884c9617 0x214a501ca030021 0x2c4644a8b0f915e 0x28aa589c56906ae) (w 0x283a58ac5dd0bce 0x2c5658a8a150bbe 0xaf258bc27106ed 0x1d843bc4b19882e)))))) (q (q (q (q (q (w 0x2c763c089389637 0x2c4a44ac8af1129 0x110c57b4b138e92 0x2c7e19482a895ef) (w 0x22ea590c88f11b9 0x1b3c38048bb91f2 0x1cb439d837c9647 0x2c9e3678702964b)) (q (w 0xaca594c7250ad1 0x148437d483f907e 0x156c0db860e9657 0x2cb618f82a8836f) (w 0x1c2a597c3290869 0x68a598c6d7063e 0x732599c22d022e 0x16e42c54b358c46))) (q (q (w 0x2ce619482a6966f 0x15f2572c63315c9 0x1d8c3bc4b3b88b2 0x13ec27f868a967b) (w 0x2d0622f8578967f 0x2d0e42688f3105d 0x19825a2c1150345 0x11643474b478c1a)) (q (w 0x2d2e3cb873c9693 0x1de25a6c72506a9 0x18c45a04b4f8bc2 0x21f646f887c9683) (w 0x2d4625888df9152 0x24725a9c78d0f5d 0x23643ea4b558292 0x2d66001883b16af)))) (q (q (q (w 0x2d6e1e383d90579 0x135c0018b571109 0x2d76199835296af 0x1d5c5afc6470b11) (w 0x2d8e199836c96c3 0xf7415e4b658706 0x1f7c3ee4b678792 0x1f7e1a180ea8fbb)) (q (w 0x135c3f688e71105 0x105416582bc96d3 0x2dae19f837f06be 0x227a5b6c3450e79) (w 0x2dc642e8b6f915e 0x113e3e88873089d 0xaf2439c4d71106 0x4142b34b73868a))) (q (q (w 0x1dea5bac7490c3e 0x1b443454b778ec6 0x151c3af858896f3 0x146436c84ea96f7) (w 0x2df622187090e06 0x1de25bfc5470acd 0x2dc42c54b818bae 0x2a063af8a809707)) (q (w 0xdc25c2c7950579 0xccc2c58b8796e2 0x14643844b89827a 0x295e09b8a569717) (w 0x27b2440c8af1101 0x1f944024b8d8f92 0x2e3e3de8a24900b 0x10125c8c6cb0e05))))) (q (q (q (q (w 0x2e4e111843507a2 0x23d25cac0fb1289 0x1ef44eb48f59122 0x1f5c3ea8002972f) (w 0x1f5e3f38ae68fab 0x1d5c2b38aa516bd 0x150c3804ae78a8e 0x2e663de89a896bf)) (q (w 0x2d2a5cdc0650309 0x23143664b9d8aae 0x220e26b88830fa2 0x2e7e13f8b7306f5) (w 0x217a41ac7e51069 0x9d415e485f8fca 0xe1c19983569743 0x1f9442a4ba38202))) (q (q (w 0x21565ac82b28fcb 0xdb241dc83b0565 0x1ac2574b598e46 0x221644284d6974b) (w 0xaf25d3c3bf0579 0x183a1e2c3d7078a 0x1e4c32b81b38366 0x2ea6367868c87af)) (q (w 0x213642688f30ffd 0x2eae1cc838d1355 0x2eac4e183871359 0x1d2408083569757) (w 0x4d41ff8a6a975b 0x234443f4baf8eb2 0x2e525d8c80110ff 0x1b743464b958202)))) (q (q (q (w 0x86c10889489767 0x2ede44787fe976b 0xa5dcc61b0ac5 0x159a3e8c7d10f9e) (w 0x2ef64ad8bbb8c3e 0x2004418c8d11061 0xc22787ce977f 0x29cc0de858e889f)) (q (w 0x1f3e2a3875f027a 0xccc5e0cb870b1d 0x2e125e1c75f027a 0x2edc0c04b858d92) (w 0x2edc2b34bc58ace 0x270c1d18990978f 0xe341c889928747 0x81c52b43a38746))) (q (q (w 0x1d7c1f8837294af 0x2f2e3c687b09793 0xdaa5e6c54716c1 0x258a1b5c3730e32) (w 0xccc1b84373826e 0x2e263af8b88979f 0x163a5e8c4650d1d 0x107c3dc4bd38e4a)) (q (w 0x2f5e07e818697ab 0x1f9e3f3885706e1 0x215e4018b0f06a9 0x2ec40c24b0f8e1a) (w 0x2f66198837a9763 0x133a5edc4650b01 0x191c4d44bdd88b2 0x6c40754bdf933a))))))) (q (q (q (q (q (q (w 0x1ee25f1c11117c3 0x187c5734be58832 0x3525f3c1050e92 0x179c3bc4be9810e) (w 0x2f063af8bc097d7 0x2d925f6c05b0961 0x15442d24b6587e2 0x2fc602d819897df)) (q (w 0x3025f2c79517c9 0x2dc42c74bf385ea 0x2e9a5fac75f06ea 0x9641af4ba78796) (w 0x2fa61958be897ef 0xf8e1f182b707d1 0x2e221f4cabd06a9 0x83c3e74b89870e))) (q (q (w 0x15442be47cf81f6 0x1f3e2da87ce97f3 0x2fd25fdc65d0b49 0x1c0a5fec3ff0292) (w 0x30a5ffc70909fe 0x2efc0c34c0185ea 0x1a6c38d87a89807 0x30163b3877a8e37)) (q (w 0x16fc23886510b15 0x163c390869a980f 0x10d418c8ba69813 0x303639c86909817) (w 0x301e60381bd02fd 0x159a607c31b0869 0x6ac5754c118c52 0x116450a4c138352)))) (q (q (q (w 0x1c0028172982b 0x306637b82bc982f 0x280a60dc2c90869 0x2a942b34c1d82d2) (w 0x2e9a610ca53183f 0xaf2611c3cf147e 0x5fa612c3c107a2 0x2b644b24bc7978e)) (q (w 0xdf2613c12d026e 0x2baa614c05500ae 0x1a7a372c6e30dca 0x1a0c3544c2b8e42) (w 0xdec1798286985b 0x163a617c73b164a 0x11c42d88a85154a 0xd7a618c5470eb6))) (q (q (w 0x30ce08d81a3004a 0x1c8c45788c10d3d 0x1024612489f913e 0xc6c6124c35886a) (w 0xc6c5d34c37986a 0x163c44f8bf49873 0x23d43ce489f8eb6 0x2fd646888be91eb)) (q (w 0x270261dc0831689 0x304a61ec9d7070a 0x2c442b54c3f815a 0x310630885808ad7) (w 0x1014621c2eb0869 0xbfa622c3cb174e 0x31142028319016e 0xde2622c3cb174e))))) (q (q (q (q (w 0x30ac2c74c4784fe 0x312e52f88da9893 0x10341bc4c4d8b16 0x2c842b34c4f8eda) (w 0x1ae435a8a1098a3 0x2c2e1768b0a9423 0x15f2629c63d03ed 0x1cc43da4c55823e)) (q (w 0x316622484b298af 0x1da434186e90d61 0x317639c835e98b7 0x29a62fc55118a9) (w 0x1f740014c618a1a 0x73404b8c128fbb 0x12ca609c1ff0392 0x310c1bc4c6380d2))) (q (q (w 0x10245d34c658812 0x11c444f4c67886a 0x31ae05a80d498d3 0xde258cc41d1631) (w 0x10743d88c6d85ee 0xdf2637c76d0f1a 0x31c619f837f05e6 0xdfa623c771188d)) (q (w 0x1eec4f54c738ee2 0x31de165835e98eb 0x5d6003800502e9 0x2fda63cc3bb0e79) (w 0xe4c4e14c7b8236 0xe2c4e94c7d93d2 0xdda63ecc7d074a 0x2c641bf4c7f85d6)))) (q (q (q (w 0x1db41bf4c818eda 0x2e42954c83881a 0xcfc6378b5a8a57 0x32165c287b098df) (w 0x22fe45f8ab914a5 0x249a55cc5bf1429 0xe444e94c878746 0x16c45294c899272)) (q (w 0x16cc2a38c109917 0x10246074c8d8e7e 0x323e1e983c3057a 0x32461e983c30579) (w 0x324e3a481051821 0x325615a82bb07cd 0x325e64882f11795 0x1a9a64cc7350f61))) (q (q (w 0x31fc21a4c9b8d06 0x151c6104c7f8812 0x298653084b09843 0x15f264ec31b1921) (w 0x11c42c44c9f804e 0x328e20583769943 0x26aa40bc871102d 0x274a652c9bd0726)) (q (w 0x3294653c39f070a 0x248c1d489bc994b 0xe7c1ce89389953 0x2c1a654cca91957) (w 0x1bc45c24b078ea2 0x29fa656c7b70f66 0x56c5624caf8d9e 0x5244ea4cb1867e)))))) (q (q (q (q (q (w 0x30e46334cb392e6 0x319e39886909873 0x10643d94cb58f42 0x1eda65bcb85057a) (w 0x273a3dac7b50e52 0x29ba3dbc96d0292 0x13c6004a6f8a52 0x2fce0278bf29803)) (q (w 0x1bea3ccc6c90f31 0x110c24b46fb8d8a 0x123e221848e892f 0x1242249c4430925) (w 0x11142ae44918886 0x119e22084668abb 0x2caa24ac4430929 0x1d945c04b2b8d8a))) (q (q (w 0x317e2ec8c5e9703 0x9b2366c6bb0d99 0x8ec137426d8476 0xcf611e833c84df) (w 0x11ea228c43908a1 0x1af4373447b8876 0x1a0635f86808dcf 0x922123c239048d)) (q (w 0xe1c52d42498472 0x2b4e3a18ad294b7 0x16a2582c16b1609 0x1d245d145a982da) (w 0x2f362d78bcc9747 0x293a526c75b1499 0x5245e44a4f8eb6 0x30463a28c109793)))) (q (q (q (w 0x2eba573c5af15cd 0xe1c5e14baf870e 0x2e7e3b88b9e9787 0x309a5bec2b916f9) (w 0x1cb46174c27827a 0x29ae1c38a6a985f 0x1b9238dc7550e35 0x8a462246e58d7a)) (q (w 0x2dae6388b6a988b 0xa536c23914d9 0x1f4c00147db8fb6 0xe3ec80028fa7) (w 0xaca021c7e90085 0x20e415947d9906e 0xace41e82b28fd3 0xcf241bc8470679))) (q (q (w 0x218c1d9433d9092 0x20e644384d68767 0x1a0226bc88909ad 0x22e4340483d916a) (w 0x21264598680908f 0x1c9a340c8b70d01 0x235c393486391aa 0x221e476878a8e4f)) (q (w 0x204a3c5c8eb0f15 0x23e41d9481391f2 0x218e47988628767 0x10a3f9c8d10fe5) (w 0x22bc401404391a2 0x205645788149007 0x1fd2408c8711021 0x239c43247f590e2))))) (q (q (q (q (w 0x1f6647387d890cb 0x1f4a40fc8e9103d 0x23a43f447d391d2 0x212647488488fd3) (w 0x20a2410c8d91041 0x236441e482991b2 0xe4668002907b 0x1fc2159c8cd0565)) (q (w 0x228c44547f19146 0x1f6e45187da90e3 0x21a241cc8a31071 0x21ac412486990d6) (w 0x20ae435882a904b 0x42270c4e10021 0x11040084445888a 0x10de21b80108883))) (q (q (w 0x42221c4430021 0x136c0084447888e 0x139e273801089b7 0x42435c9970021) (w 0x27d4008488993e2 0x228e4ed80109117 0x42457ca070021 0x27e400848b39416)) (q (w 0x22de4e38010916b 0x4245cc9fd0021 0x26c400848cd9256 0x464a6801091a3) (w 0x13aa007c00f09d5 0x3427540098012 0x13ae11f8846801b 0x2122340c23f0d01)))) (q (q (q (w 0x8fc41e4847847e 0x21265cf8376907b 0x325a46ac5af17cd 0x554451442d885a) (w 0xcd442a48d782be 0xd5412288d9866e 0x3c50148e786a2 0x23a651d8009001a)) (q (w 0x23ae0af81551405 0x23b61f8814906dd 0x9e4479c7710d59 0x24ae42f836e91f3) (w 0x1c2c3c8831f07bd 0xf924a6c6cf0f42 0xd7c34683410da6 0xf924cbc25118ba))) (q (q (w 0x26c639a879518ee 0xd7a4e3cafd06a9 0x2c024edc2510686 0x1ba438149f19632) (w 0x153c23987d493eb 0x294a4fcc58d0b16 0x2c2a4fec7510b66 0xa9c1528379082e)) (q (w 0x9e43b686e914e2 0x79461f81e8882f 0x2a02503c1e9015e 0x2e12505c33307d2) (w 0x1ec435486d304ea 0x1a0c3b486e913ea 0x1ba413c86a894e3 0x10d2585c76d0d06)))))))) (q (q (q (q (q (q (q (w 0x32442168b9f8822 0x2f9e2048434885b 0x33a61fc5c71441 0x2d5a64bc2ed05f2) (w 0x159265cc54b0a92 0x2ca41aa4cbb976e 0x2152594cb0d111e 0x1eca133c26104ce)) (q (w 0xc6415e48558f1a 0x4c43ea43218642 0x32f639985a68263 0x245265fc0f7030d) (w 0x1fea660ca3b0642 0xdba0a8c1510006 0x197442a4cc38676 0x1dac42a4cc58ed6))) (q (q (w 0x275c2098962998f 0x102c20689749993 0x4bc0c04cc99992 0x104c4b8412f81e6) (w 0x333632988e89997 0x1dac5e58cc70a4a 0x3346392836e999f 0x1a7a283c507014d)) (q (w 0x12042634cd384ca 0x335e23e8a5c99ab 0x23a2570c63115c1 0x1f6a66cc65b0caa) (w 0x3c4514cdb81de 0x22ca66ec009001a 0x337e5218009001a 0x27604e807f01ad)))) (q (q (q (w 0x4c2635c07518d5 0x1ac0c241318272 0x338e0b888b299c3 0x15ea672c13506dd) (w 0x196c2d14ce781da 0x2746358a0299d3 0x59c0b68a0298d7 0x30760b88c1c99d7)) (q (w 0x33b621e84390ac5 0x1f6618987d91081 0x210619c83f706d9 0x33be2a885d50b49) (w 0x2d6a678c41f10a9 0x32b2679c6c505ee 0x22ba67ac40d0796 0xdaa67bc17102d2))) (q (q (w 0x1c1a67cc2db05b2 0xfc34f4cfb8dd2 0x18407f818699fb 0x145e28b869a99ff) (w 0x34061e783cd12b5 0x1dda67ec03d19f9 0x20144724d038e2e 0x341e3bb81851a0b)) (q (w 0x107c3b5865d0f65 0x19744b94d098f1a 0xebc2004d0b9492 0x343e37487089a1b) (w 0x1a9a688c6e90f69 0x15fa689c6e90906 0x1ac2584d158aa2 0x346629784b09a2f))))) (q (q (q (q (w 0x61a68dc0310881 0x14d42594d1d80d6 0x348637487b89a3f 0x22ba691c77306fd) (w 0x2efc14b4d25824e 0x279c66e4d27830e 0x34a63e389ea99bb 0x342c55a4d2b8f96)) (q (w 0x246255aca4912e6 0x4d41b84d2d865a 0x15f4281863a9a5f 0x34ce00784429a63) (w 0x20fa69ac52d0999 0x1aa2181c3030612 0x33d2184c6ed04fe 0x3445a4cf58eda))) (q (q (w 0x22d6514800f0012 0x2cea514c22118d5 0x5c42d34c6b8226 0x131a69bc773090a) (w 0x11c474853d08a6 0x335c2d085a70ca6 0x114e24285510ed6 0x23a269cc5510b55)) (q (w 0x32b269dc6370c5e 0x21fc2594d3d880e 0x101c64244b39002 0x1ed2642c3230636) (w 0x9941494d3f8826 0x32143748bfe9a83 0x1bac4744d438dd2 0x351e296867c9a8b)))) (q (q (q (w 0x352629c853d11d1 0x331c5a982fb196d 0x2efc1494d4b87b2 0x230e42f88c29a9b) (w 0xdaa6a7c4211959 0x22126a8c18514ce 0x337a320c64b0c82 0x19f2325ca43001e)) (q (w 0x200c0be48ab9156 0x5bc562417d90ba 0x2efe5df818499bf 0x14843dc4d53852a) (w 0x302c17d8ba69aab 0xaf2622c229188a 0xd7a6abc3230636 0x12146994d598e6a))) (q (q (w 0x1d746694d3388fa 0x357608984429ab7 0xa126afc457099d 0x358635686a705ee) (w 0x358e26680270989 0x1e626b2c1130af9 0x15642224d678c0e 0x35ae37887b09ad3)) (q (w 0x35b636a86311505 0x35be37884210f61 0x2d6a6a6c25d1a99 0x4d44b54c7198e2) (w 0x347e0338d1e9ae3 0x145a6b9c0fb1821 0x173c50a451788da 0xfc41b74d758ba2)))))) (q (q (q (q (q (w 0x9a41b64d77826a 0xdc26bcc75d07de 0x1f44514d7b84d6 0x23243734d7d80e6) (w 0x35fe32985a09193 0xdaa689c76b1a25 0x30826c0c13507e2 0x14842494d838e82)) (q (w 0x1d942ef877c9b0b 0x362645688e29b0f 0xdda6c5c5e10f01 0x30a6c6c25d025a) (w 0x125a293c527009a 0x1db45e54d8f8a3e 0x364e3b6842c9b23 0x36563b486e91909))) (q (q (w 0xd626cbc6d10e15 0x1f044d44d998fca 0x366a6cec9a51b37 0x58c2d24d9b8eda) (w 0x36863e389a69b3f 0x2f2c6d1c6f11921 0x366c6d3c40d1b4b 0x1f043e389a9134e)) (q (w 0x9f41bb4d9b9346 0x264c6cd89909b53 0x26946d5c39b0712 0x1a941434dad8f02) (w 0x269a6d7c05705ee 0x1f044d24db18f7a 0x58c59285a69b67 0x36d658d89a8964b)))) (q (q (q (w 0x26a6dbc7650ef9 0x1e42224b6996d2 0x26943e28db49b73 0x36ee3e589a49b6b) (w 0x16946dec51f0925 0x37060ac81a09b7f 0x36d26e1c7170acd 0xf3c4d34db58f96)) (q (w 0x1e044d287c71b8b 0x37260a489fc9b8f 0x372e4cc86b3133d 0x263c6da8dc71325) (w 0x1f1c4d24dad9b5a 0x371e62e868e9b6b 0x1f2c3e38dc51325 0x29be53787b89b9b))) (q (q (w 0x36b42f38dcd1349 0x3746395868e9b9f 0x369a6e9c88f16e9 0x36ac4c74dd58eda) (w 0x36b42f389a51b9e 0x373e2a9857e9b57 0x29ba6cdcd9b1349 0xc8c2b64a6f8e6a)) (q (w 0x2f7c3248d3d12be 0x375e4ce89a30c7a 0x366a615cc2b1499 0x2e9c4c74d9b980a) (w 0x34f41c482b51bb3 0x268c2ef876b134a 0x376e6cd89911b5a 0x15b41c4831b1bb1))))) (q (q (q (q (w 0x19243b0895f134a 0x268c6ed899d1bae 0x375e31e8d9b1322 0x376636982550d19) (w 0x26a45ef85df1b65 0x34a5efcdad1bae 0x136428d8007014e 0x7c430686610386)) (q (w 0xc6420280b703ee 0x36c61e78db08cc3 0x101c4d18d570869 0xf2c1df8db11352) (w 0x5246104db19346 0x250c4af81051b67 0x1d7c19183d10ada 0x2a945ba4dd78e92))) (q (q (w 0xf044cf8943149a 0x101c21a8d571b2a 0x151c4d1861d1bae 0x375c21689a69baf) (w 0x19f2216c9a30ec2 0x198448385350426 0x4b40a488a712be 0x4145ba8c21111e)) (q (w 0xf0c1ea89430c3e 0x1ef44d383d31922 0x151c3a4842d1352 0x17944ce899b0ebe) (w 0x263c1c489a50bbe 0x36b42d689a31b62 0x366c4c88dab1332 0x414610442d97be)))) (q (q (q (w 0x1d246d8c61f0cc3 0x17944ce899b0292 0x16b41c489a50bbe 0x2f7c6cd89911b5a) (w 0x89c4af822d1286 0x376e0a48c8a9baf 0x177c2f2899d1336 0x26726eecdcd134a)) (q (w 0x1d4c3af89a50bbe 0x229452f8ddc9bbf 0xf3c4d386230cfa 0x257c29a8dd7131e) (w 0x8c41138943120e 0x16b421681fb045a 0x377c5ef8dab1332 0x10b66d68d9b1322))) (q (q (w 0x26a2483c5fd1349 0x2ddc4cf4bdf8f8a 0x1dec3b08bde9b37 0x36b42af85e917bf) (w 0x160c21689931b56 0x266c2f28dba9b57 0x10b44c98dad1b56 0x1dcc0b18c709b57)) (q (w 0x26941cd8a4b131e 0x268c6d5899d0bbe 0x268e21689931b5a 0x1632525c6830d19) (w 0x1a0c3454c7194be 0x268c3e489a69b57 0x31b2216c42d1326 0x49c5fb49a385f6))))))) (q (q (q (q (q (q (w 0x36b62a885a698db 0x26926ddc75b14a5 0x109c1d383a3180a 0x26926ebc42d1242) (w 0x37363b68dcd0ef6 0xe844d2876d0ef5 0x37342168921131e 0x377629687069b9b)) (q (w 0x241a6efc4710b15 0x24846e68991072a 0x14c1434907885a 0x378612e83769b9b) (w 0xf061e083211725 0x1f726cec9071b39 0x135c4fc81330276 0x2a5c3bd49f9910a))) (q (q (w 0x2aec34f4de38d9e 0x37963bd8d9c9577 0xe1c6f3c3cf131d 0x269c6f287671322) (w 0x264c21689210f7a 0x367448389a91bae 0x241e2a88578885b 0x1dfa6cec7571841)) (q (w 0x1d8442a4dd78bb6 0x1ecc4d18b849bcb 0x2fda6f4cb190f6a 0xa406741218242) (w 0x297c45d8c089bd7 0x37b643d84b09813 0x17d62fa85fb0acd 0x236a2fdc13d0b1d)))) (q (q (q (w 0x1a0c39e4def94ca 0x15e4017857a9be3 0x171c65d81809be7 0x32ee07d82110c3e) (w 0x2d126fac7bf1411 0xc9c4874b458102 0x243e02d8067054e 0x33b630e874519d9)) (q (w 0x6026fbc0f90301 0x15926fcc38d0436 0x17ea6fdc0fb0c3e 0x1d7c21e843b0b6a) (w 0x37fe58883549bfb 0x7da700c6f10f69 0x1602701c7b505fa 0x3482702c12308b6))) (q (q (w 0x11fc3534d218ed2 0x38263b486f51c0f 0x382e3b486e90f5d 0x10de0078009086d) (w 0x2812706c10506a9 0x1dbc2d34e0f8f8e 0x384e167825a9c23 0x2b6a70ac3290ad9)) (q (w 0x10ec6694adb8ede 0x12246b04cd3887e 0x1bbc32f87b49c2f 0x24ae49588a09c33) (w 0x27dc4468a5f1799 0x10ec2d685df0ac6 0x35ba70dc439087a 0x147c2d34e1d8f1a))))) (q (q (q (q (w 0x175c2d24e1f8b4a 0x212c1aa4e218eca 0x147c3334e2391a6 0xe1c1b74e258b4e) (w 0x38a619981351c4f 0x89611280870331 0x1d24082856b06a9 0x37ea2b5c439087a)) (q (w 0x1f3c4a54dfb8b8e 0x1f9452d89af07b6 0xe3421d8dfd1142 0x15ae30f856a8f9f) (w 0x37f62bd85030af9 0x15ea715c32b054d 0x122452e4d319a62 0x1d7435b8cd29c5b))) (q (q (w 0x38be37787b499a7 0x10d2718c53d099d 0xffc7144e3387d6 0x168402a85a49c6b) (w 0x122e24585a29c6f 0x1dea71cc749135d 0x175c71b4e3b8eca 0x33b271ec7650aa2)) (q (w 0x14c2d34e3f8b86 0x1d2408085689c83 0xd7a721c439087a 0x19c0c24e4584a2) (w 0x10ec2dd85fa9c8f 0xa9a724c75f087a 0x17545704e4b80ee 0x4645844ae18aa2)))) (q (q (q (w 0x393e29c84ce9c9b 0x1dda725c3291c95 0x1dc0cc4e518d72 0x39563958b489ca7) (w 0x352a72bc4870995 0x1ccc71b4d4b8ed6 0xccc4314e598e52 0x39760768b3a9cb7)) (q (w 0x1c2a72fc33306a9 0x398e3678e618652 0x15ea732c5550889 0x3421b4e678aaa) (w 0xa841798434886f 0x27fc21b4e69862e 0x39ae1768706886f 0x1dda245c1610915))) (q (q (w 0x2cea736c7410b66 0x37fc2b44e6f8aaa 0x146c28e87b49ce3 0x39d622c84c49ce7) (w 0x13fc2bc87330f41 0x155c71b4e7789f6 0x375e3b28dd69cf3 0x24a46768aa51c91)) (q (w 0x156456d4aa593e6 0x179c2f08aa495b7 0x375c4fb89c50b5a 0x33b63968b3a954b) (w 0x2a965528b1b1be9 0x178449487cf13e5 0x2a9450287810bce 0x1f3e6eb89f7138a)))))) (q (q (q (q (q (w 0x2a962fe87bd1411 0x27cc72183cf135d 0x2a9450287810bc2 0x39242dd889b111e) (w 0x27646eb89f7138a 0x179c3c047cf8f9e 0x1f3e3e78929154b 0x1a3470d82511c71)) (q (w 0x26546f186cf0c22 0x2fd471f8cd3140a 0x2d8444d889d111e 0x1d843b18a0913f6) (w 0x27dc4f9877b0e56 0x1e042d685df0bca 0x27bc4e2843d0876 0x17ac3c045df8f9e))) (q (q (w 0xd7a70dc55f1beb 0x15de128868f0aee 0x1dec395872f0f02 0x10d40fd8a549c73) (w 0x1f144ec8329121e 0x1dec3b08a090c8e 0x10ec21e8bc304ba 0x217c199836f07d6)) (q (w 0x38e44d783871142 0x39242c18e1b13e6 0x1d7c3e789ef0b9e 0x177c49489c5027a) (w 0x2f0e05080d6921f 0x2ddc4fd4e1b8a7e 0x2fd4487899519a6 0x24a44e28e49113a)))) (q (q (q (w 0x177e3e789ef0bbe 0x177e2ef8e3b13ed 0x1c0a3e7c5390e11 0x39d2487c70b0a3a) (w 0x1c0a494c47d0a72 0x39cc38349ef8de6 0x324418d841113ef 0x10dc37789ff0f3e)) (q (w 0x2824502862b0c62 0x1f2c3e087c713b2 0x15aa21bc5df1402 0x252c4d783330712) (w 0x276450283d5079e 0x28044e287cb0f8e 0x10de21b89f30bbe 0x15ae2ef8e0f1401))) (q (q (w 0x28043e08aad1411 0x10de2b584370bbe 0x15ae08f85d915fd 0x16922efc459120d) (w 0x1cdc34549078aae 0x28246d38a049297 0x1f2c3e087c713b2 0x1a2a4e2c43713fe)) (q (w 0x1cdc4f9c68f1c26 0x27143b68a0893f7 0x39ba4e2c4370f82 0x1e40d049ff821e) (w 0x1ddc625858e95ff 0x334e3a8843d0876 0x1eca6d3c7730701 0x383e20f8ac50e6a))))) (q (q (q (q (w 0x27145008c05086d 0x384e2068376938b 0x67a71cc27906f9 0x2c9271fc027005e) (w 0x2c963b980490096 0x2fba721c4dd0ccd 0xcfc1af4bef8ee6 0x944086835e9c93)) (q (w 0x39ee04681a09ceb 0xe025eac76d17a9 0x392273ec76d083e 0x1a0c6894e7f84a2) (w 0x29ce0808a729d03 0x32763678c9d0e05 0x222a741ca7d06e1 0x287c0068009001e))) (q (q (w 0x16942468d689117 0x2f3250fc76f0b46 0xc5418e4d6988ee 0x1bb418b8702863b) (w 0xc5c1534e8596ce 0x1dc41bc4e8784ea 0x3a2e3b18bea9d13 0x2db2746c7690d4d)) (q (w 0xc412d4b6d8ee2 0x321c0768e449d1f 0x19c0c2817f1756 0x8644e1813d02ee) (w 0x3a461ed89489c8b 0x1a6c34f82e504d9 0x3a4e34188f884db 0x3a56389870d06dd)))) (q (q (q (w 0x3a5e07a81070fb9 0x24006800f1199 0x44c3ef4937926e 0x2c646c84e998aaa) (w 0xe843a187769b23 0x1d7c53e836e9d37 0x3a7652f8a65027a 0x1e8416983b50579)) (q (w 0x3a860fe8df69d3f 0xddc026815b017d 0x23641aa4bf397e6 0x1dac2ab8d7e91b3) (w 0x67404485e89aff 0x1b7c3484ea38332 0xdc4020858e8dbf 0x239446d885f14be))) (q (q (w 0x2dbc6454ea58296 0x1d7c540814910ba 0x1c9c5b78a529917 0x151c2d787570c8e) (w 0x1dda393c23f047a 0x162a753c1811a0a 0x11c452b4ea988d2 0x1ef44c64eab80d6)) (q (w 0x1d6c238869e9d5b 0x169a757c23f0476 0x261c6374eb182c6 0x341668281869d67) (w 0x30b275ac409162d 0x1f1c4c54c2d84fe 0x1f04759898c9d6f 0x61a759cc051312))))))))) (q (q (q (q (q (q (q (q (w 0x3acc75b4eb980ca 0x2622759cc051312 0x1f1c4c44ebb8f96 0x216c5fa869c9d7b) (w 0x3b0639d835e9d7f 0xdc2761cdef06e1 0x9445d44ec5827a 0x3b263bd8ec78e56)) (q (w 0x260409e85e5123d 0x23045b78bcd0b16 0x16b435b84711d5e 0x2e1c52948c18c8e) (w 0x247c4c08391027a 0x23044bf85e70bc2 0x26344c189850c8e 0x1d2c3b087650ec6))) (q (q (w 0x8ec3c0877b0b5a 0x33b43bc48c1847a 0x3acc460897a99db 0x2cea757cec912ee) (w 0x25f2765c5510baa 0x3abc4c487cb079e 0x3b363b48bca9d5f 0x1d2c3bd4ecf8dd2)) (q (w 0x3b4e28284669da3 0x8f43a2854710c5 0x4f4393423f847e 0x263448f87450f0a) (w 0x362c3b085e71302 0x3acc4bd877b0f02 0x38ec4c18eaf1316 0x5dc2bb85ea8e4f)))) (q (q (q (w 0x1cac3c08e3b0e4e 0x23044bb877b0e5e 0x2dea2bbceb312f6 0x17944c0823f1136) (w 0x191c2388577123e 0x1d8c4c689850f0a 0x25ec3bd87810ec2 0x3b44757898b1d66)) (q (w 0x260c393897f0b6e 0x18745bf423f9c76 0x26247578eb68aef 0x1554635423f847e) (w 0x1e1610681868e4f 0xf2c5d38407181d 0x25de2f18b3a9183 0x2cba5bdc5e50f01))) (q (q (w 0x57c7294b7f881a 0x31ae22c857e981f 0x1f3a729c7611d59 0x94c15447cf8dde) (w 0x8ec1c38ec49d5b 0x3abe11f8979047a 0x394e75e8e530ef5 0x16cc759c3890eed)) (q (w 0x3af61a283789d6f 0x8e45d18abd1d5d 0x323a55ec23f12f2 0x25f41c4897b130e) (w 0x3abe11f89790736 0x2dd4762c3d51281 0x3b564c5823f12f2 0x394c76a87cb12f9))))) (q (q (q (q (w 0x17a276ac5470b66 0x3b5e0ce8199011a 0xd4a76aced51311 0x25e43a48239047a) (w 0x4141ac4ed9847e 0x25f448f822d1282 0x3b641cd83a11d5e 0x25e43a48239047a)) (q (w 0x3b5444b87e5047e 0x8e6729898b1312 0x25fc23888d51d89 0x1d8c4c689850bce) (w 0x25e43bd87810ec2 0x394c4c58239047e 0x263211ecabd123e 0x8f44be87c50bfa))) (q (q (w 0x30144bd423d8472 0x2e2211cc239047a 0x25fc48f864708e2 0x17944bd898d130a) (w 0x1d843b185ad0bc2 0x8ec3bd87810ece 0x8e44c0823f12f2 0x327211dcebb0473)) (q (w 0x261c3e0898d1b46 0x394c4c5823b12fa 0x218a11cc2391312 0x1dc4616423b8f0e) (w 0x1d447688988847b 0x38ec4c142398472 0x55c56d423f8472 0x1c2c28e86fa923f)))) (q (q (q (w 0xc423349418e06 0x25ee1f5885492f3 0x324420386f11795 0x260c3b5898707a6) (w 0x1f2c4c6897d0472 0x262c11f89890f82 0x8fe08e8d308473 0x212a11cce530471)) (q (w 0x10fc340497d8fce 0x20f621f883c8d03 0x211a275c43f09d5 0x7bc293443f887e) (w 0x149e2a88e2083df 0x27fa2efc5d50bbd 0x177448f48478bc6 0x25fe1c68d80923f))) (q (q (w 0x39da4c0c7511cd9 0x1754494498389fa 0x26163158a789253 0x26c2476c75f11d9) (w 0xe346bb49878f1a 0x262e2e78d1e9313 0x29ca2fdc75f0bf5 0x1d24594498d870e)) (q (w 0x27fe3b48d429363 0x360a229c5d508a5 0x1d6c6044a738ea2 0x2af63af8ea494f3) (w 0x3a0a56dc76d1bd1 0x138c3344b298ebe 0x1cac35746658cca 0xe9421646698d56)))))) (q (q (q (q (q (w 0x1aae1a18e74874b 0x29ca357c4df13fd 0x1ec50149ff8b66 0x186c26b4a73934a) (w 0x3dc66d4c098c26 0x28446e540f78472 0xe844d888dc9423 0xe844e349b19d36)) (q (w 0x113a4e3c7431d36 0xc94385444f8472 0x2c441a843258dae 0x30b63d086110ace) (w 0x1d841ec8e1d196d 0x191c32489ed12ca 0xdc264ec9e70c7a 0x9444c98c8704ca))) (q (q (w 0x1b3c6d5869313c6 0x30842b287130892 0x226c44788a110be 0x1d7c493813d14a6) (w 0x187c7484cdb9386 0x16b42f38c9d19b6 0x2a6c2ed89e1180a 0x231a66dc7750932)) (q (w 0x1bb45ad487190e2 0x297c594825d0cd2 0x278c23487fd14ca 0x1ac3f08a55030a) (w 0x32741ed8bb513ce 0x2e044f0813d0b76 0x2ca2463cc051386 0x602594ca6514be)))) (q (q (q (w 0x99459487fd1cba 0x1de4396876313c6 0x321c46389dd1536 0x2ed42af87751326) (w 0x4f42dd8c9d07b6 0x270c4938b8113c2 0x44c4ed48c7980a 0xcac4078d7d1a3f)) (q (w 0x22844028e45121a 0x27744f184710b16 0x1dec6c5872f0ec6 0x32742dd813d118e) (w 0x30144e18b8113c2 0x6f42fd48c7924e 0x20145da81809a87 0x4f44a480fb1142))) (q (q (w 0x32746dd4bb58b6a 0x3b2464383db176a 0x16d460289c3027a 0x2ed649388c713be) (w 0x1d8c3bc8cdb0bd5 0x3ec2c18bb513c6 0xf6c4a488c713be 0x38ec4f048c7924e)) (q (w 0x140c4bc48c7918e 0x378c345868d12f3 0x321e2f38bb58d9e 0x1dec3c0872b0bca) (w 0x33c2463c8c7193b 0x6f45294cdb8eda 0x4f461841bd8302 0xb6c5ac869c99e3))))) (q (q (q (q (w 0x1d6c51942df85be 0x4f40c14b598ea2 0x35f63c68d209aef 0x27545248cb112e5) (w 0xa926c0c9bf1276 0x22ca6c1c07704ee 0x4aa6d1c16102ae 0x2d5a6e5c00b000a)) (q (w 0x36ec2c4813308ee 0x11c42c74b578472 0x49c6ae4de98eb6 0x1dac2ab85aa9abb) (w 0x135c30b85629c43 0x185e11c87dd089e 0xcee0a1833b06e1 0x8e43e887f70211))) (q (q (w 0x1fde16082488213 0x27f64fe8c4b1301 0x93c625cc5d17a1 0x18ec2bf4c5d823e) (w 0x391626d84e70882 0x394e3268649145d 0x394c4b5864712e9 0x1d343a989d69ca7)) (q (w 0x39b63e08a489cbb 0x39d661187c71475 0x14c14f8315063a 0x9441af873b1c8a) (w 0x317408f81910d56 0xf341df83cf0bca 0x9cc73a8ba69cef 0x1dc0cc8433053e)))) (q (q (q (w 0x9441af873b1c8a 0x179462e811f0d56 0x39d673b83cd079e 0xbf4379848f00b1) (w 0x1d443a989cc80b3 0x274c3af8a2a891f 0x22642c5448f891e 0x39de139829e9133)) (q (w 0x9c4741c18f06ed 0x39dc15e4ea58812 0x39142748077063a 0xd7c39d83431a62) (w 0xf3c1df83cd04a2 0x39d462e811f0796 0x2414109893e98bb 0x80410489029c8b))) (q (q (w 0x1b1460c4e459c8a 0x283a60cc7690d62 0x168a73ac5b90b9a 0xdaa73bc0470096) (w 0x11ea757c3ff0292 0x1cdc2bf4ebb90f2 0x304e11c8c129d8b 0x239a372c2390dc9)) (q (w 0x8e413348e78472 0x1f4611c87d084cf 0x1f4a001c2390005 0x8e465c47d38472) (w 0x1f7611c87dc9973 0x1f6a3eac2390fa9 0x8e441f47db8472 0x281e11c8a06907f))))))) (q (q (q (q (q (q (w 0x1fa241dc2391075 0x8e415947e98472 0x54611c81508567 0xc0a575c23915d5) (w 0x8e43ec43038472 0x4c611c81308fb3 0x23624fcc23913f1 0x8e474b48d98472)) (q (w 0x3a5e30186628473 0x3b46180852d0e15 0x3b5649c85d91455 0x3b542eb85e51261) (w 0x1dc13b82a69dab 0x42c08a8a029db3 0x3b6e30186668217 0x3b7650b8535122d))) (q (q (w 0x3b7e2b4823909ad 0x1bc3f5c7d10fd5 0x1dec3b089d680df 0x28da771cc051dc3) (w 0x6f2772c7610ec6 0x3ec773c75f027a 0x1b5429e87009dd3 0x3bb63ee84d69dd7)) (q (w 0x3bbe31b862f126d 0x1a72728c39f1ca1 0x217c45d83710e46 0x1dda778c8e511b6) (w 0x1b3c3854ef39bde 0x3ace3a98eb29deb 0x3bde15380250541 0x288277ccca90859)))) (q (q (q (w 0x28da2e4c5d30b92 0x19a277dc74d0e9e 0x58c1bd4efd9742 0x2fba77fc73b0e5a) (w 0x16d45294bef82c6 0x3c0e12b86929e03 0x11c4239823909d5 0x5363e9814c9e0b)) (q (w 0x3c1e10281370379 0xaee15a82bb07bd 0x1dbc13d848d0d59 0x3c2e06d81089e13) (w 0x3c36322863f1109 0xddc4f8827116e5 0x3c3e58c87b896e7 0x3832052c2d50149))) (q (q (w 0x112c7764e0d8e92 0x38e63b88e389e23 0x116c08e85e30b01 0xe1c09e836e9e27) (w 0x28fa78ac3330ebe 0x20f44424a3f8f8e 0x3c5e0b1837c907b 0x68a78cc149113d)) (q (w 0x30c278dc1a101c2 0x9945b14f1d8c22 0x1b141968b5e9e3f 0x139636184e509be) (w 0x2d7e132813506d5 0x1b1c36184590d15 0x1e0425e84e49e43 0x1b0c362868b0e02))))) (q (q (q (q (w 0x1e8451f4f238d8e 0x137c36186c90c72 0x139479083cd09d2 0xae4345868d1d1e) (w 0x3c8c51d86c70d86 0x137e10181848573 0x60a272c4490ac9 0x99414a44e9900a)) (q (w 0x37341bd46c78726 0xca415c46c986f2 0x28fe07c83508573 0x2ca26e6c7690f61) (w 0x4f42c54f21827a 0x3aee3ee8eba9e47 0x3c963468e8f0d15 0x672793c1430b19))) (q (q (w 0x43c0cf4f29821e 0x58c0d04f2b82ae 0x4f466885fa9e5b 0x236c52f88e510be) (w 0xae43e589e699a3 0x3cbc2fe8a3a9e5f 0xae43e289e69477 0x133215cca3b1486)) (q (w 0xcdc13349e78112 0x17744f34a3b866a 0x290e122829693cf 0x1b2615c4711855) (w 0x52c624406d8fd6 0x5243f047eb88f2 0x3cbe0b183769893 0x30aa720c0571c81)))) (q (q (q (w 0x124a615ca5f1176 0x1b143814f3180ae 0xa8215cc2b90d86 0x9041a846c38482) (w 0x3cce08c819c8d8b 0x310279ac0710341 0x3cde0768c418892 0x20ea79cc0510925)) (q (w 0x191c7914f3b8262 0x3cf643a84509e47 0x15541a3816517c5 0x26c608089b097c7) (w 0x3cfe099813b0fb9 0x10d27a0c76b0f61 0x48c5ed4f438816 0x3d1603484b097b7))) (q (q (w 0x1faa7a3c14b0fa9 0x4740cf4f4984d6 0x2d8c14683529e97 0x3cce1168f32851b) (w 0x1f527a6c05103e5 0x4ec0c14f4f820e 0x10414a4f5180ba 0x3d5623d80391ea7)) (q (w 0x27f42c4803f1e15 0x297c2d985470ea2 0x3c2e4e2898111b6 0x1b04158883711a5) (w 0x163c02e8f528563 0xac241bcf3f0fba 0x34044f542b18d7e 0x3a461e78e909ea7)))))) (q (q (q (q (q (w 0x25744a38c831291 0xa5c16c826e9eaf 0x3cfc6044f598526 0x1d4433686451d4e) (w 0x151c2d987410ace 0x3d6e4c088dd111e 0x163c020c0410525 0x35f27aec13b00ba)) (q (w 0x1f044f64d7d8826 0xa4c12e8e7d1ebf 0x11c422780190042 0x4cc09688e5106a) (w 0x1d442c4843b0276 0x15a427a88db14be 0x151c2d987410ace 0x270c4c088dd111e))) (q (q (w 0x27f409b8965027a 0xab419e4e7d8752 0x17dc7ac88d30492 0x11ac4fc88271046) (w 0x1f4c3ed84eb00d6 0x4cc09e8f3f089e 0x297c2c4843b0276 0x974356433d89ea)) (q (w 0xcf400c80210526 0x11a44f187710d06 0x279452f85470b12 0x39f22fbc13d1386) (w 0x17dc09e89c3067e 0x223c2a385670ad2 0x239441a89fd11ba 0xd341d4898111b6)))) (q (q (q (w 0x17de3a087510b66 0x8467f8429052d 0x11c422784298032 0xac419e4e7d8876) (w 0x4ec099813d0006 0xcf652f85890876 0xcf273ec4f51cf9 0x15a42fb8e7d0852)) (q (w 0x20141a687410ace 0x237444788e5106a 0x151c3a885b30b12 0x4cc4c088db14be) (w 0x10a61d489fd0276 0x113c2fbc4ef0cf9 0x17dc2b14e7d8ac6 0x11c423b86170c4a))) (q (q (w 0x22b446e888f0e82 0x16cc2c4843b11c6 0x236c52f85470ea2 0xa54155826e8c2f) (w 0xaae7ac87f70492 0xac4748861713d5 0x208c15587410006 0x10ec3e988270fb6)) (q (w 0x151c3a885b30b12 0x239441a88db14be 0x5ec3e5834d1302 0x10a407d80ff02f2) (w 0x27f409d8133027a 0x11c422744298752 0x10ec09d8133067a 0xcf627a8a5f0b12))))) (q (q (q (q (w 0x3d4c3dd83cd1ead 0x25ca312c4270c2f 0x18927abc9d51946 0xa4c12e8f57191a) (w 0xf3c19e80190042 0xd343a085670ad2 0x237444788e5106a 0x27f409b813d025a)) (q (w 0x236c2a387510b66 0x185a312c3a91302 0x109c31280fb079e 0x27f4096813d0852) (w 0x144426b44298752 0xc22782b11a2e 0x4cc09e84391e7e 0x19b467f42b18b0e))) (q (q (w 0x17d47a884f50562 0x236c47188810ad2 0x23944028751069a 0x151c2d987410ace) (w 0xea44c088dd111e 0x19b475342b18852 0x1d443a085670562 0x237444785b30a8e)) (q (w 0xac621483a91302 0x27b2288c7d51e19 0x34ac4e1896519b6 0x10a431e86470f96) (w 0x3d4a30bc137027a 0x189621387c7079e 0x185e15880fb0c2e 0x20dc3ee87f71eb9)))) (q (q (q (w 0x19ac2144825904a 0x25241ed89ea906f 0xf6c3c6895c991b 0x1e2c4694f5194ee) (w 0x209c41182aa8f17 0x6127a9c7d30fb6 0x16c2654f578ce6 0x1b1c3fb82929ebb)) (q (w 0x1f6c75d882304ca 0x27747ae8f569ec3 0x20144f284d70896 0x20942c7851308d2) (w 0x3fc079861719a6 0x20d446d8a5f0562 0x11243a8834d11ca 0x237444788370ac6))) (q (q (w 0x1d042a383a91302 0x17b4214863f0b66 0x5dc2af87750b06 0x1fdc14a40f38f96) (w 0x189407944298526 0x113a079c2b101f6 0x61a158c019093e 0x4cc09d82b10436)) (q (w 0x26543a889fd0b12 0x236c52f88e5100a 0x1d042b3856909ea 0x237444785470b66) (w 0x185e079842d1302 0x144c00c849f10e5 0x61a289c58f0306 0x20147ad866d0032)))))))) (q (q (q (q (q (q (q (w 0x151c2b4856711ca 0x16cc4c088dd111e 0x265430b86258e82 0x185e079842d1342) (w 0x13d478085f50a25 0x144e2a385670ad2 0xf344a18c111b89 0x16cc2a386171326)) (q (w 0x10b44c088dd111e 0x1f2c4c9461781e6 0x185c07d8943079a 0xf4465640f381e6) (w 0x239441a833c8c2f 0x15a44fe88db0ea2 0x151c2d987410ace 0xcf64c088dd111e))) (q (q (w 0x159c19e867719fd 0x223c47288050e82 0x26042a385b311ba 0x11dc6048e7c867b) (w 0x209c41182ab08e2 0x5ec79f87d30fb6 0x26ec19e80ff02f2 0x223c47288350e82)) (q (w 0x4f447188ad11ba 0x10ec4fe813b0266 0x151c3a885b30b12 0x3fe4c088db14be) (w 0x3cfc227846b09ad 0x5e621d813b0266 0x5ee1588677030d 0x4042b385690c36)))) (q (q (q (w 0x4cc09d843b01fe 0x1d443a089fd0b12 0x239440285b30a8e 0x236c52f88dd111e) (w 0x1f1c4df40ff9302 0x1f2c4d683d50557 0x26bc4dd8625172a 0x1dd40bb8ef901fe)) (q (w 0xcc4562433d81e6 0x3a9c46989d1025a 0x1afc4b78a41131a 0x159c312866d0d82) (w 0x191c19e89c50202 0x1d443a080ff0c92 0x201446d85b30a8e 0x260446e888f11ca))) (q (q (w 0x1dd40bb80f31df2 0x4cc09d817a81ff 0x13d431289fd0b12 0x268408085670ad2) (w 0x297c07f898f132a 0x237446d8805111e 0x3cc77c898111ca 0x1d443a0877502ee)) (q (w 0x3202079c5b30a8e 0x1e4457417b8572 0x26fc55689c0867b 0x113c01082928cdb) (w 0x1fde158847104ca 0x2096226846b1dd9 0x98623b826115d5 0x28d241bcc8d1359))))) (q (q (q (q (w 0x1f2c41b496f98b6 0x24ea41bc61f0c3a 0xdea4cac923079e 0x187468049a1881a) (w 0xf544a249af8c3e 0x26bc67fc9bf19a7 0x159c30f861d106e 0x1d044c088dd111e)) (q (w 0x27b241bc5b30a8e 0x31f44d7c9eb18de 0x320c4ea4dc58572 0xa0c3564e7d9492) (w 0x32366808c8c9eaf 0xe947adc61f0c3a 0x102415e4f5d906e 0x3d8e15c837b0806))) (q (q (w 0x3d7467fccff1359 0x20dc1d2861d0c3e 0x37141e78e7c9ebb 0x32946ea89c09b8b) (w 0x4b46e289ad137e 0x3d744ff87c70f82 0x1dd441b83a50726 0x189c77643a58572)) (q (w 0x234a081c1030c32 0x2ab230cc6c10d7e 0x1f0c63a46278c22 0xc16182883a8f87) (w 0x3d4a41bc24306a1 0x32c0364c75803e 0xccc1218a6c8197 0x3d4e3ee84ea9b8b)))) (q (q (q (w 0x20ec13088291eb1 0x34044df42618526 0x1ba43418e8c9053 0x3d963b689a09ebb) (w 0x20f623584711079 0x11ac41e88390f15 0x20e63b683808f17 0x3d9e4a383d51385)) (q (w 0x2c626c8c2b91b21 0x3da641c8b198572 0x2552182c30b0609 0x1b3c348868316ce) (w 0x1b3c349430b8572 0x3db60368f589ed7 0x31d6238849f18e9 0xb8e17082e303cd))) (q (q (w 0xa4416e82db03cd 0xb6e40b883505c6 0x32e4e280cb0529 0x11c426b882b04dd) (w 0x13d422742dd88d6 0x1a42171c5670ad2 0x9145694f6f8f3e 0xb9c0594f71820e)) (q (w 0xb9e53b8a488167 0x3dce2348f6b12dd 0xd9c2b186190205 0x40e14b8291093e) (w 0xdb47bac3af11a5 0xdb41d681ca9eef 0x1b406483050672 0x13dc75d8f6104ca)))))) (q (q (q (q (q (w 0xe4c2b0844f09a2 0x1e2a7bcc9c50faa 0x209416e8337055e 0x2682157c44b0a8e) (w 0x28c44e883310ed2 0xabc520861913ca 0x2092157c9c50a8e 0xabc19981430c32)) (q (w 0xfc09689c50a8e 0x2ab44f542af8896 0x674185893a85bb 0x1e2441d830b85ae) (w 0xd3c0fd87d511a6 0x19f407680db1e0a 0xabc26a86130ace 0xa5414b82410486))) (q (q (w 0x1124226849f0936 0x20d409689c50e82 0x2dd447188ad11ca 0x162401f88dd111e) (w 0x29344fe87510b66 0xe7c4c088db14be 0x160c24c85e90a8e 0xabe3e5855f0eea)) (q (w 0x255c4f283d51479 0x15a411c8c0909ab 0x1d043e582af0ac6 0x23744478b75138a) (w 0x162423589fd007e 0xe7c4c088db14be 0xabe2a387510b66 0x20944abc33706a9)))) (q (q (q (w 0x1da44d089d09ef7 0x279451883310666 0x15a27beca410c32 0x186c60482391ef6) (w 0x3dfe23585470c26 0x90c104830b0625 0x4b47ac814d0482 0x1f4c421882701da)) (q (w 0xc2e0fd89c501b6 0x234c10e87890609 0x206418583330292 0x20943e987d50cfa) (w 0x112424f849b0896 0x158c06d81071e0a 0x1f2c7be8f7f0ace 0x4b44e28741055e))) (q (q (w 0x22b447287e5106a 0x23744478b7511c6 0x1d442d98589007e 0x236c52f8a4d13fa) (w 0x17a42a3839f1302 0x157c3ba85830932 0xac452142af8f8e 0x103441c430b889e)) (q (w 0x98452089e513a2 0xcc419a825d05b2 0x3dc441b83570526 0x113c158830b048a) (w 0x1d042b087cb12ae 0x1f9441a812d138a 0x297c2c4803f11ca 0x1d442d9898111b6))))) (q (q (q (q (w 0xabc1cf89fd0a8e 0x9ba130c61b0c26 0xd3c0d6829105b6 0x79a0d6c835066a) (w 0x234c44383b1075e 0x53433b8817035a 0x1f4c41387d5100e 0x25ba0d6c9c501b6)) (q (w 0x2d8c12e82e714ee 0x234c3c18887075e 0x145434081ad0666 0x11a442f839f149e) (w 0xfc06d87db0c22 0x27143a88a5f0b12 0xd3c1828f6c835b 0x1f4c41387d5066a))) (q (q (w 0x19dc0f3426f938a 0x234c44383b1075e 0x1f6c340814d04de 0xa320f3c9c501b6) (w 0xccc4698887075e 0x14540d6868103ce 0x1f2c26a8c09149e 0x36c08382390fb6)) (q (w 0x1d0430982610ad2 0x205c41a885f138a 0x223c5ba88e50fca 0x297c2c4803f11ba) (w 0x1d442d9898111b6 0xabc1cf89fd0a8e 0x79e1ea894e835b 0x1dd449d8ea3122d)))) (q (q (q (w 0x3dac130c12d0b06 0x82403682970482 0x20d44e2855f029a 0xfc1cf898111ca) (w 0x7ec08380db01da 0x3c00688ae84df 0x14e43da86570012 0x285c34984c90dfa)) (q (w 0x9047b58a491966 0x3c7c02d829107d6 0x9bc1b086c704ca 0x11a4472883510be) (w 0x134475d84ed0892 0x41c22784ef0cfa 0x236c52f8589007e 0x159c06d82af0ea2))) (q (q (w 0x223c2b189c513fa 0x16cc3a0854711ba 0xe7c4c088e3115a 0xae407987c1035a) (w 0xcc47b48f6684df 0xb6418982bf06a6 0x3dac120829304ba 0x257461a89d6851b)) (q (w 0x1b4130828d13da 0x1d042af814d0412 0x23943f28835025a 0x260446e888f16ea) (w 0x21142a385b3073e 0x7ec3e589c50faa 0x1a3a130c2b90602 0x1a74149867f0482))))))) (q (q (q (q (q (q (w 0xb7c10e86e70192 0x9bc130814904ca 0x13bc75d867d0f96 0x113c467881b09a2) (w 0x41c11c84490faa 0x159c2b180ed01b6 0x217c4e28741035a 0x22b445d88e5106a)) (q (w 0x23744478b7511c6 0x236c52f8589007e 0x151c3a885b31302 0x1f04157839f13fa) (w 0x19b2064c7c701e6 0x18443e580c9191a 0x6b63e0861f0c3a 0x20a410ec3cf19a5))) (q (q (w 0x113c10085f684c3 0x36c4e28c75029a 0x2aba0a6c03f003e 0x278a137c66d079e) (w 0x6744ca428d99f6 0x9040818301051a 0x3b44e285471ee6 0x11ac01f80db025a)) (q (w 0x27041e789ec8207 0x18e428484fd0206 0x40e0e2855f04de 0x17cc081819d1275) (w 0xd9c0fd8619104a 0x17a4214867d04ba 0x293424f849b0896 0x160c2af87750932)))) (q (q (q (w 0x4b43e580ed0f82 0x36c3ed88230892 0x3c2c0a6803f138a 0x236c52f8589003e) (w 0x237444785630ea2 0x238c45687410a8e 0x27f44c088e5106a 0x3cc06483a5035a)) (q (w 0x84c03641038b66 0x13442778f610cfa 0x40a137c9c5089e 0x3c2c0a6826f0f8e) (w 0x158c2c4801f007e 0x20d44478a5f115a 0x237446d88e301b6 0x1d044c089fd11ca))) (q (q (w 0x3cc2d985470ea2 0xfe0d680c9074a 0xae463e89af1359 0xae46ea8ca48207) (w 0xf3c4e0414d879e 0x22ba0a6c14d035b 0x39240af815504b2 0x5344df89d51cfa)) (q (w 0xe4c3e38103132a 0xe9407687cb007e 0x1f0407987750192 0x275c1168c36807f) (w 0x32615c893d12ba 0x3dea081c1ad1491 0x13c143414d88e6 0x1cd437886e91072))))) (q (q (q (q (w 0x13e3b687b30f6a 0x9be36786c51969 0xa3622584731049 0x32b45a983b515d9) (w 0x3dac34582cb0e56 0x18f4157c2b90d9e 0x13c0fb42b18892 0x102027c15b083e)) (q (w 0xdc14940418072 0x106020858f007a 0x27544b98227009d 0x9bc52489eb1276) (w 0x15a430884490c92 0xb6631e85470ace 0x158a16dc0c913d9 0x151c55686110562))) (q (q (w 0x25cc116804e8563 0x27ac49d89d512b6 0x41416d86490562 0x1f2c323863d05b2) (w 0xfc07985b30e82 0x237444788e50fca 0x2152027c39f1302 0x1a72158c76d081a)) (q (w 0x99e19b833504ce 0xb664e18cdb12c9 0x1f540a681430b1d 0x13d43228f0d10e6) (w 0x223c2b385690bea 0x1f947b88a5f11ba 0x1d4446d861911ca 0x26041998abd0e82)))) (q (q (q (w 0x5361cf85470b66 0xb6e1b882651d75 0x3c7c35082e90dcd 0x161c16d42e784ca) (w 0xc2e3748dcc85b7 0x27ac6598a350826 0xd4c1208f6b1492 0xd8427588d30f06)) (q (w 0xb6c2c782e70666 0x158c224844b0f96 0x19143238f0d1812 0x3d411c87d5119e) (w 0x217c01f89c5029a 0x22ec52f88dd111e 0x186447287e51ee2 0x2af43a0875111b6))) (q (q (w 0x151c2d989810666 0x159a027c04f073e 0x1ba4354414d8c3a 0x1eca16dc7690d06) (w 0x13a173c76d081a 0x994350404f8f8e 0xd3e3358566866b 0x5541d2c15f115d)) (q (w 0xcfc5fb8c771902 0x26fc49d89d51492 0xac44d643af8572 0x1a2a1d8c9c11356) (w 0x1cac345449b8e62 0x26ac66d8960893f 0x191c324863d1382 0x27b4658896489a3)))))) (q (q (q (q (q (w 0x270a26ac3cf124e 0x135626a8509879e 0x191c32484d10f96 0x3cc32486471b02) (w 0x330a268c04f007e 0x6414945f58286 0x17de19d87dd0042 0x19b600f828d1d75)) (q (w 0x97413282db1469 0x1a0601c84288cef 0x1a042c746a184c6 0x207c3e9814b04c6) (w 0x1b7636e825a8d03 0xaf2203c2b9080d 0xae420242bd8572 0x1e2615c8848880b))) (q (q (w 0x2e4a403c2b916d5 0xae45b348198572 0xf1615c83c49037 0x3092411c2b9174d) (w 0xae461a48258572 0x20a615c8c38904f 0x2d6a41cc2b91921 0xae465b48498572)) (q (w 0x255e15c8c6e90e7 0x27c24b7c2b91815 0xae420b49af8572 0x2615c8008882f) (w 0x32190c2b90641 0xae4007400d8572 0x27c615c8d4a801f 0x34f2521c2b91909)))) (q (q (q (w 0xae46d24aed8572 0x2d9e15c8c4496b7 0x23025b5c2b91aad 0xae46ca48c18572) (w 0x2e9e15c8c8e9727 0x30da605c2b91b25 0xae46994c258572 0x2b6e15c8ada986b)) (q (w 0x3a7a1e0c2b90781 0xae418e4c378572 0x30e615c8e84863b 0x3bf2622c2b91e1d) (w 0xae45d04c6f8572 0xae615c8b729743 0x33e418282c10fb1 0x1a847aa83391042))) (q (q (w 0x19b41468abd0082 0x217c2a3868110ee 0x236c52f88e5106a 0x21041824041803e) (w 0x27143ea806d051e 0xa441208f6a851f 0xce47bb46a186ce 0xc1435088d29043)) (q (w 0x10a40368821110e 0x20743ea87dd0f36 0xa5a350c9c50fa2 0x72c109806d0626) (w 0x221c30082ad0492 0x1a8412f836711a6 0xc40487dd0f36 0x13dc4e287d1103a))))) (q (q (q (q (w 0x13ac26b858f0896 0x1d0408487dd0cda 0x1914324881110be 0x112401f863f0c8e) (w 0x7c34088430ac2 0x239441a88db14be 0x1e6c26883931302 0xa2c07f89c5009e)) (q (w 0x72e3a885470b66 0x72c0a580410b1d 0x13c2d987510a8e 0x260446d8a5f138a) (w 0x19143cd84d10726 0x106145803f0c7e 0x1040e5c3cf13c9 0x27046be89b88083))) (q (q (w 0x234a124c961135a 0x21e421f88691a1a 0x3dd43c5431390ee 0xc4c23d844b107a) (w 0x17d42c7861904be 0x40a180dd0676 0x1d042a382490082 0x271402785b30ea2)) (q (w 0x297c472885f0c7a 0x13441c9898111b6 0x191c32286490f36 0x6145803f0c7e) (w 0x1b9c39182e906d9 0x10613283350d3e 0x3de41b580b30195 0x1b410980410b0e)))) (q (q (q (w 0x135c277844b09ee 0x191432487f51022 0x42401f863f0c8e 0x1a043f785f7119e) (w 0x1f4440e84290a8e 0x236c52f88bb0fd6 0x1d4442f833b0b66 0x99402780ff138a)) (q (w 0x26044728835003e 0xa2c3cd84d10726 0x1af43fb8334803f 0xcec3f5801f09a6) (w 0x16cc3a8800104ca 0x239441a885f138a 0x260446d88bb14be 0xa2c3cd84d10726))) (q (q (w 0x433585628003 0x223c2d987410a8e 0x13441c9898111ba 0xd3c145803f0f36) (w 0x223c2d987410a8e 0x13441c9898111ba 0x1f2c145803f0f36 0x292411388c08003)) (q (w 0x26fc49d89eb12e6 0x407f804f0f8e 0xa2c01f86470c92 0x259419f8ad8803f) (w 0x1062098d10807f 0xa42027c153115d 0x1b22036c2410602 0x2446840b398ca)))))))))) (q (q (q (q (q (w 0x3761f7883e8197 0x34aa07fc6e91d19 0x6000801f084e 0x22da00fc3b1137d) (w 0x22ba084c009001e 0x3445c4249801e 0x2482189c009001e 0x24ea079c00101e6)) (q (w 0x33d44ea434f8f8e 0x1c221b3c7c71a56 0x314474d43b18dc2 0x26b449384298202) (w 0x10a449e443f8e82 0x209223dc7411382 0xe2455e44d1862a 0x38544b044d38666))) (q (q (w 0x3adc6648b2e8b0f 0x10b43a887410b0e 0x101a2fac0011302 0x208a300c4350796) (w 0x371a300c601062a 0x3ec680466d84a2 0x1a863e3893b0d03 0x24ec312839506cd)) (q (w 0x18f435087c7140a 0x1a863e38a4886cf 0xf344ae436786ce 0x20923c5c93d01f6) (w 0x104c3da87eb8de2 0xd3c08082aa8fdf 0x20863698406903b 0x32e007800d0195)))) (q (q (q (w 0x1a3240ec3671039 0x1cc4165883d8da6 0x21063b682e715da 0x1d044918eb7124a) (w 0x93441e48698ea2 0xe5442089aa907b 0x23744c088691d36 0x11ec40e8567111e)) (q (w 0x1d443a0854706ce 0x257a1b3c63d0b66 0x250c31e87ef0c92 0x368240ec98f020a) (w 0x112433648698002 0x21e63e3897290ef 0xa22443c56d0c92 0xca444348b980ee))) (q (q (w 0x1a4a1b3c36710d2 0x2a02434c24d0da6 0xd9c350488790be 0x107c15c43679a52) (w 0x56c70748d182b6 0x2c6465648d38eda 0x29bc0fb495f8eda 0x56c20f8ac5044a)) (q (w 0x7a112c76d181e 0x1e6c4ca8395079e 0x3a6c75b8924803f 0x223c46e8981003e) (w 0x1fbc48d401f8ace 0x1e6c4ca891d020a 0x872537c6490c7a 0x7c53780fb0202))))) (w 0x16cc3a887410a8e 0x18f41b3878d05ce 0x3f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(15,2843607736057805218176589379237828994339086400),(31,475424290120230358746497728542),(32,1148544913472233631),(33,128450951049373550557331463),(39,76168193389470842753155196),(44,4848065412375731341483195644313735),(54,89467041542035768988737574),(55,178283314408939000453610389508),(78,62871559003799854209179781),(82,1067465272343003277),(89,609136019684333933426262737056),(100,9371815253445391384600),(101,981897982156111924),(110,122105418783589787358388268),(113,837756402579759253),(121,6198790622437203173461),(123,14942159953224739758086),(127,140203236540614),(129,1144020416680919092),(132,8043708269823003770934),(133,9150292209824074612856),(144,99517748977797),(151,693273021504043187489376247827),(152,14647012062339038109700),(166,102763306875727848229453844),(168,212945636025492529259076435972),(186,963870386419851397),(188,2150158273491089234898787252756484),(189,1148518522441531542),(190,93996048654502607250948104),(214,1144053406526062644),(217,75566055071195379098968221),(219,9224371956933029240979),(222,19608019702233996569353263451172159508),(229,139100368494656),(243,1139520669840113692),(247,122607224676495),(274,631416522170802079404072837268),(284,15089819494550180372486),(285,1032480380512733986576573022258),(286,130857387352239),(287,623987674226953477861527462021),(291,1315075283132653572),(292,76170370343991457789018236),(304,106111194005532),(307,32702415028987521927355516847590023453765615820804),(310,59488916131983744046680402108340305926),(311,93096623153727417405054996),(326,2150158273491421285300415744196626),(327,231981141862295483620271254846466500397286897097949188),(341,138550545686580),(343,140204712902852),(344,1148557008100139191),(345,1806001728584532012),(348,9408695262137929769110),(349,105565197295772),(350,12483674284),(364,77078356052838581608562718),(365,17114652838),(366,1148538864144449600),(367,59489240650537402473218025833338626086),(369,462803294603477711304008013758753784512516),(371,1148555358832697527),(385,14905446628855839596585),(386,14610298719827592028177),(388,1108012517094252719),(389,140204511649982),(393,1035947774888738918),(398,106115355779241),(400,106115355779217),(402,139102180974737),(410,886400735498763035595321565225),(413,93696104843579114092019731),(414,76169742915970285777748092),(423,138548666638360),(424,1387139475112755220),(429,136905774579798),(435,41873237750448439985575813830771646528),(437,11437260579666835849238),(441,6715326459403781218327),(443,104465886920854),(447,1107989974220185750),(465,864791195288018969),(466,76169078833186381616939132),(471,76167787439489182427676696),(472,13960085615),(473,15237560078127449128986),(480,106113543676049),(482,12148129949),(491,9408830389920510238877),(497,138551351476380),(500,11474397262193998839828),(514,106115691282591),(515,140200686117036),(523,1148544910854791304),(532,20106967047813608054895584762044784665),(534,11274756136),(539,1491011),(543,261366768508411777458722016411404252889152),(544,108311694327940),(545,109411205955716),(546,116008275722372),(547,124804368744580),(551,22972247214609227875139588),(552,1459212463857246212),(553,77078171553884201188122744),(563,954875284611965060),(573,345756795504816896705242700447662262100050),(581,8191327264457945718919),(583,136353804632183),(584,963883583378350214),(585,1035941177416278150),(586,1035945575462789254),(587,1035945575865442438),(589,16846258372),(591,16577822916),(601,84930876147055783683063816),(616,106114751733917),(617,933443362874238885030605004807),(618,76471236379468719202746392),(619,15053020595190753755202),(621,112709740839044),(623,693273020434019437374643249160),(624,113809252466820),(626,12544673229832528240660),(627,120406322233476),(628,130869466852455905547681800),(629,27381252195),(643,887303695062114436),(644,1139510773430091830),(648,262472003526792244403747471364),(649,255945842735248666623579872223413935090926749535617044),(651,886400735277397600364078424137),(659,1121518367436087446),(661,71939277558301698171330705),(686,981902380739747986),(690,12544200349672429617172),(693,990910129817165977),(694,1148524019664019609),(699,102763306875727848363696148),(707,77076142254385913701761054),(709,12617996333166656798742),(712,10367493556174091501590),(721,999917878962077846),(724,9408812373322373521543),(740,1117009261793714201),(751,120960709206217),(762,4192887217409293136068259044884575045009711134),(763,37363092622690908750083621025418102599588860182534),(764,12986917703841495646235),(765,103366404595866019574505497),(766,2089209),(768,1148524019999645856),(779,9408947485158948716701),(780,15237542093418975084594),(786,20106723629185083024426275898724130836),(787,17114832989),(800,14610393321811133169730),(805,1144034165945630846),(816,19608465930102068645621777045601361942),(818,139652943757470),(820,130857387475110),(822,107764287611028),(827,9408974452871380934695),(832,7121258432159866363925),(848,139654889193593),(853,99517144965267),(855,140203236368577),(865,96768366002213),(866,1387199398697934868),(867,732897077100375133605813624840),(868,74357424264358147099312296),(870,200118431744044),(878,9335119953376042066052),(879,1017926228882333860),(882,314470321470415540720478142508),(883,1648386740299874350),(893,1144045712428351662),(909,7748766872050519959116362566647870),(915,972894630990749843),(962,693273020434010430175254290440),(964,1040435979809554582),(965,76773910803976508374949909),(972,1144052860663316666),(986,140203706269886),(987,8486322015906839584791),(993,138551351042169),(999,140201625723056),(1000,1751936540138848260),(1001,1769950938648330244),(1002,1787965337157812228),(1003,124825944586065824656539686),(1004,32038895664264827462058000),(1005,1823994134176776196),(1006,1842008532686258180),(1007,7748447747163028619411),(1008,2089320948503085798942478038278166),(1009,3514653),(1010,3547445),(1011,124825944559043676800860182),(1012,1769972931565568044),(1013,140203773141149),(1015,1148539963723473053),(1016,3318031),(1017,3481873),(1018,3547409),(1019,27038940069582819646691275389140667763030266888198),(1020,7822288786995836600404),(1025,3514649),(1026,3547417),(1027,9076622342513382047892),(1029,3416349),(1031,99517614858376),(1032,3547421),(1033,3383583),(1034,3514655),(1035,3547423),(1036,106114684543133),(1037,16979968157),(1038,5172492348194200531449538471591957),(1039,3219749),(1040,140203638923455),(1041,12953493678),(1042,12953436317),(1043,869295345208918173),(1044,106115154485408),(1045,3350823),(1048,3481897),(1050,3547433),(1051,11363446580124294914068),(1052,16980123822),(1053,1783483730447679532),(1054,15168020649),(1055,1819512527466643500),(1056,140202632290487),(1059,117111478493331),(1060,16980025518),(1062,2531609),(1063,3449141),(1066,1148557009710989502),(1067,10367592617771425742868),(1071,3547447),(1073,126035018231867610875183154),(1074,3187007),(1076,13154754729),(1077,756685010740740136),(1080,2990417),(1081,9408947485157673500831),(1083,99517144924229),(1084,138549069291550),(1086,3449161),(1087,3481929),(1088,3514697),(1089,32947139699609123953328172),(1090,14610298737421724516418),(1091,130869429986006400537894943),(1092,900800198816596040),(1093,981901280825409620),(1095,3416405),(1096,3449173),(1098,3514709),(1100,13023824702788266934294),(1103,17282053251296826546188019068156821526),(1105,864771401797632064),(1109,15643262363454113710112),(1110,3514721),(1111,1134987379439861884),(1113,1143994578694602878),(1114,981902380337037398),(1115,819735405523927094),(1116,69519950026403262925840521),(1117,3383655),(1119,108505446165401113207676950),(1120,140200686035104),(1121,2941239),(1123,1139547607808778304),(1124,1765480330611507246),(1126,684627416702812184),(1128,9408663730893022814361),(1129,1148539963052384409),(1130,4685864854623749578781),(1131,7084373967159050666048),(1132,419247152002633911266214393359402937663492),(1135,2892105),(1139,419247152002633911266214393359404347064326),(1140,1117012568181407864),(1141,9150409303414520447096),(1142,93694961046367352297766943),(1144,3416445),(1145,1040455772025577638),(1146,12581242475301330321500),(1147,3383679),(1148,1040455772025577641),(1155,9076798003793396162710),(1159,15839387824),(1167,1040449724912705683),(1172,118211795869897),(1173,103669742742809814099181590),(1179,981897982155882520),(1184,1144044063160664238),(1189,15839420612),(1190,76472675594872015193186460),(1195,140204712583349),(1199,140202632208556),(1207,869299193835159697),(1211,959382182840967316),(1212,995412079304810661),(1213,1148557009710989375),(1214,93393873249063318258499606),(1215,11437274089914821238809),(1216,13872496536164938457144),(1217,1139529467276435661),(1218,16980336853),(1219,9408969986663605567636),(1220,93696104744499372198453273),(1221,12101532526851450413073),(1222,84628017489329076144701465),(1226,869278299288141848),(1227,9298023803795214139540),(1232,9408947469215358926998),(1233,1108016912255041711),(1239,1148518522240204950),(1240,299617156656059788918845251609),(1250,67),(1251,299617156656059771325451018260),(1261,99517144924307),(1267,7933036810931807658129),(1271,129756265054383),(1272,9408979010357816631455),(1273,1017921280006226052),(1274,140203572125872),(1275,9408911464059450671280),(1276,31240913386210107012432263249245265173528812134404),(1277,950367285595668612),(1278,36573843389496063554945046),(1279,36573474445607390108893204),(1281,1116972980930379896),(1283,3189150858733424164177580376726053472253952017),(1285,287228385538433338920390615060),(1288,1035937876733272169),(1295,8523395679932774531204),(1300,5030552625516973389041000359534712),(1309,2150190453584401461496005454520324),(1311,11363446580123690835993),(1313,1148553160883183793),(1317,15839584420),(1318,12618036868861838114889),(1319,12618036865563303231567),(1320,117661972242521),(1321,103367511432038939215175702),(1322,1906764406486890619787100750528520),(1323,3210048751587784073224),(1324,1540278906014392345),(1325,1387155418165714969),(1326,9408812373322977894598),(1327,3383639),(1328,103669226351082535891025928),(1329,59489240650537402473281076778280206358),(1330,3383607),(1331,2547993),(1332,19607897943394122334570776875350802452),(1333,2393542236369772647757286555721750),(1334,28318010464897041616727438137182326103083518574596),(1336,1148544911324610729),(1337,74960817064825511073480744),(1338,140203706269907),(1339,16980590812),(1340,1022571721747150195846537592854),(1341,84931392682915844300881942),(1342,12617996333166656643094),(1343,9335115471769868869780),(1344,93694961032856553415680031),(1345,140204713017564),(1346,102762974726247580644745236),(1347,9408839395470833500310),(1348,9408812373322977501337),(1349,103366367693365725098336287),(1350,7969952822025367494789),(1351,93091568007182266614915097),(1352,11363568183911840456729),(1353,130304208502836),(1354,130306355986516),(1355,139104798736604),(1356,7969862721992052097160),(1357,8006751685094735937600),(1358,1121515614495211592),(1359,977365239832674376),(1360,977347095474798616),(1361,8117540287063797440665),(1362,16711753881),(1363,2393557093766823631470802110021652),(1364,2531613),(1365,11400380605616900931616),(1366,17114833116),(1367,990897479594508352),(1368,77076142159802075190575246),(1369,12654889823513166348320),(1370,623997346740324037168890609694),(1371,9408965512753074151583),(1372,9150485846462082768921),(1373,103669742931986839857840166),(1375,1148557008704118967),(1376,58336500535054879513034782),(1377,1148518521434792086),(1378,1148518522240098454),(1379,12581102847218328141856),(1380,232760535889618946930870845460),(1381,15200540505685084471328),(1382,972894630990889096),(1383,16980394180),(1384,8006751703236677795904),(1385,11363739315200122454036),(1386,2352987311010934225596850825756684),(1387,968378385771675798),(1389,1148539963052540076),(1390,2793757),(1391,2352987320683521518249789710565388),(1392,1139528917520589001),(1393,7121168378863580069916),(1394,7969952819276588228756),(1395,38387674831768577091616788),(1396,9150274193224595308596),(1397,262470492037476332793191841836),(1398,1148553159809441964),(1399,140203773083820),(1400,140204713042113),(1401,1148557009039663280),(1402,16711876791),(1403,968384434159108228),(1404,140203571675311),(1405,140204712525999),(1406,3088693),(1407,7969898751338826875015),(1408,1148522370866495638),(1409,855784545856962695),(1410,869295344739147911),(1411,139654620700759),(1412,9335025395928627650708),(1413,140203236188329),(1414,3416373),(1415,10367606128570307854356),(1416,2793781),(1417,1785062519713513823478733091405844),(1418,977365239832690760),(1419,855784546259771542),(1420,140200551833772),(1421,17114800344),(1422,118757457330200),(1423,106114214822024),(1424,3088725),(1425,16980492496),(1426,7969961814377993674887),(1427,16980492464),(1428,1022566885453503851782761398294),(1429,1144045712428294318),(1430,95119098544264),(1431,106115624149152),(1432,139102180974761),(1433,7969862734086948462728),(1434,10478313601414578995212),(1435,12618117933655130685462),(1436,106114214838408),(1437,972894631594893460),(1438,16711999704),(1439,15168315597),(1440,1139529467276443853),(1441,2531625),(1442,7969754636151019479173),(1443,1144036915261587611),(1444,124259109773476),(1445,9076816018191502762162),(1446,11363716812595349856276),(1447,136905708183753),(1448,106691540900119108827791368),(1449,1148557009711120606),(1450,5829855722268025618455),(1451,2096542207671053905721006649448592403062715895584928088068),(1452,136354877857879),(1453,1148557009710751934),(1454,11363716797751875772452),(1455,767553956484439344097144332313),(1456,12618144951954360123462),(1457,93696104730989123407880230),(1458,93696104744499372399837215),(1459,106115020087441),(1460,2150158270771006118234128973406212),(1461,12953534641),(1462,9224412492627606724791),(1463,3514711),(1464,2810167),(1466,12544182333624451244061),(1467,2040039),(1468,15168282820),(1469,16711852185),(1470,1071976571437711533),(1471,1148524020133863584),(1472,16711868629),(1473,11474298200596664598550),(1474,140204578291884),(1475,103669742715787666243502102),(1476,232759326963731764562383650841),(1477,130855776870576),(1478,139650862661757),(1479,139652204830804),(1480,15973351533),(1481,140203236270257),(1482,810733700538114069),(1483,139650191564854),(1484,139649252040744),(1485,693273020434064477219409018897),(1486,9076816018191838306482),(1487,1148524019664150688),(1488,1040433780048076967),(1489,11363577185613537116185),(1490,812120101089475198925517692953),(1491,139101174423712),(1492,16980394148),(1493,864791196093325337),(1494,93090424309049696622772249),(1495,314463369482712331315556114457),(1496,99437395542479395497361416),(1497,139103388934308),(1498,1139547610090733768),(1499,2793753),(1500,102762974708232082422341700),(1501,102762974708232082421948436),(1502,6896643234174050055767373369720852),(1503,89765988985562362099712008),(1504,1785067471473744751977227037753366),(1505,62871706577752443885592712),(1506,19275672138467955724196192034754838548),(1507,19275672138467955724088101795205906440),(1508,93694961046367352297668639),(1509,1148557009711120574),(1510,1540300897388240966),(1511,93696104703966975753502742),(1512,124259109470341),(1513,103367511405016790554009622),(1514,9408965508355497320607),(1515,693273020434118520414937350149),(1516,1107989974219931699),(1517,990910679572783237),(1518,972894631460675720),(1519,136900472479784),(1520,63475173286816934754680979),(1521,959367336615452819),(1522,9408947493956987871391),(1523,869295345209041056),(1524,7674606730971398152334),(1525,136905708085401),(1526,99136972084698533870510150),(1527,8191327264458348617881),(1528,720660063086346249),(1529,7600914342913118437519),(1530,3481959),(1531,99517748904069),(1532,972895731307806868),(1533,77078097771412606093090966),(1534,2576083923407838528698169916964895),(1535,15973589168),(1536,113260906135695),(1537,89765988985562362099695624),(1538,2039991),(1539,172880557991349938983517529779463591723016),(1540,15053020596840490975298),(1541,1148557006153900192),(1542,129755526881444),(1543,6752269527285920596103),(1544,102763306749625409193877524),(1545,386578382959305069783817477890380000296977),(1546,1117009818797670472),(1547,963857191877664901),(1548,77077544414117043620905126),(1549,106115624181920),(1550,9150553435095270719608),(1551,103669669090959102281662484),(1552,2393611563733162676467502080507924),(1553,106115020210300),(1554,106115154313373),(1555,58035006949893827085934615),(1556,1107994922022486151),(1557,1022574139598789428403421913126),(1558,344407298485793898796376122307242885414932),(1559,8486452634044358377606),(1560,287233222348656069942127542292),(1561,7969808689242353901701),(1562,8043748802220925706372),(1563,1139548159443722414),(1564,1139540463600345245),(1565,7969898751339095335045),(1566,9371765743541136334889),(1567,1117009263874220057),(1568,972894627433259077),(1569,869299193432563872),(1570,77078245480485829779841196),(1571,1040435979809603759),(1572,2089320948503085798942478038278175),(1573,959366237439295621),(1574,13909268418326325411862),(1575,1148524020133937318),(1577,7010483411371250794591),(1578,7969952822025031950489),(1579,1148548762098712766),(1580,99139185693987379016704008),(1581,140203236311206),(1582,959372835650085017),(1583,968391031027835033),(1584,1067447680156934276),(1585,812120101089506725772176728081),(1587,138004548583588),(1588,17282053251296826546201529867038933014),(1589,990909030104375444),(1590,117110136520837),(1591,8781690619463803961513),(1592,124825944730198607066185750),(1593,1040435979809628310),(1595,99517749108884),(1596,1108009767241474226),(1597,99517748945029),(1598,1116998272918429737),(1599,869295345141809302),(1601,1148524020133961878),(1603,9335174021863626670233),(1604,9150404799263056273449),(1605,1906761930002459846718472539512863),(1606,99514124337180),(1609,102763306749625409194074141),(1610,138550546129052),(1611,7047444454062500708488),(1612,1148553160883159219),(1613,135255904018630),(1614,16980582553),(1615,7969952822021810364549),(1616,846786653983331405525146026057),(1617,869295344537821334),(1618,1116992775226073129),(1619,1116992766971650089),(1620,1116991673835397161),(1621,1116976274297233449),(1622,1148553159809417388),(1623,1139531666501050516),(1625,9297978755151536250903),(1628,262468981064678267941168398340),(1629,3136252768093556908054),(1630,9261373529272213880982),(1631,693273020434023943173495128069),(1632,9150454357554480742416),(1634,1148557007630352543),(1635,1148557008100319422),(1636,869299739899117598),(1637,9408956476415150063646),(1638,77078171589914098054824056),(1639,77078356169944825700270200),(1640,7646760601025529179849719768604697),(1641,1139516820676837404),(1642,65289669037080275546341511),(1643,9408812373322977894601),(1644,9150589481488032718968),(1645,1148557008100057247),(1646,981897982156210240),(1647,1148536114761842847),(1648,693273021061321334668216442902),(1649,76774722469722402436710526),(1650,767558489956262898957153460249),(1651,990910679573217301),(1652,7969961827575153287318),(1653,9150553421901131186296),(1654,1121515068766888084),(1655,9076798001594171465878),(1656,2353014557480190524965911041089556),(1657,139104261415079),(1658,1148539963723669685),(1659,9298127387684947132540),(1661,1148547662855405744),(1662,108203214755541699262603271),(1663,810716106943004700),(1664,106115019800604),(1665,113643491678315717419753528),(1666,113944505377854945593819144),(1667,20106967047813607907177487843408920584),(1668,1148557007630295199),(1669,9298163434072474353694),(1671,140203236393136),(1672,140203236507838),(1673,1148544913740849353),(1674,990910129817288852),(1675,812120101089506725772310945817),(1676,99135754527527126730063880),(1677,108312969494662),(1678,693273021061321334668216442900),(1679,117110136447123),(1680,1148555359436914878),(1681,968378385771700374),(1682,76170185763930494244798588),(1683,17281748935912820717339926705188536328),(1685,16913006713),(1686,1144020420103487504),(1687,767558489734897463723427094553),(1688,76170370389032406965518484),(1690,972888033719287889),(1691,7969961829224622252167),(1692,9076798001594171441302),(1693,9335169515514481582200),(1695,1148548761762930847),(1696,732891939128536614101445804040),(1697,84930285846742924660236313),(1698,9150661547879103561848),(1699,12987449131896866013216),(1700,1117012568382709880),(1702,84933200508853468837216264),(1703,9408947485157740609695),(1704,1785005566613209172068741805162504),(1705,17281748935912820717348933904443293704),(1706,77078245480477032680317118),(1708,138000857333908),(1709,108202698242201285109932073),(1710,959376134184804486),(1711,7969930301278451204229),(1712,74357461319984127709347974),(1713,972891882211819653),(1714,7969952822025031950483),(1715,1144052860663341242),(1716,12618144960200697356367),(1717,1148555360443285679),(1718,140204712829133),(1719,1148555360443162783),(1720,7895918079571503816727),(1721,102763306749625409193877529),(1722,136352864346137),(1723,693273021577830176428195479560),(1724,93695551342177711003418671),(1725,767558491468895913001336619015),(1727,1148538315999994054),(1728,76166975773704256911294488),(1729,824251651548455047),(1730,1076486768202145926),(1731,16711868569),(1732,3088737),(1733,16711852233),(1734,104465885880343),(1735,1035950524204638342),(1736,1148557009173799084),(1739,13960323248),(1740,15975402814529660551188),(1741,136900472782888),(1742,2576153250166027710283027342082068),(1743,74357129233564152391721113),(1745,9371914347487110922366),(1747,7932955736241568268438),(1748,855784546259615879),(1749,15839584452),(1750,9076770979996407218326),(1751,131404995559591),(1752,2393611563733015098010211117670422),(1753,19608465930102068645621777045735596052),(1754,136350717157416),(1755,16711876823),(1756,7785431306752970793092),(1757,103366958029716727928627222),(1758,1035950523265114246),(1759,4990042280206309504225034221305990),(1760,7969714103204348756103),(1761,102763085514801162939441172),(1762,28318010464897041616727438137292993056726893772804),(1764,103367622112502831582208031),(1765,954862087519248519),(1766,1148555359906750654),(1767,990912328840544404),(1768,16577495204),(1769,15384980920975722192925),(1771,16711868617),(1772,15168086189),(1773,846786653651258485350775316511),(1774,130857722839121),(1775,103366958029716727928528918),(1776,104465886789671),(1777,16980582620),(1778,1148557009912316094),(1779,1139516819871531048),(1780,103366958002694580072947734),(1781,53198824209243672341971077),(1782,124523196739434889154707464),(1783,3088695),(1784,1126035162276708530),(1785,990910679573217413),(1786,1121513969188143256),(1787,693273020434118520415205924886),(1788,84628054292745229137264660),(1789,1531270607113789465),(1790,972894631594926228),(1791,12581201906616571936788),(1792,140202632265903),(1793,77077212210581484134981782),(1794,8117540287063193264261),(1795,9076870067985174880457),(1796,1148544913740783817),(1797,140204511650014),(1798,11363577186163293044765),(1800,8523368657784919343254),(1801,1148524020133838998),(1802,1148524019194257561),(1803,609136323133386549133479051398),(1804,140201625632927),(1805,7563957791726800871560),(1806,1148557009710604447),(1807,9076770979996205965462),(1808,9408839397120100843670),(1809,2474746160557239841455093315944468),(1810,5152341173232510891605297156309142),(1811,767558489956258394258014412822),(1812,93696104730988573517668377),(1813,92919873806472),(1814,9408879927867479834831),(1815,140202632405182),(1816,972890232944361608),(1817,106114684551231),(1818,93696437024583479422345241),(1819,9076798002144061571207),(1820,1040432131183288470),(1821,2040023),(1822,1121518367436087431),(1823,972885831676248197),(1824,9076770979996205637767),(1825,1144036914724708510),(1826,86871888756769),(1827,693273021061321329719944331281),(1829,869287647956377735),(1830,9335025395928627650713),(1831,972891332455989384),(1832,930967483902603376592316440617),(1833,139652339318879),(1834,135803981865124),(1835,8523368650087397916807),(1836,1130525566757953671),(1837,1032478869355459468289500438581),(1838,139650191532151),(1839,11363716797751875772436),(1840,129756332302505),(1841,139102181138601),(1842,117112149426308),(1843,990910679572709523),(1844,869290946692677792),(1845,1071986467646464175),(1846,139654889177209),(1847,972894630990479507),(1848,2352977417163207235220786267963412),(1849,140201759989950),(1850,117661166936153),(1851,999917878961578119),(1852,9076798003793396162695),(1853,7969898756287098986646),(1854,76169447894168094276288566),(1855,100617462030484),(1856,140203236450505),(1857,8006742712535601127577),(1859,127005338443912),(1860,1040435979809603750),(1861,136904701452441),(1862,1148548762367180998),(1863,887308094182588581),(1864,139100368142364),(1865,127006882062505),(1866,11437508280944943357974),(1867,1004424227301474462),(1868,959366236768223379),(1869,113643491687322916674248729),(1870,1022566885453503855081363529753),(1872,693273020434118519865450110998),(1874,65591346981561035033682073),(1875,20106967047813607907177487843408920596),(1876,12618469214426132832278),(1877,31133049917339088586006553),(1878,96768365756549),(1879,93696436884972440863948831),(1880,74356907868128918665355417),(1881,113643491678315717419524149),(1882,869295345141883030),(1883,7626485628130126933109549048455221),(1884,693273020434064477219409002513),(1885,252563344724350999821138575364),(1886,1107989974488637606),(1887,93998336402091954316001318),(1888,116010624778388),(1889,113945612182512014228504598),(1890,1022438075987951764),(1891,139104798285993),(1892,139104932503721),(1893,118211795820692),(1894,1148557009174192318),(1895,140204712976574),(1896,15838355505),(1897,1067469673342738564),(1898,977398225181523992),(1899,614082944839078682571887001748),(1900,824255500174696583),(1901,1144036915731349662),(1902,1135017066924834897),(1903,31058203380797880962463520292804677593601029873670),(1904,136901412503606),(1905,16711139382),(1906,136905774579814),(1907,1906764406487444022121956890583060),(1908,1906764406487444022121956890615833),(1909,139104194502857),(1910,262470492037476332790507159556),(1911,9335047910074916995096),(1912,7646760607675248525644175455338518),(1913,93998447118591790729068600),(1914,16980246704),(1915,96768366002309),(1916,1116991674909917241),(1917,139653412757623),(1919,968389931113570457),(1920,103367511432038389324652566),(1921,129755526832261),(1923,19608019702233996569393809042360705044),(1924,1040455773166313607),(1926,14610298740171107565634),(1928,17614096571487847391846150224063021060),(1929,990909029500002437),(1930,11437373172956055117849),(1931,9076766458802244731033),(1932,17282053251296826546188019068156821535),(1933,972865490711109768),(1934,547204560013328044837371559956),(1935,767558491468922935149192454185),(1936,1022566885453503851782761398297),(1937,103367843446410117325971481),(1938,1062973768954380456),(1939,846786653651262990050518294547),(1940,7969952794534355320979),(1941,7969961830870668173448),(1942,7969961814378463568008),(1943,968378385771577497),(1944,1035941177416278183),(1945,7969952812676565639318),(1946,7969714099905612619911),(1947,972894623742074901),(1948,1035941177416278159),(1949,2150098843603716468584700197396484),(1950,1837514832556367876),(1951,15089828501747556081668),(1952,1148555359906619582),(1953,869295345208918175),(1954,812120101089506725772310945809),(1955,119989097627488584571437060),(1956,7261949424761318277199185171636231),(1957,7969952790685863182469),(1958,67102725513416617487417479),(1959,119989023840511190087385094),(1960,1139531664151527452),(1961,3763581683684949934084),(1963,9076838540037124972679),(1965,99512044134464),(1966,17114652870),(1967,139650862620736),(1969,9076667379610442629270),(1970,1148524020133937302),(1972,9408663734191759081622),(1973,16980148388),(1975,1139534965371338916),(1983,254446340226669716574484015201888039528458909913620486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c00f83cf08f5 0x7e1b385b30ea2 0x25842b683c30639 0x3adc1138962843b) (w 0x3c43545f58bea 0xc7421a4a6f8012 0xf4c1e18407157b 0x159c1e7881c95b3)) (q (w 0x10b44c088dd111e 0x42d987410a8e 0x2b8e1138ae2903b 0x23742fa4b7395b2) (w 0x8745b98b75111e 0x151c324881d079e 0x7c2d987510e82 0x18f41b3878d05ce))) (q (q (w 0x20761ea895c8beb 0x31461e789c1020a 0x237475b8ba713ad 0x27046288567111e) (w 0x160c7298227079e 0x16cc3a887410a8e 0x20e418e8be698a3 0x17d46284be78786)) (q (w 0x3a4200fc367003e 0x16cc21f892701f6 0xb622fac5470ea2 0x276431e8625072a) (w 0x27b449385f50c92 0x21ca2fac367003e 0x108470046259ade 0x27b4632c84918a3)))) (q (q (q (w 0x97412982a498eb 0x54c0ac83711146 0x27740468199025a 0x8e42b184d70896) (w 0x2374269885f111e 0x3acc1c4833311ca 0x252410f82251386 0x3b463a89ad020a)) (q (w 0x16cc3a887410a8e 0x27b4000899313b2 0x3acc63289ac844b 0x159c44788dd05b2) (w 0x16cc3a08547044a 0x191431f896513da 0x7c1b3863d0c92 0x404492401f8bea))) (q (q (w 0x4044b042259356 0x1f2c00f4367923a 0x240068248803f 0x108420c82bc8493) (w 0xde413883c48beb 0xf1619f876d083e 0x380a48ec4730b1d 0x14b45f649618842)) (q (w 0x246c08289229903 0x108440d4c85972a 0x323e3c6872b0f72 0x2472648c6e10f69) (w 0xe3c492491d8296 0x19ac00f438f874e 0x25cc1e2895a803f 0x21ae041886a878b))))) (q (q (q (q (w 0x2c0a067c0b7019d 0xc7c15e415f82be 0xa8e1518b03862e 0x1d443a0813d0a25) (w 0x4dc7504cb18b66 0x2b8c10f8964996b 0x4dc0fe8ea6996f 0x33e63a883a11987)) (q (w 0x34364e18ad913a9 0x105620d84150579 0xf1674883c513a9 0x3ec20dc12d13fd) (w 0x34a61a789eb1cfa 0x270a699c995124d 0x27fc09683cf007e 0x3cc1e28d2901f6))) (q (q (w 0x2d6a01fc7c71a66 0x26fc1e2c76d081a 0x151c01f89ab087e 0xfe3e385b30ea2) (w 0x10fc4df83d51729 0x4dc4ff80fb191a 0x1d442a38d33007e 0xfe3e587c70b66)) (q (w 0x187430f8f5b19fd 0x7c3e5803f191b 0x321420d82b8807f 0x24ec20683d507a6) (w 0x1d04214441b924a 0x151c21f87c70836 0xd3407985b30ea2 0x24ec1ea891a8837)))) (q (q (q (w 0x105c4aa4429924e 0x10fe5608223128e 0x10fc4e1841713c5 0x61c02d801916ae) (w 0x16cc09d813703f6 0x256a21fc5470ea2 0x332456c82b907a2 0x278c0108b569583)) (q (w 0x2b0c1988279175a 0x34345608965184e 0x4ec4e28569087e 0x223c52f812d026e) (w 0x236c4fe88050fca 0x3a6c1d088e511ba 0x1d042a384290202 0x184c07985b30ea2))) (q (q (w 0x106c30d861f0c3a 0xfe3e5801f007e 0x27f2079c7c71a65 0x24ea20dc13d072a) (w 0x2dd448d87c707aa 0x223c49385470b66 0x1d040798eb311ba 0xfc3e5841b0b66)) (q (w 0x4b4641403f803e 0x263c4c8899313fa 0x1352079c001085a 0x8744d6441b82ee) (w 0x8760bb8d810836 0x106e4df8e7f13a9 0x106c1e783c51355 0x270c4ab89ac8837)))))) (q (q (q (q (q (w 0x3b420d842993d6 0x1f1c07989ff087f 0x1f1c21f80f289ab 0x2b0673e89be887f) (w 0x4ac3b680e51341 0x106c56083cf1356 0x10a45608ad9045a 0xeac43087d30026)) (q (w 0x159c44788dd1302 0x8740a38141087e 0x157c3e384d5025a 0x27142d987410a8e) (w 0x323407981770002 0x251c1e2895a8027 0x8b46128d0c81e7 0x25ea079c7c701e6))) (q (q (w 0x2ac24b81e90a3e 0x105c264844f006a 0x13bc29a89dd011a 0x8ac33e890d0a5a) (w 0x11244e281fb196e 0x2ae4e1876d1292 0x27ac4b283dd11a1 0x235a10ec9491386)) (q (w 0x1eba115c19d168a 0xeae24b851f0a42 0x150433e82091219 0x105c1d584c90a5a) (w 0x87411585e9011a 0x1e343b680ab181e 0x3cc4f589c31292 0x223c45285630892)))) (q (q (q (w 0x41408380f5102e 0x228444d8a5f01da 0x294c4ff842d0f8e 0x151c2c1855f13fa) (w 0x16cc3a887410eea 0x21ac2f440ab8002 0x8b40cc819d0092 0x159c5ba80ed1286)) (q (w 0x23741bb8347111e 0x26043b6840d1342 0x157c21689911326 0x1d043ba85470b06) (w 0xae2083c0010b66 0x103404682a90596 0x1f1c4ea8edd0652 0x8ae344870a843b))) (q (q (w 0x272404684c90552 0x14b448583290a6a 0x8c433e821d078a 0x2dfc686421d83f6) (w 0x229c2c48469043a 0x2dd4446888f14be 0x16cc3a8854701e6 0x1494331421d8f8e)) (q (w 0xae220dc8551796 0x18bc66e42b99632 0x2774541853d0853 0x297c5ba8a4d1292) (w 0x151c45388a5111e 0x195c29f8cdc887f 0x84c4b282d9121a 0x19f41ee89490402))))) (q (q (q (q (w 0x1c0c296851d087e 0x1b5c4fa89e31662 0x27ac4e182b9063e 0x4b408387c7043a) (w 0x302a055c5b30156 0x264c4d38943045a 0xb7400080f31322 0x2ac308861d0c3e)) (q (w 0xf544a140138026 0xf3c4c78b750157 0x16cc2a387c7134e 0x260446e888f1326) (w 0x26fa079c001085a 0x41e22487c70cda 0x1c2402b86a5092d 0x2343e78b390992))) (q (q (w 0x242429685351366 0xca40fd82310cfa 0x112408383cf15b2 0x3b444788a50ac6) (w 0x27fc1c4889b14be 0x151c2c189fd14a6 0x41e2d987510e82 0x8763e38e151965)) (q (w 0x161c7598b2116e9 0x52410e83cf16e6 0x16cc3a08547020e 0x84171410786c2) (w 0x26fc11686008043 0x8b456c42e392b6 0xb8e17183cf128a 0x27f40a48b730439)))) (q (q (q (w 0x187430f82e30712 0xfc0098361020e 0x158a083c0f3003e 0xb8e447821d90ee) (w 0xe2444d80ed135a 0x151c4fe8a5313fe 0x10fe2d987510e82 0x3bac38582f11091)) (q (w 0x337226ac6d50a7a 0x31d42c3c6570cbe 0x10fc0a48d2b12ca 0x3cc083801f0026) (w 0x1bc43834861807e 0x13f41e388491606 0x21ae3c686d50f42 0x41c0798d2b10c2))) (q (q (w 0x252465b8ed690c3 0x223c2b38b7501da 0x21844d68eb311ba 0x1dd42a385830abe) (w 0x52409685b30e82 0x4c0798107087e 0xb72009c01f007e 0x41c00986110c3a)) (q (w 0x3c00680108027 0x1f2c00940118012 0x313c13888228027 0x3b4171403f867e) (w 0xe944ea40f39136 0x15a40108356820f 0x309c6648b008043 0x38e2171c137025a))))))) (q (q (q (q (q (q (w 0x3453743a5868e 0x21863138566887f 0xaf2084c00d0211 0xf3c52444038806) (w 0x207452448778f8e 0x21dc23d861d0c3e 0x4c2d987510a8e 0x27b223dc01313da)) (q (w 0x4c4e0801310ee 0x226c6e980c890ef 0x151c4fe8a530712 0x3bd24bdc5b30ea2) (w 0x229c33e83290a5a 0x2dd44d0c88f1303 0x8b44ae89fd8c3e 0x29242d9854703f6))) (q (q (w 0x44d489ed0f8e 0x1f1c5d38a4893ff 0x27b400f887713fe 0x1622537c47b0026) (w 0x297c2b380211efe 0x237446d87e5111e 0x3acc269814311ca 0x29bc4eb83890666)) (q (w 0x4b44ff8ed701da 0x151c2c1855f12f6 0x16cc3a887410eea 0x11ec0bb8a09003e) (w 0x4c4f680011352 0x63e087cb10ee 0xaa2009c3951961 0x7e12883bf063a)))) (q (q (q (w 0xa7a201c4090805 0x3c4223dc27300ee 0x13ac11d44d3889a 0x13ae19488188477) (w 0x21de53b86cf0935 0x79e4ee81e7142d 0x25ee4e183d513a9 0x8ea4ffc5390df5)) (q (w 0x8ee22684d30fba 0x1f1c51e87cb0395 0x209a0e5c0011376 0x236a268c22d09a2) (w 0x29be1998eb30c32 0x23d6649862911e9 0x10343e38b5b1479 0x27943e08a410eda))) (q (q (w 0x72c53789d10f96 0x151c3a087510b66 0x59450140018002 0x3ec49c41cb82d6) (w 0x17f44e04a6f92b2 0x257407d893c9643 0x115e22b84c6968b 0x30820bdc8eb02f5)) (q (w 0x179c73d4b578c3a 0x309e2fe8a4896e7 0x2ece39c824d1765 0x280a63ac08b1c55) (w 0x1aa20a9c15302b2 0x19245294c8d8dda 0x2aec2fd4cb18292 0x33fe09e81809577))))) (q (q (q (q (w 0xc5c686c6f30e0d 0x280a694c8490f3e 0x195c4744d3380ee 0x187c1ed89589a7b) (w 0x355e10c89149a97 0x144a6bec0491405 0x2174447880316de 0x140c2334d8190b2)) (q (w 0xaa417588489b27 0x50c2694d95854a 0x20403b88ae9b43 0x12ac31f8da09b4b) (w 0x11c45268a4f1bd2 0x36862a3875f123a 0xa926cac2511b29 0x13a44504dc784ba))) (q (q (w 0x1a340178ed289d3 0x1cbc1af8dd38d1e 0x9ac44f4dd58e56 0x86448c489f88f2) (w 0x7c02d808b178e 0x380e52489ed0e8a 0x371a707c2111d21 0x94c6c94dc78482)) (q (w 0x1dec3958ba90d16 0x364e3cd8a931bc6 0x3d3270ac7c51359 0xf5c4744e3980aa) (w 0x39ee00c85689c93 0x61273fca651d29 0x21fc25844b38966 0x353e6a788729d0b)))) (q (q (q (w 0x2dbc5fa88fd0e35 0x193c3718589113a 0x9dc501464f88ee 0x9446ea877a8dc7) (w 0x27a401f8a469d23 0x27a274fc7c90f7a 0x255c5234ea3879e 0x474f8a450f8a)) (q (w 0x274c74f8a451d46 0x3ade6028e9f8002 0x3b8a769c7bd1dc5 0x3b4c4ea85090f8a) (w 0x111a284ce9f1d6e 0x36545d4808100ee 0x38fa74fc2510d56 0x11543494e3f82ea))) (q (q (w 0x3cc6104eb78da2 0x25c40a4864914a6 0x16bc3af8547044e 0xf3453740f38c02) (w 0x944154805b178e 0x24e409e89390652 0x291c30081fb01e6 0x1f243de861d13d2)) (q (w 0x16bc00085470e8a 0x180632f8d3c81e7 0x14240798e9f1489 0x112465d4d3d8002) (w 0x9441ed8f6b12b2 0x34f449c813d071a 0x428480f3148a 0x34f630186389977)))))) (q (q (q (q (q (w 0x3cc5228cbb1d45 0x3a42079c5090002 0x32ee3c0855f0bce 0x3a42751c5eb1635) (w 0x32ec0794ef58abe 0x1a3c260801e9dfb 0x1cac77e85eb04a2 0x1ef44f5877b0f02)) (q (w 0x3cc2c1855f0f8a 0x3bf63e48c268983 0xf344ae80fb1c05 0x27b449e861d027a) (w 0x3bd43bd87611492 0x151c2608efd1976 0x3b242d780f30a12 0x320438440f381e6))) (q (q (w 0x10d417d82f3054e 0x26f43de8b208983 0x142607989bf0002 0x26f42fe87c51381) (w 0x1a2a590c0f30002 0x1b3c640c70b097a 0x1dec3c0872b1b26 0x157c59089ad0652)) (q (w 0x407989bd0a12 0x13e0ac804e81e7 0x132c2678519092d 0x94c22e86928a13) (w 0x200c44a85129643 0x144e425885314be 0x314c2c44cbb94b6 0x32ee09e8cba98a7)))) (q (q (q (w 0x38326c9cc290885 0xccc1c18b751622 0x21fc5f681989623 0x37a4618889d01da) (w 0x22ba5f6c4710a8e 0x322a701c16502d6 0x3682645c64907e2 0x22344498a5f10fe)) (q (w 0x322e1c18c8a9b43 0x2e8a77ac253053d 0x360428983711b8e 0xe1c0808a010e92) (w 0x1d247384dc78666 0x3c1636987069ce3 0x2914785c7c913d1 0x14d45634f0f8002))) (q (q (w 0x8c44ac891516ea 0x2562563c1fb045a 0x123c41281490cc2 0x10d45bf841113a6) (w 0x15b44b88649158e 0x160c30e87bd148e 0x449c87490a8e 0x4b46104f118652)) (q (w 0xb2c4ac82b9020a 0x2dfc20b822d16b2 0x38ca5bfc9390e92 0x217c4ac8375045a) (w 0x294c61088a1020a 0x274c24783330292 0x15b44b8864916fe 0x97430e87bd148e))))) (q (q (q (q (w 0x28540468b390552 0x1d242c183291e22 0x291407980011272 0x274a5bfcf0f0002) (w 0x38ce1948f4314b6 0x17e40bf81790961 0x14d44c58099012a 0x24540e681c900ce)) (q (w 0x7ec111822912b2 0x20443f288051c66 0x229c449887f112e 0x151c0808567111e) (w 0x407987490c3a 0x2f1c251867c82f3 0x4dc324820714b2 0x297c453817912e2))) (q (q (w 0x18742b3888d111e 0x4043a480010a8e 0xb9c4e9417981e6 0x18f44af44a38c7a) (w 0x31c154867d0596 0x14f4385489380b6 0x7e416986011317 0x224c0bf812d0572)) (q (w 0x2c140d28c950182 0x24544e98b350392 0x88c114898d12b2 0xd342098e3303f6) (w 0x225c40887e5100a 0x229c3de8a470f9e 0x151c0808567111e 0xca43a48a450c3a)))) (q (q (q (w 0x11a402d8d349127 0x81c52c8bc70cfa 0x224c4b881370c92 0x22344478a5f114e) (w 0x28542f6861d0ace 0x151c2c1855f02f2 0x3c3c0008a450e92 0x3cc5bf810102ee)) (q (w 0x8140c041798b5e 0x1d6c3af89ce840b 0x2a2c5b888ec8bdb 0x4043a48cba9127) (w 0x1d843de89ec966b 0x1f240bc8b7f8ef6 0x34d63e28a489977 0x5e4719c77b0ec2))) (q (q (w 0x296a65dccbb13d6 0x3c4644b8f0f8fca 0x2fb27a1c24106b1 0x52438481910a5a) (w 0xbcc4ba82fb054e 0x8b44128819086a 0x21c15441918652 0x14d41ac89190482)) (q (w 0x2dd444b8da10fca 0xccc0c8895d020a 0x151c2fe8ee3146e 0x187419480f30e92) (w 0x157c2c184990bd6 0x6460bc8cbb0f02 0x28645f6caa51279 0x1ef45bb81910bfa)))))))) (q (q (q (q (q (q (q (w 0x3b8a0c8c9c502f2 0x18742b387bd1e22 0x1d242a381910202 0x20920c8c17901e6) (w 0x256c43f822d0982 0x11c452688d5113a 0x191c1948b77146a 0x151c49d8aa5142e)) (q (w 0x6440bc8cbb01e6 0x301452d89d48983 0x2eb265dc8970fca 0x4f41c382410a26) (w 0x1dec4ea8dd10666 0x32ec2b48449180a 0x28140bc87490a8e 0x130408087570322))) (q (q (w 0x5e40c88c2701e6 0x11e423b8eec82f3 0x5e62d781788323 0x1d24586888f0041) (w 0x23b45b88a528043 0xa32260c1490c92 0x24ac5294cbb8c26 0x3a4c52f8ea89257)) (q (w 0x6044e98b590ffa 0xe6410d8ee7037a 0x11e45e04da18202 0x5244e94e9384d6) (w 0x1f145234ea992e2 0x3d361ea89589e23 0x294c44d888f16ea 0x18027aac547160e)))) (q (q (q (w 0x1e3470586e91dd6 0x3761f680dc9dd7 0x1da437b84211795 0xf0c2028abc9eb3) (w 0x392255ec22707a6 0x1ecc3da872d0df2 0x1e8436d881b0842 0x323c5d446f98f1a)) (q (w 0x323e0a982530dde 0x23a464789611035 0x87c37c86370c5e 0x336c4e98b1112b2) (w 0x19243238971148e 0x5e407985470c7a 0x2b124b0c0011272 0x56c468c8d11766))) (q (q (w 0xbc40408ef49767 0xae46c8827111d6 0x106a178c3dd1036 0xae2647c62f1632) (w 0x2d645988a53025a 0x229c33e8b0b0a5a 0x187c446888f14be 0x82c178895916ea)) (q (w 0x1f145238bb312e2 0x5e4079854713a6 0xbc64b080011272 0xf2440d8b0313dd) (w 0x18024b0c6cf0793 0x1e3437c87a10db6 0x18bc4b088e88df3 0x291c37c8bb38c6e))))) (q (q (q (q (w 0x25644b88e498f8a 0xccc1c18b110982 0x3cc2a382f10ebe 0x2602178c00102f2) (w 0x187c4b8888f0c92 0x25640fd822716ea 0x13462a384d117ce 0x2af44b886491b65)) (q (w 0xf544ac81050c3e 0x27a426889d3091e 0x1d242c1893905e2 0xbc6000817901e6) (w 0x1e824c0cc8d0579 0x126e36d84550936 0x18f43238cdb148d 0x4dc3248da09b67))) (q (q (w 0x90428186929b43 0xd4430086cf155a 0x225c52387e519b6 0x39244ac8b750f8a) (w 0x151c4e98da112e2 0xe6408081790002 0x2282724c0f305e2 0x2c3452d4ef59e1e)) (q (w 0x4f4787cdf90ffe 0x3cc17881011c92 0x19246d989709c93 0x88c4fe89589b67) (w 0x36cc5f381fb0a8e 0x291c55f8b5893fb 0x256430f8d9d1842 0x27f44b8813707aa)))) (q (q (q (w 0x27f608087491b66 0x2afe30f82111789 0x191c4b887ef148d 0x3d323f7c63d0c92) (w 0x274c09e8387157e 0x40472489e913fa 0x1d24000854705e2 0x134a178c17901e6)) (q (w 0x5644594e498f0e 0x23461d8b731e36 0x273a5b9c21f0bce 0x11347a94c3b980a) (w 0x388e3a48e711c46 0x3c6e4e48aa51249 0x8127a9c7fd0301 0x3b8c1784205826e))) (q (q (w 0x197c0844f5b8f8a 0x4144ae41098cae 0x18bc31b864a9ec3 0x3d9e4ae8a7712c2) (w 0x3d6c3bd87291622 0x3cc0bc82f10f8a 0x17f417841798a8e 0x35bc40d417982f2)) (q (w 0x3bbc24d42f18f1a 0x379432b865f126e 0x3c3a24dc81b0842 0x251a6b7c13d0202) (w 0x2354602897b92f6 0x30ec777c79b08e2 0x30ee0798ee316ee 0x30ee61d8c051e35)))))) (q (q (q (q (q (w 0x30244318e490ac5 0x1c6c32782390d32 0x1d245fe83ff04d6 0x223c32383330ebe) (w 0x23f444e8bf51136 0x11c42a38b6116de 0xf544b2469981ea 0x10a631b84288e37)) (q (w 0x218e55e8de312c2 0x1a6461086111bc5 0x1d24431871b0292 0x3cc3af8647138a) (w 0x1a641ac48639876 0x2af45d4893f0482 0x1dec39588631292 0x23545b088a10fca))) (q (q (w 0xccc4e287490a8e 0x1a6623880f31876 0x3d9a431c2090cf9 0x2a2c44d888f16ea) (w 0x1d844f68abd12ea 0x1a642a3877b0e52 0x1a6661d80f308e2 0x2dd447ec3d512a9)) (q (w 0x19242c6889b111e 0x278c55e87b712da 0x2ddc07985470d32 0x37d461d875f06c2) (w 0x1a662c1855f0932 0x226c4478b7503cd 0x259c0a486490b1a 0x151c55289dd157a)))) (q (q (q (w 0x2ea23dbc75f0f36 0x225c3f2872b1e86 0xf5448d8c8516ea 0xccc3a4834d0a8e) (w 0x1a643db89270ef6 0xa9234ccc3b01e6 0x2e8c12e805b0482 0x20143f283710306)) (q (w 0x151c2c688a110be 0xe1c09e83330202 0x246e2fe895c8f6f 0xf544b0c5fd13d9) (w 0x2afc3db86471236 0x1d242a3813d070e 0x26823dbc75b0202 0x151c30f8b750422))) (q (q (w 0x30144a3496d8c8e 0x270a4b6c96d07aa 0x3b8c3db896d180a 0x2afc47e47b78f6e) (w 0x1d242a3813d070e 0x273c5bb89e30202 0x1ede6028b770f6e 0x1d7c2a38ef50b19)) (q (w 0x1a643db80f291fb 0x2664552892081e7 0x225430d85668d33 0xd5473888530fee) (w 0xe1419987490a8e 0x1fde1228dc48f6f 0x20bc44d87b716c1 0x151c0a1814b0042))))) (q (q (q (q (w 0x16323dbc3850666 0x2b8c0ce496d970e 0x3b4642894f0bce 0x5243db810507aa) (w 0x9941c2896d025a 0x27142a386470d32 0x1a661998757069a 0x1a623dbc14b1d25)) (q (w 0x1e9478f469981e6 0x2fd40558385066a 0x2d84450889d10be 0x11c43ab854711aa) (w 0x2d82055c0f30d32 0x212c3c38a5f051a 0x151c1aa8e711c46 0x15a2146c7570e92))) (q (q (w 0x22545b085671976 0x151c425885314be 0x50c0a5828c8d33 0xd52146c333070a) (w 0xa3452988a10fca 0x191c19987570e92 0x2ddc4aa428d870a 0x268608283d50f0f)) (q (w 0xa32545c7f706a5 0x27140798d9b1342 0x3a2c490428d8156 0x2dd24cfc99f1332) (w 0xd543c38853112a 0xe14199874907aa 0x253c74589548f0f 0x1e1e2a3878692ab)))) (q (q (q (w 0x2552499cb771265 0x24cc3c3810507aa 0x3cc055828d133e 0x3c7c1fb8a8a8157) (w 0xa36199885f0fca 0x214c14788951cf5 0x1fdc1ab82910526 0x21644178f1f07ee)) (q (w 0xccc3a489c50042 0x2ddc4f1402184ca 0x27ec3978be0851f 0x1e404187791146) (w 0x158c2f384490336 0x35a45268c0913ba 0x259465b88971142 0x25b40968149051a))) (q (q (w 0x1d5c3a4834d0c8e 0x8e40768265124e 0x1edc4e281051292 0x151c1998993070a) (w 0x3cc055828f01ea 0x8434c8354851b 0x2714323896d0286 0xe143db87570e92)) (q (w 0xa3413285470666 0x3cc0558993051e 0x2ae60289248043 0x1dec5bb8767139d) (w 0xa3e29a8c62851b 0x2722146c0210519 0x1e043bd85e70ece 0xa3401080ab1dde))))))) (q (q (q (q (q (q (w 0x2ae1e984068043 0x84146c5fd1279 0x1e1e5528a188d33 0x1d8440e47f78ec2) (w 0x1dea451c1050ef6 0x7ec33e47f78fee 0xbbc6294933886a 0x1014425843514be)) (q (w 0x89c1e9883906aa 0x2f04096814912ea 0x30f4238833304ca 0x1d9c77289a913ae) (w 0x1fdc3bd874b0ec2 0x3cc2a386991146 0xbbe0108749069a 0x1e343d8852510a9))) (q (q (w 0x8417789608d33 0xf3c5498f248043 0x1e6c3bd872b07a6 0x26b2177c02101e6) (w 0x8417787f7918e 0xbbe10c8b9a8043 0x10b2451c2191d71 0x15041d848c7873a)) (q (w 0xbbc484869d065a 0x1f843fe87231366 0x4f41328b2912da 0x13a62748a528763) (w 0x3a3a269c43909a5 0x1b3c345868d07a6 0x1dec1a6872b1213 0x22fc1d8495581e6)))) (q (q (q (w 0x151c4dc89ab027a 0x1d8c1e786470eae 0xf3c4d543b18ece 0x841d88391117f) (w 0x379c4aa877b0ece 0x6f21d8c0f312aa 0x1d5c09b865103fa 0x267e17b837692ab)) (q (w 0xd843af84371669 0x239e41b88e69343 0x26ae09d88970fca 0x275c0d683911341) (w 0x1dec3b087671352 0xec61d8802101e6 0x1d241998d8106e1 0x1f941a849a1827a))) (q (q (w 0x1fdc08089a09517 0x270c1d182650fef 0x1d2c3b1876713c6 0xec44c989d90ef6) (w 0x1ea2010c0f30042 0x23ec2c6869d06d2 0x396a079c89b117a 0xf3c4dd43a38e92)) (q (w 0x1d9c4e883a30763 0x151c36086bf0e96 0x1b042a3864701e6 0x29043a586bf0d7a) (w 0x27443b18a310ec2 0x844f2877b0ece 0x3ce37586688043 0x3a3a35ec7571669))))) (q (q (q (q (w 0x1a2c34683d3079e 0xa2c39586cf11f7 0x26ee64389209343 0x276636783291901) (w 0x1cac2c1855f0bd6 0x26844dd8c870f02 0x1dec395855f0f02 0xa2c1a689089343)) (q (w 0x191c1088ee89377 0xf3c3b089c119a6 0x1cac4dd88bf0722 0x144c1aa48bf8ece) (w 0x1d2409e8333070e 0x27645da49bb8202 0x26ec4c88ae38f02 0x10dc3a5872b0abe))) (q (q (w 0x1dec4d088bf0ece 0x157c5718de69377 0x268445f89bb0e56 0xb2c12d48bf8ef6) (w 0x249c5528bb49343 0x1dec45f872b0abe 0x9941c887f69377 0x1d8c4f184370e96)) (q (w 0x1dec3b388bf1386 0xe1c35e47f79376 0x3b4707817e8d7b 0x9446ca835f00b6) (w 0x228440286bd135a 0x1fdc4c9864714a6 0x27b44e189bb027a 0x1d843b38437117e)))) (q (q (q (w 0x1af63bd872f0e96 0x1dec3c0872b190d 0xdc434b85fa8fef 0xe1c1d188591136) (w 0x4f43ad85470666 0x1dec3b389d10762 0x1fdc49a8b771462 0x1af436086bf13ca)) (q (w 0x1c22010c55f0042 0x1a0c48443a38dd6 0x3b3437b88388763 0x256235ec3d3080e) (w 0x1afe563822d0c3e 0x662360c3cf1379 0xbac33447f780f2 0x1a2c36e868e917f))) (q (q (w 0x3d542688ea88dbb 0x28cc49c83b1157a 0x191c3d18021069a 0x134435e8a4689a3) (w 0x1a3a268c0211466 0x1ab2484c45d04b2 0x1344360493580a6 0x14b459844d18042)) (q (w 0x100c1a38e888d83 0x13463e084d09377 0x20e44e8c6ed164d 0x294e1cf842c9463) (w 0xf0c41c8b6b13a1 0x2b1e18e82a693a3 0x2b8e19981491255 0xf0c41c8b6b15f1)))))) (q (q (q (q (q (w 0x1b0415c4af98d9e 0x2be451b46c18cfa 0x13462688b3193a2 0x2d8650883cf0761) (w 0x2e1e113815b18fd 0xbec29688a71265 0x2dd4381870b111e 0x2dac36786470c3e)) (q (w 0x2dac57d49338a8e 0x20e41e18933148e 0xf3c4de83d512b2 0xbdc38149338042) (w 0x2f863678b9b958e 0x79c18e808d1072 0xf541e1879b1286 0x250e3e0893283cf))) (q (q (w 0x24f441c831d15f5 0x26a2490c3c31242 0x2646094afb95f6 0x284c4b38c13839a) (w 0x21c0468e451222 0x204452f8a4f17c2 0x187c5ba8897111a 0x2af416b81050a8e)) (q (w 0x435a8b6b15f6 0x79c1ea83c31072 0x1ad44e289431242 0x79e26889330002) (w 0x23441c831d1735 0x26cc491898f1526 0xf3c1e1879b03ce 0x134449980010d6a)))) (q (q (q (w 0x25c432486be83cf 0x235235fc547044e 0x2d0c1aa48d588e2 0x9941998069052a) (w 0x274c65283011982 0x291c0558c0b086a 0x1d2408286b711aa 0x2c9a14ac9bd0d7e)) (q (w 0xc7446ac43505f6 0x26f435f8295134a 0xf541e7883912b2 0x24e40f384d10786) (w 0x1acc00042958042 0x79e26881e7052a 0xa5644b88051145 0x191c274805b1b8d))) (q (q (w 0x28e4080813d070e 0x2afc4ac44d18eae 0x191c77344e98fde 0xa2c1d846bf83f6) (w 0x841e78a330763 0x274c4dd8a728fdf 0xc742688ac71dee 0x291c3f789a51742)) (q (w 0xf0c1e789bd0d7a 0x28cc50a81e707a6 0x3afc1b844d18042 0x274a3f7c7130e1e) (w 0x4f447e491193fa 0x1d2408084e911fb 0x2dd2274c13d0a8e 0x1d242a38abf1356))))) (q (q (q (q (w 0x20e416b81771952 0xf545ca8959137a 0x79c51c8a01079e 0x1afc4e949218042) (w 0x25c4202843513fa 0x79c5ca83d312aa 0xf3c4de83d512b2 0x1afe1e18021063a)) (q (w 0x2c5c0fd812d0379 0x23f44e9895597ce 0x23f427484a291fb 0x1afc523878d080e) (w 0xf545ca883907a6 0x841e789bd03ce 0x128c1c389108947 0x13443ad8921134a))) (q (q (w 0x841e789bd03ce 0x1ad43e08b308947 0x3444444d18002 0x2392274c00f0012) (w 0x100c4aa46bf9516 0x2446426835091fb 0x186440188950025 0x296c425885314be)) (q (w 0x1d043a885470666 0x4c55f89448027 0xd841ca813d086e 0xf545ca87410a8e) (w 0x1bc46c84619879e 0x25164d489911243 0xe8458b812d157d 0xbec4e0895d13ae)))) (q (q (q (w 0x1d0436787030de2 0x29042894955972a 0x18f41588351138a 0x1d043a883a111fa) (w 0xac62018b17025a 0x18644a2831d12a9 0xf4c26885471072 0x1f041e783d50786)) (q (w 0x20e2251c1e70946 0x2a4c19487030dda 0x273a268c79b1372 0x4a289c3291462) (w 0x4e0808361086e 0x144c15882710d85 0xf0c41c831d0026 0x79c268810107a6))) (q (q (w 0x12644a18b610d66 0xf3c49980010946 0x1a341658f2483cf 0x128e36786830563) (w 0xa2c35a84d193c6 0x843e089e88a27 0x11fc079461983ce 0x140c61c894c81e7)) (q (w 0x1a2c129846709f6 0x278c36786831752 0x144c4c984990d66 0xf261e484288d87) (w 0x2cb247ec3891cbd 0x270c46b82b90596 0x159c44b87e511fa 0x2c841e48949020a))))))))) (q (q (q (q (q (q (q (q (w 0x23416e86cf0c22 0x1d043cd8547124e 0x27742898993135a 0x4361861913da) (w 0x79c2af802113d2 0x25942c382d891af 0x225c75b8805196a 0x159c12080131292)) (q (w 0x1b3c3088c2d0792 0x235c1d0810105ba 0x26b43a0879b0a8e 0x1e344ee85131326) (w 0x4361861913da 0x79c2af802113d2 0xb6629c83a28027 0x1c0438184b5117d))) (q (q (w 0x1a0c34588490dda 0x1ae435a89dd13c6 0x12fc15143a38d9e 0x2774381870b19e6) (w 0x21241e386b3062e 0x3dac346868313c6 0x1b3c1d1899304a2 0x840f389e90002)) (q (w 0x1bac32540138026 0xb2438140218dd2 0x123c57141e78dae 0x25c40f38d9113a6) (w 0x3b3c775863d07d6 0x160c3c68e0b0dd2 0xe8e3758e068547 0x323a1e4c2eb0e05)))) (q (q (q (w 0x321449e82f107ba 0x160c3cf8c2d0202 0x12fe3d087490a8e 0x186640d83dd1241) (w 0xf22361c6f30e01 0x180466d43c985ee 0x235e163870a917f 0xac6367872b0561)) (q (w 0x13cc0c849218ef6 0x2a9c56485f3066e 0x112431c8e7115be 0x2d6410a86931d6e) (w 0x256412082451466 0x186461686110546 0x151c2af878d155a 0x1d245008a390d9e))) (q (q (w 0x3c446d98013072e 0x1a32151c9bd0026 0x3c42499cf25058e 0x4144a1c9590c32) (w 0x28544de80130546 0x1b0c47442a39242 0x29dc31b862f1a92 0xf7440d8f250e62)) (q (w 0x2c444ac43dd8d9e 0x151c15189d307ba 0x24844de8a150026 0xa8c49089a48547) (w 0xf7618482bc8547 0x226c4478b751285 0x4c2a38db3149a 0x24844de84a31466))))) (q (q (q (q (w 0x7540ce46378546 0x2564096821f0df2 0x2f0449c8971148e 0x322c13287c51622) (w 0x18dc4e98333166a 0x128c5198b5908e2 0xe5c5008a390a8e 0x17a44de89a50026)) (q (w 0x12642c189210abe 0x10543c442a38546 0x19410b8d26872f 0x10563ff88a2842f) (w 0x13a632b865f09d1 0x17a63d087311e49 0x163231bc7c50025 0x1740c246c396e2))) (q (q (w 0x250e3ad8ca080bb 0x1a424a2c3b507bd 0xccc706494d8596 0x1bde37b823c92ab) (w 0xd4a287c0a10a1d 0xac28349678486 0x29628680a48057 0x2fba283c6531c41)) (q (w 0xcfc63d450d8bb2 0xcee3af833a931f 0x3caa4d5c7431d65 0x1d0c47e49b38bb2) (w 0xc263b8830891fb 0x27c221ec43d1971 0x10e422749b98cba 0x1b1e35a86c6889f)))) (q (q (q (w 0x39424ddc76d1889 0xe445af49f18e86 0x284e3ae8f1e93fb 0xcd2545c43b1d75) (w 0x16ec79143358eba 0x24763af891c9527 0x3b9a4d8c5cb1361 0x1d6c6154aa78b6a)) (q (w 0x2b8e3af8cd09593 0x23d257dc75f1e91 0x1f1477e48f58e8e 0x64621d81909643) (w 0x193a21dc14b113d 0x1d743f7464f8eaa 0x6f62da81bc8fdf 0xb7a02cc6ed00b1))) (q (q (w 0x16d4783426984d2 0x185e209861685bf 0xb8a44fc0f919f1 0x16bc26042e386c2) (w 0x25b63af896c8983 0x281a495c75f1255 0x16fc4fc41ff83fe 0x8ee21c823a93f3)) (q (w 0x16221cc3851425 0x1d74134405985ee 0x227e2e0889e84d3 0x1302171c7a305c5) (w 0x3d6442444c18ebe 0x284e0358d76940f 0x2f1455f86111ea1 0x1ff453283710e26)))))) (q (q (q (q (q (w 0x151c09e821b1bf2 0x2fb4009838b04ca 0x1cac5da4abf9432 0x2afc24c8b278ef6) (w 0x157c51b89a913ae 0x1c4c6104abf8bda 0x30142fe8abe9663 0x3c6255fc2a316ee)) (q (w 0x18dc55f4b3587e2 0x2d0e2af8b26957f 0x9745644b5f8932 0x2dc628c86a696c3) (w 0x17f45cacd6f1381 0x2dcc4ba4b9b8026 0x4a5b9ca19127a 0x2dcc48d4b95972a))) (q (q (w 0xe0c5cd8b110982 0x3b8c2fe89c10666 0x246e0098abf0a8e 0x2dce29c86f30e11) (w 0x2afc76486371235 0xe0248dc5af16be 0x3daa55fc7290e6a 0x12fc45f82410a06)) (q (w 0x1e343b686cf155a 0x4c4de8399148e 0x4c3e289390b6a 0x12fe48d89390b6a) (w 0x2d7e2da8d6f0025 0xa8c25f8da112e1 0x2d7c4e985b50026 0x12fe48d89bd1272)))) (q (q (q (w 0x4c3e288d1148d 0x12fc0ad82a31236 0x2d7e5d98aac91a3 0xa8c5cdc637148e) (w 0x274c2a38b1112b2 0x246c00989bd11a2 0x246c788801291a3 0x4b445386c09623)) (q (w 0x187c5ba8c21111e 0x105c5ac861912b2 0x26f43a48547011a 0x25c4009820b0c92) (w 0x12fc48d89d311a2 0x24aa105cb110546 0xccc1f881490706 0x285460f8a4c882f))) (q (q (w 0x2ab41058a330c22 0x1d2415185471616 0x192420b89d31622 0x4c4de88d112e2) (w 0x3bdc0e5420b9236 0x133603c84cc897f 0x24e2360c8c30d3d 0x180463248c39d3e)) (q (w 0x1302495c4d511a3 0x123c0098d4b1662 0x255c4e981490b06 0x25c448d820b1622) (w 0x2c4450a892b0983 0x1392585c91b0416 0x2ab4157888f0c22 0x28cc1328bc910b2))))) (q (q (q (q (w 0x25c4585863d1c16 0x274c3c680131256 0x28541058b1112ae 0x24ac50a44e59236) (w 0x1adc5038a329257 0x1c3c44788609663 0x226c44e8bf50d3e 0x28cc23882651286)) (q (w 0x274c2a38b31140e 0x82c5888957091e 0x246c260891b0b06 0x2cd463289708983) (w 0x28cc23886b704ca 0x1394260863d1c16 0x274c3c680130a8e 0x246c1058b1112ae))) (q (q (w 0x82c4958b108983 0x19244b844e59236 0x139648d8b0b09ca 0x255c4e9813d1185) (w 0x1804763862490c3 0xf6643583d90f1a 0x255c24782df1185 0x4c1ec89710b06)) (q (w 0x82c58884c1134a 0x3c7455642df9236 0x28cc23888930e26 0x25c416f863d1c16) (w 0x2694272886107b2 0x246c4ab89d30982 0x2c443c6820b0026 0xf66107818085bf)))) (q (q (q (w 0x31f2260c7e70ff9 0x109c48d89a512ae 0xb7c588820b0026 0x274c1c688c289cb) (w 0x2c4416f84e512ae 0x82e48d80130416 0xa1216fc24506ad 0x3ce07982d905d6)) (q (w 0x1322105c5af0415 0x1f144ae44e58092 0x218600983db01f6 0x2f02435c7c51279) (w 0x4f43af8abb0e46 0x4c430886a9127 0x82c2d782a30b5e 0x18da430cb43154a))) (q (q (w 0x21864308a470b5e 0xbcc16d48c38bfa 0x180c3da491b9d9e 0x28541768d491257) (w 0x1bc435b87030e02 0x18e4176892a940f 0x29dc36784d50e06 0x1e3442486f107b6)) (q (w 0x3dbc036870689ab 0x2b2428184fd105a 0x1cac3da863d0c02 0x2cd44b88e1d0842) (w 0x281c26a8a1508e2 0x1bc448d8a3304ca 0x29dc4e98c7d1092 0x151c2af89570d9e))))))) (q (q (q (q (q (q (w 0x16bc00984270f1a 0x263c63b817a80db 0x1c3c34f417b867e 0xa8c03689a48c73) (w 0x1b646185af10c2 0x19440a486c31d5d 0x1adc63442a38ebe 0x40470a46c384ca)) (q (w 0x2e543b082f090c3 0x3214602822510c2 0xbc61058013084e 0x3214178849b10d5) (w 0x2702178c0130416 0x2c7424dc10110c2 0x160c17885eb1636 0x82c00984270abe))) (q (q (w 0x105c602822485e3 0xd9c32480131246 0x126a112c20b05e2 0x89400984270bfa) (w 0x89655285af0416 0x2d0a178c5fd1431 0x1ec2204225844a 0x19b44ed8d9508ba)) (q (w 0x1b4112820b01da 0xd9c3e282f086cf 0x126474843678026 0x1b4112855f06ce) (w 0xd9e2d68780844b 0x2e6c0364225844a 0x894105810512b2 0x3a7c5af8a6e882f)))) (q (q (q (w 0x105c4de8637148e 0x16bc112806d0416 0x16cc3e5801280db 0x1ad451b401380da) (w 0x1ce41bd420b9352 0xa644fa42258e56 0x105e3678a4b05b6 0x111a24dc08d1659)) (q (w 0x16ce006800f0012 0x2c6231bc0770881 0x218676786e903ce 0x21ae102813714f5) (w 0x602461ca7b0301 0x18c421f45918b22 0x117c6a249238c56 0x1a2c4998703130a))) (q (q (w 0x1602495c6830d9e 0x11945e88933805a 0x276e1698a82931f 0x352503c6831691) (w 0x29ee05c81f70a36 0x2aee315863111d1 0x2002585c2ed0579 0xc7477b4b119d0a)) (q (w 0x328c1bc81cb068a 0x2c7613c87710816 0x23e2596c6db1505 0xaf247cc4470886) (w 0x4445014b318596 0x1d8e3b18b4e966b 0x2ae2575c4ed15d5 0x3c2204ab98b82))))) (q (q (q (q (w 0x2d0e232845f001a 0x2d7e1d0839913d1 0x163201cc0391515 0x4ec02e4a8b8a8a) (w 0x1e3c2a981b280bb 0x3b463541b38c6a 0x191401c4b958c6a 0xdca01cc58d0b1e)) (q (w 0x13743314373827a 0x15342c64b9b89b2 0x2ed62a78f269767 0x97e1fe825f16c5) (w 0x34ca1d2c1550749 0x100c3c443fd8102 0x23474388388f13 0x2f864f48939134a))) (q (q (w 0x352423f84cd01e5 0x2f82079c62b1576 0x1e0450a89e90762 0x16e42dd85ad0f8a) (w 0x2ab21d8c34d0b6e 0x3ce430828b01e6 0x285407984171349 0x16ec2d68939148e)) (q (w 0x1e041d885b70b72 0x2aec55640f38b5a 0x1bbc59143b18f9e 0x2ab43158abb1a92) (w 0x28543e284cd948e 0xec2430c5b90b6e 0xec64f489a50652 0x2f8621a82f31071)))) (q (q (q (w 0x67c2bd80531cc9 0x2fbe5b98aba97db 0x5d40298bed0512 0x3b46094175833e) (w 0x7a405680af02ea 0x216442e880b102a 0xccc1ff814906ea 0x2d6451c858313a6)) (q (w 0x256412e8abd12e2 0x2f84118891507aa 0x2b6194808d054e 0xa9c05682711071) (w 0x27144d28329011a 0x17a2056c9e91272 0x20e45f786cf07a6 0x15ea0bac3c316d6))) (q (q (w 0x23ac5018c2f021e 0x20e42178da88bd3 0x3c4c47585e917db 0xa2c0ba45e9974e) (w 0x21844f484cd015a 0x19bc33c86750b5a 0x16dc50a85bb069a 0x3352079c0f30b72)) (q (w 0x2cec08e8a0300f2 0x116473986990e5a 0x154c00644cd908e 0x2a0c2bc8a030db6) (w 0x211c2668abb1e26 0x3ca266c0ab08b2 0x252c59d40f386ce 0x28541b3c6cf08b2)))))) (q (q (q (q (q (w 0x4c49c8ae90b5a 0x3cc2db85b90b76 0x15e2079c5ad0f02 0x2cb2337c62b0aa6) (w 0x197e32f86011576 0x60233ac2651651 0x4f419982650982 0x1ffc58688fc8cf3)) (q (w 0xe8409e86998302 0x189c33e46db81f2 0x162c29a8a5f114a 0x28541188471122a) (w 0x109c14583b115b2 0x25644b882010c92 0x133450a43b187aa 0xec44d283850fc2))) (q (q (w 0x25c43248a330292 0x197c7178aba8763 0x274c1d88413155a 0x1c441aa43b1878a) (w 0x2c3452f858d099b 0x32d4313c7ff0ffa 0x4dc07c8333070e 0x6c123465f8c92)) (q (w 0xab41d68351038e 0xdc4170865f0802 0x202c5868a651e2a 0x19e40c087ff0ffa) (w 0x274c09e8333070e 0x24e407c8211078a 0x23fc40f88650762 0xf543e689591202)))) (q (q (q (w 0x1e8c079879b084e 0x2c2200dcb591466 0x163407689590a8a 0x2dbc1028cb5038f) (w 0x262474e885d0ffa 0xccc09e864907e2 0x37a460a8f6a848f 0x297c1a88a910482)) (q (w 0xf643ff87fd161a 0x1be2170c13d01f2 0x25c417089590c6a 0x2c345484247848e) (w 0x3e465a886b0ffe 0x6e35e801a85c3 0x18644b882e112b1 0x91c4e98db3117e))) (q (q (w 0x28cc4f48d6d16be 0x3b41b3424796b2 0x11c43888a1506aa 0x2c345b7858b0b1a) (w 0x524476885910ba 0xeb61c183330c92 0x2c0c15e86d70e05 0x1bbc3da84210832)) (q (w 0x25c4300898511d2 0x23a21d8cd6d075a 0x1cb43778abb0c1e 0x35b43c688550f6a) (w 0x28cc5ac83b08cbf 0xec600d89e901e6 0xc34383853b1229 0x1b5c436842b0592))))) (q (q (q (q (w 0x106421c82bd14ca 0x1bbc3da83eb0842 0xec44d28aad1576 0x25c43008383042a) (w 0x27a45198b59075a 0xec66b680f30036 0x393440d86f114e9 0x25c430083b112b2)) (q (w 0x28cc4f48d6d075a 0x6c123893916b2 0x146c383424781e6 0xec64c2841a875b) (w 0x10866b688bf0eda 0x2aec37783ad16a5 0x2c6461b86d70592 0x108437cc76d0f1a))) (q (q (w 0x91c4e986190576 0x91e00d834d0b06 0x2dbc2c584691eb9 0x1086540814910ba) (w 0x18f476783eb0706 0x1e34705860112e2 0x107437c47cd9ada 0x3b3c3e6881f93a6)) (q (w 0x3cc00d89e9048e 0x3e410886988037 0xe2434c42478712 0x162c34b89aa8f9b) (w 0x2c3452f8b2911ba 0x91a42ac3891096 0x3b0c74d4861827a 0xe2419986b504ca)))) (q (q (q (w 0x195c57887b490cb 0x104c70c8d6d087e 0x297c5458b08887f 0x3a9c46d894901da) (w 0x1d0c3a88e9b113e 0xd9c07687cc90d7 0x81c43586b313ba 0x1f360a486490712)) (q (w 0x11c44ee808d1599 0x236c52f858b08d2 0x52432487510eee 0xd9c07688fc90d7) (w 0x264a44fc6b313ba 0x1ddc43588db0cea 0x21543e68927113e 0x1d0c3a886490292))) (q (q (w 0x6ec1ef47cd8712 0x1cb4315860f13b6 0x206c70c87b319ba 0x1e346b6858718a2) (w 0x337437781e690d7 0x30dc20c862b057a 0x25942c38c5110d6 0xd3457c89e30f9a)) (q (w 0x19f20f3cd6d0f1a 0x1f36308879f1bba 0x1ddc47188ad155a 0x1e7c4fb8662913f) (w 0x1bc455687b50c56 0x2b6421788390cc7 0x1bc444f48bf8652 0x1ad41e1883916d6)))))))) (q (q (q (q (q (q (w 0x80445f8a531322 0xf144b189470c92 0xf543a187510b06 0x227c1e289ce913f) (w 0x1db4084489f83ce 0x104c41c8b5b18a2 0x79c44f8d6d0213 0x1e7c16483ac913f)) (q (w 0x1bbc61b8b1916a6 0x1db43c68cdd0836 0x1e6c3158aae917f 0x107445f48ff8f46) (w 0x35b42c188ff0836 0x79c44f89c30eda 0x106c20f886a8837 0xd340f3889f1386))) (q (q (w 0xfac1c4842083cf 0x161c4b2863d1d9e 0x1e3470586bd1ada 0x18ac45f441b83ce) (w 0x2c6420e89db0843 0x1af42c3841b1386 0x1f2c0f38ecf1c16 0x160c3c68d6d0036)) (q (w 0x71c0c0401b81e6 0x21743fe8b6f196a 0xe1c1038f151d3a 0x11c444c41c78292) (w 0x2b43798a150f9a 0x28cc32386111576 0x15146738a0a815b 0x21745b7858d0e22)))) (q (q (q (w 0x2ce20f3c1491502 0x38c2bd441b811a 0x38e3c785530c1e 0x64c5018273054d) (w 0x22666f9857b021e 0x97405486f305fd 0x217c40b837503d2 0x163436a88a111d2)) (q (w 0x226439985450f42 0xa2c21a80ad01c6 0x24e40a48333084e 0x20e432383ff038e) (w 0x256410083c316d6 0x285240bc97107aa 0xe143f0889982ea 0xd3440b889f934a))) (q (q (w 0x25c40a48a330c8e 0x5241a6889e902f 0xa9c0878636913f 0x18de2bc8df30af6) (w 0x18dc47fc73314ed 0x20e440b82f3015a 0x5242c18665084e 0xf544ac82010516)) (q (w 0x24e4519889f0652 0x291c32383ff038e 0x25c4079801b160e 0x3e43138180838f) (w 0xccc09e83870422 0x7c430681c28c4f 0x43c22080bb03ee 0x2ee2bc8df30af6))))) (q (q (q (q (w 0x189c49c82270869 0xf0c4ac840516d6 0x191c58383d507a6 0x6c07981c7148e) (w 0x285402d8c06838f 0x8cc07c8c75054e 0x4b44ac89711272 0xa7c01885808c1b)) (q (w 0x6340c488eb015a 0x2c5c096860d02ee 0x109c1458be704e2 0xf4c20188391466) (w 0x256410083c316d6 0x1332056c97107aa 0x2c3452f858d14fa 0x3a84266c7ff0ffa))) (q (q (w 0x24e477c813701f2 0x1e7c4f7460d869a 0xf0c5b588391576 0x2b246c6858a8c6f) (w 0x12c443f887b113a 0x11c435b80690a6a 0x245431b85e9142a 0x26943068ba70462)) (q (w 0xf4c4ac8403015a 0x25c4519864707aa 0x2c5a056ca47160e 0x12fe2058271097e) (w 0x17a61e18b6b1072 0x2932266c4cd0301 0x2c3452f88e70e22 0x1ac0c387ff0ffa)))) (q (q (q (w 0x245240bc21101f2 0x205c44c4415882a 0x3e410884cd0276 0x28041a689391df2) (w 0xb5c1ea89591472 0x2e9a40bc9a51072 0x17a440b4899844e 0x71c4e980ad1132)) (q (w 0x191c58380f31466 0x23a2056c01b148e 0x2ffc3cf851901c6 0x38e381870918de) (w 0x79c42e88ad0f99 0x191c1ff83851502 0x2fcc29186b0838f 0x3a2417f82310e72))) (q (q (w 0x1dc4201827f174e 0x269430681c713a6 0x19944b8820101c6 0x291c3238b070b06) (w 0x2dac1ea895907a6 0x38e41c86ed0786 0x2c7449c862713a5 0xd3449541c7957a)) (q (w 0x256407181c7838e 0x291c3238b0707aa 0x2b600d80f3015a 0xe8409b80f90999) (w 0x1e7c4f7864a81c7 0x11120f3c62b0c62 0x15ec2c085551c7e 0x3b4120847b03ce)))))) (q (q (q (q (w 0x52442a835506a6 0x1d0c1b083330712 0x79e4ba85831ca6 0x15f4396873b06f1) (w 0x6340c4829f1a36 0x9c40af8b1702aa 0x79c4eb8be70806 0x257410080e3127a)) (q (w 0x394c1ea83d31072 0x79e19489750b06 0x192a1a9c1490ce9 0x18ac31887cd0de6) (w 0xd542a28ce688f7 0x339a2f4ca7d0b1a 0x51c5f688e7185e 0x2e9c23d85e9025a))) (q (q (w 0x25745b582d70402 0x29041ea83c31072 0x297c47287e51412 0xd4c4eb88e3115a) (w 0x1d0c105877711b6 0x28dc0f389a914a6 0x3cc2c18e5312ea 0x22ca0a3c9d10f82)) (q (w 0x9c458b81651dee 0x84436d89d7160a 0xf4c41c895d080a 0x2af4194893d07aa) (w 0x3e409d88e683cf 0x89c47f80ba8c1b 0x17a4096860d127a 0x26a45048a410e86)))) (q (q (q (w 0xf0c07981e714a6 0xf4c20283d512ba 0x1f0441c82d7028e 0x236c52f88e50fca) (w 0x246429d87068177 0x11ec32582130de6 0x2ec31586310f3e 0xf544ae883901e6)) (q (w 0x22b43e083c316d6 0x11c47a240bb91c6 0x14ec29c89191432 0x1e7c32586f30e0e) (w 0x3a9a23dc62b0c62 0x23943f280f90c1a 0x32ba2f4c7430eee 0x22644eb88fd01da))) (q (q (w 0x19cc23d85e9127a 0x1f9444080bb0ce2 0x82c3bb88e511c6 0x28245208743146e) (w 0x51c0f38a531352 0x2dac1ea895d01e6 0x1f0441c82d70786 0x51c0f3834d0946)) (w 0x2c1c05680f30f82 0xad8036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(9,16979255381),(13,77078356169945376059220021),(15,106115020169352),(16,1076487319165960318),(21,108313439338637),(28,465525886129805328843568571209341848330244),(31,1148524020133961897),(32,1148544913472233631),(33,128450951049373550557331463),(39,9297875169613139968124),(44,72241213829253783685759111),(46,693273021577830168732083888135),(54,139096274690133),(55,178283314408939000453610389508),(78,62871559003799854209179781),(82,130302598054029),(85,140204712665279),(86,76473708648580485690875957),(89,609136019684333933426262737056),(100,9371815253445391384600),(101,981897982156111924),(103,53199193144132843315757192),(110,14905446628856175190060),(113,20106966993339410438435298285250125849),(121,139102515830871),(123,14942159953224739758086),(127,140203236540614),(129,1144020416680919092),(131,76167972019532010070442038),(132,9408979000460735406134),(133,9150292209824074612856),(144,99517748977797),(151,693273021504043187489376247827),(152,14647012062339038109700),(166,102763306875727848229453844),(168,212945636025492529259076435972),(169,9150301217023463555192),(175,855784545856987271),(186,626472621138436831148112150648),(188,51081027056884454653599809),(189,77078171409751417705103480),(190,93996048654502607250948104),(200,262474421489161483201370275844),(214,1144053406526062644),(217,9335052420825128099997),(219,9224371956933029240979),(222,2393557092255555536847344857432084),(227,23112760247155821836598985181059820951327404892189),(229,9150409306713055330424),(243,42208120793696740983980772531215458357),(247,122607224676495),(255,389300641935232441916208542080267184160785),(258,693273021577870709375000322068),(261,9371981909726180876393),(267,17281748958198159534392938140816015377),(270,6896467450618365889233619794960466),(274,124807321936022),(277,114362431176869),(284,15089819494550180372486),(285,312048047561845286035970809474571681425499417196249094),(286,130857387352239),(287,623987674226953477861527462021),(291,36573252918026623925821462),(292,1135026966690889852),(303,767561212105392368128467787817),(304,106111194005532),(307,32702415028987521927355516847590023453765615820804),(308,886458763716739079472035536943),(310,59488916131983744046680402108340305926),(311,93096623153727417405054996),(326,136899399237656),(327,99135754527523827859398673),(330,103064173001328230823788561),(337,314463369556620906451144327199),(341,138550545686580),(343,140204712902852),(344,139104798277800),(345,1806001728584532012),(348,1148518521837527190),(349,105565197295772),(350,12483674284),(364,127007486189744),(365,17114652838),(366,1148538864144449600),(367,762606125114837128110189740037),(368,19608019702233995831483512048064897049),(369,77075773310452154306338839),(371,1148555358832697527),(375,84628054252205135909535761),(376,136902620463176),(385,14905446628855839596585),(386,14610298719827592028177),(388,127008761110703),(389,140204511649982),(393,1035947774888738918),(398,106115355779241),(400,106115355779217),(402,139102180974737),(410,108202919607636518030991401),(413,11437373169657520111635),(414,76169742915970285777748092),(423,138548666638360),(424,1387139475112755220),(425,8376890210369236453171560085528607),(429,136905774579798),(435,1139529467276370068),(437,11437260579666835849238),(441,819741999438700567),(443,104465886920854),(447,1107989974220185750),(455,819738703185846329),(459,1040432130780553366),(465,1108012517094449353),(466,1040432130579177619),(469,77078245480481431196590214),(470,1071986468653228208),(471,76167787439489182427676696),(472,77078356160937077293695134),(473,15237560078127449128986),(480,106113543676049),(482,140204712665271),(484,15839125671),(491,9408830389920510238877),(492,693273020766173422891324063764),(494,9076838540036319666348),(497,138551351476380),(500,11474397262193998839828),(510,9150346253019401756792),(513,106115691372716),(514,106115691282591),(515,140200686117036),(522,8438096456904337566030303368257556),(523,140204712976553),(525,905329639316308121),(528,347130055577666355823783019781506798436416),(532,9335047910077265846336),(534,11274756136),(539,1491011),(540,11437445230550093045801),(541,257522661258232989104866779143),(542,32039670540121858879045636),(543,77078356012306741698224168),(544,108311694327940),(545,109411205955716),(546,116008275722372),(547,124804368744580),(551,2804229396311381688324),(552,1459212463857246212),(553,77078171553884201188122744),(555,65289669028073076425818245),(563,954875284611965060),(581,8191327264457945718919),(583,136353804632183),(584,963883583378350214),(585,1035941177416278150),(586,1035945575462789254),(587,1035945575865442438),(589,905318644200013977),(591,16577822916),(593,139103724535976),(601,17281748995341499385625023305551626248),(607,614076596908646082938368417912),(608,84931392511760914035556374),(614,19608019702233995499428596377136054292),(616,9334917291392809877568),(617,262470492295739760873408970758),(618,1148557007429116085),(619,15053020595190753755202),(621,112709740839044),(623,693273020434019437374643249160),(624,113809252466820),(626,7674750867053080797319),(627,120406322233476),(628,9408843892472384053320),(629,106114214781085),(643,1148538315932745878),(644,69521204585161854402232454),(646,999917329071923353),(647,71334740861516989099909265),(648,262472003526792244403747471364),(649,76471642451064060195110953),(651,886400735277397600364078424137),(659,1121518367436087446),(661,71939277558301698171330705),(686,981902380739747986),(690,12544200349672429617172),(693,990910129817165977),(694,1148524019664019609),(699,102763306875727848363696148),(707,9408843892471847182400),(709,12617996333166656798742),(712,1906764406486890619787100750528532),(721,999917878962077846),(724,9408812373322373521543),(729,124809201172684),(740,1117009261793714201),(751,120960709206217),(756,90553729192580480607611258528878680483671178081443865),(758,126456051982423),(762,140200551743647),(763,37363092622690908750083621025418102599588860182534),(764,12986917703841495646235),(765,103366404595866019574505497),(766,2089209),(768,9408956492908697215096),(779,9408947485158948462749),(780,140204712583325),(786,9408965512753543741599),(787,292182262275129489042388000793),(795,9335169515514951639160),(796,108203214814089044510162982),(800,14610393321811133169730),(805,1144034165945630846),(807,314468205850222213968555532350),(815,631425893744219542281807675512),(816,19608465930102068645621777045601361942),(817,631425892489800400227588759710),(820,130857387475110),(822,107764287611028),(823,1139531116745236676),(827,9408974452871380934695),(828,160630392782196149161749959865125149286420),(832,7121258432159866363925),(844,2454389456415757203387290262618132),(848,139654889193593),(853,99517144965267),(855,140203236368577),(862,140204712976577),(863,1697887849401319444),(864,93998336375069806460190758),(865,2089306092920198452038083394478102),(866,1387199398697934868),(867,89464975227449398050234376),(868,74357424264358147099312296),(870,200118431744044),(878,9335070422577039343748),(879,1017926228882333860),(881,74960153085638142573183096),(882,314470321470415540720478142508),(883,1648386740299874350),(891,140203236188335),(892,631425893744178997790063837304),(893,1144045712428351662),(909,1139497577679945758),(915,972894630990749843),(945,136904701550793),(962,693273020434010430175254290440),(963,1144051204818452552),(964,1040437629076996246),(965,76773910803976508374949909),(972,1144052860663316666),(986,140203706269886),(987,255042247670922653255986462727),(993,138551351042169),(998,871586260996643910191011266592),(999,140201625723056),(1000,1751936540138848260),(1001,1769950938648330244),(1002,1787965337157812228),(1003,124825944586065824656539686),(1004,32038895664264827462058000),(1005,1823994134176776196),(1006,1842008532686258180),(1007,7748447747163028619411),(1008,2089320948503085798942478038278166),(1009,3514653),(1010,3547445),(1011,124825944559043676800860182),(1012,1769972931565568044),(1013,140203773141149),(1015,289711218490205055511922262038),(1016,3318031),(1017,3481873),(1018,3547409),(1019,7416311777694326096007),(1020,7822288786995836600404),(1025,3514649),(1026,3547417),(1027,9076622342513382047892),(1029,3416349),(1031,99517614858376),(1032,3547421),(1033,3383583),(1034,3514655),(1035,23112760222652167841224382270172874311754771521589),(1036,106114684543133),(1037,16979968157),(1038,1144053406526062620),(1039,77078356169943725315653686),(1040,140203638923455),(1041,12953493678),(1042,12953436317),(1043,869295345208918173),(1044,106115154485408),(1045,3350823),(1048,3481897),(1050,3547433),(1051,11363446580124294914068),(1052,16980123822),(1053,1783483730447679532),(1054,15168020649),(1055,1819512527466643500),(1056,140202632290487),(1059,117111478493331),(1060,16980025518),(1062,2531609),(1063,3449141),(1067,10367592617771425742868),(1071,3547447),(1072,36573253062142913123950617),(1073,106388940528352774368518161),(1074,2454463747024210200803287043874838),(1076,13154754729),(1077,631425892452812336488263180352),(1080,2990417),(1081,9408947485157673500831),(1083,16980345028),(1084,138549069291550),(1086,3449161),(1087,3481929),(1088,3514697),(1089,32947139699609123953328172),(1090,14610298737421724516418),(1091,130869429986006400537894943),(1092,900800198816596040),(1093,981901280825409620),(1095,3416405),(1096,3449173),(1097,17282053251296826546188015769621938201),(1098,3514709),(1100,1139516820879040665),(1105,84628054252205135909519377),(1109,15643262363454113710112),(1110,3514721),(1111,1134987379439861884),(1113,1143994578694602878),(1114,981902380337037398),(1115,819735405523927094),(1116,69519950026403262925840521),(1117,3383655),(1119,42374274355080459508337665036820660288),(1120,140200686035104),(1121,19608019702233996458672799008914849812),(1123,92362802372633),(1124,1765480330611507246),(1126,684627416702812184),(1128,77078356169938776842559608),(1129,1148539963052384409),(1130,1139516820409409696),(1131,129756332138661),(1132,419247152002633911266214393359402937663492),(1135,2892105),(1140,1117012568181407864),(1141,9150409303414520447096),(1142,93694961046367352297766943),(1144,3416445),(1145,1040455772025577638),(1146,309521886043736398337828888605),(1147,3383679),(1148,8523220013704153186436),(1149,1139540463264997544),(1150,1387175209375014932),(1155,9076798003793396162710),(1156,124258304303237),(1159,15839387824),(1160,1265542285173751828),(1165,140204712976559),(1166,103366404595866019775832071),(1167,1040449724912705683),(1168,139104932495528),(1169,9335047913926496157736),(1172,118211795869897),(1177,8117540287062857785477),(1178,9076838540037124710535),(1179,981897982155882520),(1184,1144044063160664238),(1185,103366958029716727928602697),(1186,864796143896592540),(1190,129757540286637),(1194,11363577186163427287069),(1195,140204712583349),(1199,140202632208556),(1200,136902083592256),(1203,93091568007182266615046185),(1206,1906764406487333341657515841339414),(1207,869299193835159697),(1211,959382182840967316),(1212,995412079304810661),(1213,819723306197762076),(1214,93393873249063318258499606),(1215,11437274089914821238809),(1216,9076838540036319576230),(1217,1139529467276435661),(1218,16980336853),(1219,9408969986663605567636),(1221,129756131041456),(1222,84628017489329076144701465),(1223,1017934476562047109),(1226,869278299288141848),(1227,9298023803795214139540),(1231,1076464776828543126),(1232,98967322140804),(1233,1108016912255041711),(1237,13872496536165005320245),(1239,1148518522240204950),(1240,36574359943365023043592217),(1241,968391028141875336),(1244,1148557007630278815),(1245,9408965508355497320620),(1250,67),(1251,299617156656059771325451018260),(1256,16980435137),(1260,9335070434123320926377),(1261,140204712886445),(1267,7933036810931807658129),(1271,129756265054383),(1272,113643491687314119574593577),(1273,1017921280006226052),(1274,140203572125872),(1276,3813588059840100953665745196412329075820142596),(1277,950367285595668612),(1278,93695551328666361425813529),(1279,9372022476213258363054),(1281,1116972980930379896),(1283,127007888842916),(1288,1035937876733272169),(1289,5679292592766211999118377204523028),(1295,8523395679932774531204),(1300,5030552625516973389041000359534712),(1304,139103724642480),(1309,2150190453584401461496005454520324),(1311,11363446580123690835993),(1313,1148553160883183793),(1317,15839584420),(1318,12618036868861838114889),(1319,12618036865563303231567),(1320,117661972242521),(1321,92367097372725),(1322,1906764406486890619787100750528520),(1323,3210048751587784073224),(1324,1540278906014392345),(1325,1387155418165714969),(1326,9408812373322977894598),(1327,3383639),(1328,103669226351082535891025928),(1329,59489240650537402473281076778280206358),(1330,3383607),(1331,2547993),(1332,19607897943394122334570776875350802452),(1333,2393542236369772647757286555721750),(1334,28318010464897041616727438137182326103083518574596),(1335,9150287705672744869909),(1336,1148544911324610729),(1337,74960817064825511073480744),(1338,140203706269907),(1339,16980590812),(1340,1022571721747150195846537592854),(1341,512564606734553706001419346056),(1343,9335115471769868869780),(1344,93694961032856553415680031),(1345,140204713017564),(1346,102762974726247580644745236),(1347,9408839395470833500310),(1348,9408812373322977501337),(1350,7969952822025367494789),(1351,93091568007182266614915097),(1352,11363568183911840456729),(1353,12618144951403463237657),(1354,130306355986516),(1355,139104798736604),(1356,7969862721992052097160),(1357,8006751685094735937600),(1358,1121515614495211592),(1359,977365239832674376),(1360,977347095474798616),(1361,8117540287063797440665),(1362,16711753881),(1363,232759024658426834214059188244),(1364,2531613),(1365,11400380605616900931616),(1366,17114833116),(1368,77076142159802075190575246),(1369,12654889823513166348320),(1370,623997346740324037168890609694),(1371,9408965512753074151583),(1372,1117002664724062233),(1373,9335169515514951745656),(1374,1139516819939516569),(1375,1130507972356915350),(1376,76169447754543311553478708),(1377,1148518521434792086),(1378,1148518522240098454),(1379,869296994006646920),(1380,124825428261900238379884582),(1381,15200540505685084471328),(1383,16980394180),(1384,8006751703236677795904),(1385,11363739315200122454036),(1386,2352987311010934225596850825756684),(1387,968378385771675798),(1388,1148557006153785504),(1389,1148539963052540076),(1390,2793757),(1391,2352987320683521518249789710565388),(1392,1139528917520589001),(1393,933433389199257004003780124697),(1394,7969952819276588228756),(1395,38387674831768577091616788),(1396,9150274193224595308596),(1397,507587455961990950708201242668),(1398,1148553159809441964),(1399,140203773083820),(1401,1148557009039663280),(1402,16711876791),(1403,968384434159108228),(1404,17114833089),(1405,886468435123296014099766763527),(1406,3088693),(1407,7969898751338826875015),(1408,1148522370866495638),(1409,12483698857),(1411,139654620700759),(1413,105015844151468),(1414,3416373),(1415,10367606128570307854356),(1416,84930876147055783683080200),(1417,1785062519713513823478733091405844),(1418,977365239832690760),(1419,855784546259771542),(1420,140200551833772),(1421,17114800344),(1423,106114214822024),(1424,16913473601),(1425,16980492496),(1426,7969961814377993674887),(1427,139104932757704),(1428,1022566885453503851782761398294),(1429,1144045712428294318),(1431,106115624149152),(1432,12483674277),(1433,7969862734086948462728),(1434,74961259836229473207877752),(1435,12618117933655130685462),(1436,106114214838408),(1437,972894631594893460),(1438,16711999704),(1439,15168315597),(1440,1139529467276443853),(1441,119861063303365),(1442,9371648634557662142485),(1443,1144036915261587611),(1444,124259109773476),(1445,9076816018191502762162),(1446,11363716812595349856276),(1447,136905708183753),(1448,106691540900119108827791368),(1449,1148557009711120606),(1450,5829855722268025618455),(1451,2535593389368047305812987735097364),(1452,136354877857879),(1453,1148557009710751934),(1454,11363716797751875772452),(1455,1116998264529788953),(1456,124827752556162073682960457),(1457,93696104730989123407880230),(1458,93696104744499372399837215),(1459,106115020087441),(1460,2150158270771006118234128973406212),(1461,12953534641),(1462,9224412492627606724791),(1463,3514711),(1464,9076870067985174896847),(1465,113812943798447),(1466,12544182333624451244061),(1467,2040039),(1468,15168282820),(1469,16711852185),(1470,1071976571437711533),(1471,136902083584064),(1472,16711868629),(1473,11474298200596664598550),(1474,140204578291884),(1475,869295345141801113),(1476,232759326963731764562383650841),(1477,130855776870576),(1478,139650862661757),(1479,139652204830804),(1480,15973351533),(1481,140203236270257),(1482,9335011883479874117653),(1483,139650191564854),(1484,139649252040744),(1485,122609909473438),(1486,9076816018191838306482),(1487,1148524019664150688),(1488,1040433780048076967),(1489,11363577185613537116185),(1490,812120101089475198925517692953),(1491,139101174423712),(1492,16980394148),(1493,864791196093325337),(1494,93090424309049696622772249),(1495,314463369482712331315556114457),(1496,99437395542479395497361416),(1497,103367511432040588549742614),(1498,103367511432038939214929939),(1499,2793753),(1500,102762974708232082422341700),(1501,102762974708232082421948436),(1502,6896643234174050055767373369720852),(1503,89765988985562362099712008),(1504,1785067471473744751977227037753366),(1505,62871706577752443885592712),(1506,19275672138467955724196192034754838548),(1507,19275672138467955724088101795205906440),(1508,93694961046367352297668639),(1509,1148557009711120574),(1510,1540300897388240966),(1511,93696104703966975753502742),(1512,124259109470341),(1513,103367511405016790554009622),(1514,9408965508355497320607),(1515,693273020434118520414937350149),(1516,1107989974219931699),(1517,990910679572783237),(1518,972894631460675720),(1519,136900472479784),(1520,1139516820409344160),(1521,959367336615452819),(1522,9408947493956987871391),(1523,1139516820879122592),(1524,7674606730971398152334),(1525,136905708085401),(1528,720660063086346249),(1530,3481959),(1531,99517748904069),(1532,972895731307806868),(1533,77078097771412606093090966),(1534,2576083923407838528698169916964895),(1535,15973589168),(1536,113260906135695),(1537,89765988985562362099695624),(1538,2039991),(1540,15053020596840490975298),(1542,129755526881444),(1543,6752269527285920596103),(1544,102763306749625409193877524),(1547,963857191877664901),(1548,77077544414117043620905126),(1549,106115624181920),(1550,9150553435095270719608),(1552,2393611563733162676467502080507924),(1553,106115020210300),(1554,106115154313373),(1555,138555176239228),(1556,1107994922022486151),(1560,287233222348656069942127542292),(1561,7969808689242353901701),(1562,8043748802220925706372),(1563,1139548159443722414),(1567,1117009263874220057),(1568,972894627433259077),(1569,869299193432563872),(1571,1040435979809603759),(1572,2089320948503085798942478038278175),(1573,959366237439295621),(1574,13909268418326325411862),(1575,1148524020133937318),(1576,140202632143007),(1578,7969952822025031950489),(1579,1148548762098712766),(1580,99139185693987379016704008),(1581,140203236311206),(1582,959372835650085017),(1583,968391031027835033),(1584,1067447680156934276),(1585,812120101089506725772176728081),(1586,1148557008100040863),(1587,138004548583588),(1589,990909030104375444),(1590,117110136520837),(1592,124825944730198607066185750),(1593,1040435979809628310),(1594,110512261349521),(1595,99517749108884),(1596,1108009767241474226),(1599,869295345141809302),(1601,1148524020133961878),(1604,9150404799263056273449),(1606,1108012517094187174),(1608,140202632265839),(1609,102763306749625409194074141),(1610,138550546129052),(1611,7047444454062500708488),(1612,1148553160883159219),(1613,135255904018630),(1614,16980582553),(1615,7969952822021810364549),(1618,1116992775226073129),(1619,1116992766971650089),(1621,1116976274297233449),(1622,1148553159809417388),(1624,103367511405016791560675359),(1625,9297978755151536250903),(1626,693273021577830175329086578713),(1630,9261373529272213880982),(1631,693273020434023943173495128069),(1633,164716274055689075976741786635465931300884),(1634,1148557007630352543),(1635,1148557008100319422),(1636,869299739899117598),(1637,9408956476415150063646),(1638,77078171589914098054824056),(1639,77078356169944825700270200),(1643,9408812373322977894601),(1644,9150589481488032718968),(1645,1148557008100057247),(1646,981897982156210240),(1647,1148536114761842847),(1648,693273021061321334668216442902),(1649,76774722469722402436710526),(1650,767558489956262898957153460249),(1652,7969961827575153287318),(1653,9150553421901131186296),(1654,1121515068766888084),(1655,9076798001594171465878),(1656,2353014557480190524965911041089556),(1658,1148539963723669685),(1659,9298127387684947132540),(1661,1148547662855405744),(1662,108203214755541699262603271),(1663,693273021577830176428665282580),(1664,106115019800604),(1665,113643491678315717419753528),(1666,113944505377854945593819144),(1667,20106967047813607907177487843408920584),(1668,1148557007630295199),(1669,9298163434072474353694),(1670,1062963875161702575),(1671,140203236393136),(1672,140203236507838),(1673,1148544913740849353),(1674,990910129817288852),(1675,812120101089506725772310945817),(1676,99135754527527126730063880),(1677,108312969494662),(1678,693273021061321334668216442900),(1679,117110136447123),(1680,1148555359436914878),(1681,968378385771700374),(1682,76170185763930494244798588),(1684,9335047911177784303785),(1685,16913006713),(1686,1144020420103487504),(1687,767558489734897463723427094553),(1688,76170370389032406965518484),(1690,139654889177153),(1691,7969961829224622252167),(1692,9076798001594171441302),(1693,9335169515514481582200),(1694,1004424227167240348),(1695,1148548761762930847),(1696,732891939128536614101445804040),(1697,84930285846742924660236313),(1699,12987449131896866013216),(1700,1117012568382709880),(1702,84933200508853468837216264),(1703,1148553159809269919),(1704,1785005566613209172068741805162504),(1705,17281748935912820717348933904443293704),(1706,77078245480477032680317118),(1707,1116971880478416921),(1708,138000857333908),(1709,108202698242201285109932073),(1710,959376134184804486),(1711,7969930301278451204229),(1712,74357461319984127709347974),(1713,972891882211819653),(1714,7969952822025031950483),(1715,1144052860663341242),(1717,1148555360443285679),(1718,140204712829133),(1720,7895918079571503816727),(1721,102763306749625409193877529),(1722,136352864346137),(1724,93695551342177711003418671),(1725,767558491468895913001336619015),(1726,9150337241971252297848),(1727,1148538315999994054),(1728,3467926510924654673666570325428976252306505748),(1729,824251651548455047),(1730,1076486768202145926),(1731,16711868569),(1732,3088737),(1733,16711852233),(1734,104465885880343),(1735,1035950524204638342),(1737,9076694401208206639236),(1739,13960323248),(1740,15975402814529660551188),(1742,2576153250166027710283027342082068),(1743,74357129233564152391721113),(1745,9371914347487110922366),(1746,9297920205609078169724),(1747,7932955736241568268438),(1749,15839584452),(1750,9076770979996407218326),(1751,131404995559591),(1752,2393611563733015098010211117670422),(1754,136350717157416),(1755,16711876823),(1756,7785431306752970793092),(1757,103366958029716727928627222),(1758,1035950523265114246),(1759,4990042280206309504225034221305990),(1760,7969714103204348756103),(1761,102763085514801162939441172),(1764,103367622112502831582208031),(1765,954862087519248519),(1766,1148555359906750654),(1767,990912328840544404),(1768,16577495204),(1769,1017930077441392789),(1770,1112505669616312484),(1771,16711868617),(1772,15168086189),(1773,846786653651258485350775316511),(1775,103366958029716727928528918),(1776,104465886789671),(1777,16980582620),(1778,1148557009912316094),(1780,103366958002694580072947734),(1781,53198824209243672341971077),(1782,124523196739434889154707464),(1783,3088695),(1784,1126035162276708530),(1785,990910679573217413),(1786,1121513969188143256),(1787,693273020434118520415205924886),(1789,1531270607113789465),(1790,972894631594926228),(1791,12581201906616571936788),(1792,140202632265903),(1793,9297983259302731743356),(1794,8117540287063193264261),(1796,1148544913740783817),(1797,140204511650014),(1800,8523368657784919343254),(1801,1148524020133838998),(1803,609136323133386549133479051398),(1804,140201625632927),(1805,7563957791726800871560),(1807,9076770979996205965462),(1810,5152341173232510891605297156309142),(1811,767558489956258394258014412822),(1812,93696104730988573517668377),(1813,92919873806472),(1814,9408879927867479834831),(1815,140202632405182),(1816,972890232944361608),(1817,138555176222785),(1818,93696437024583479422345241),(1819,9076798002144061571207),(1820,8191250673024489439367),(1821,2040023),(1822,1121518367436087431),(1824,9076770979996205637767),(1825,1144036914724708510),(1826,86871888756769),(1827,693273021061321329719944331281),(1829,869287647956377735),(1831,972891332455989384),(1833,139652339318879),(1834,135803981865124),(1835,8523368650087397916807),(1836,1130525566757953671),(1838,139650191532151),(1839,11363716797751875772436),(1840,129756332302505),(1841,139102181138601),(1843,990910679572709523),(1844,869290946692677792),(1845,1071986467646464175),(1846,139654889177209),(1847,972894630990479507),(1849,140201759989950),(1850,117661166936153),(1851,999917878961578119),(1852,9076798003793396162695),(1854,76169447894168094276288566),(1855,15237537560129110990870),(1856,140203236450505),(1857,8006742712535601127577),(1862,1148548762367180998),(1863,887308094182588581),(1864,1121512868871053481),(1866,11437508280944943357974),(1867,1004424227301474462),(1868,959366236768223379),(1869,113643491687322916674248729),(1870,1022566885453503855081363529753),(1871,139100369002649),(1873,9408960991561059467416),(1874,65591346981561035033682073),(1875,20106967047813607907177487843408920596),(1876,9150404802561591402519),(1877,31133049917339088586006553),(1878,96768365756549),(1880,74356907868128918665355417),(1882,869295345141883030),(1883,13758963876),(1886,1107989974488637606),(1888,116010624778388),(1890,1022438075987951764),(1893,118211795820692),(1895,140204712976574),(1896,15838355505),(1897,16711131190),(1898,977398225181523992),(1899,614082944839078682571887001748),(1900,824255500174696583),(1901,1144036915731349662),(1902,1135017066924834897),(1903,31058203380797880962463520292804677593601029873670),(1904,136901412503606),(1905,16711139382),(1906,136905774579814),(1910,262470492037476332790507159556),(1912,7646760607675248525644175455338518),(1913,93998447118591790729068600),(1915,96768366002309),(1917,139653412757623),(1919,968389931113570457),(1920,103367511432038389324652566),(1921,129755526832261),(1922,130855843791021),(1924,1040455773166313607),(1925,136352327770232),(1926,14610298740171107565634),(1930,11437373172956055117849),(1931,9076766458802244731033),(1936,1022566885453503851782761398297),(1938,1062973768954380456),(1940,7969952794534355320979),(1942,7969961814378463568008),(1943,968378385771577497),(1944,1035941177416278183),(1945,7969952812676565639318),(1946,7969714099905612619911),(1947,972894623742074901),(1948,1035941177416278159),(1949,2150098843603716468584700197396484),(1950,1837514832556367876),(1951,15089828501747556081668),(1952,1148555359906619582),(1954,812120101089506725772310945809),(1955,119989097627488584571437060),(1957,7969952790685863182469),(1958,1139547058119573532),(1959,119989023840511190087385094),(1961,124522606299482950872514580),(1963,9076838540037124972679),(1966,17114652870),(1967,139650862620736),(1968,9371648620261259255829),(1969,9076667379610442629270),(1970,1148524020133937302),(1972,9408663734191759081622),(1973,16980148388),(1975,1139534965371338916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee52387c513d1 0x2ee05d87cb1ebd 0x2ab200dc01b015a 0x329462440ad8c6e) (w 0x84433c414793a6 0x2dac331447b81f2 0xf4c1e18839080e 0x11c44cc460d8b06)) (q (w 0x297c0a4858b06a6 0x198e2068d8c8c6f 0xc4c332c2651591 0x314431e865709d2) (w 0x104c70c88390212 0x1d44508877711b6 0x10fc5298d6d0e86 0x4423d893689d3))) (q (q (w 0x42462886570626 0x178c2098e191072 0x1d441ea843f09d2 0x2ab2189ca531ada) (w 0x218449b443f8c56 0x42462886570022 0x2af42098e191072 0x1af41898d6d07aa)) (q (w 0x6c07980ad0c1a 0x2b242178de08023 0x2e9c50c818f015b 0xd4c4eb820b0bc6) (w 0x28dc52989a912ea 0x2072084c5831ca6 0x2014084893d196a 0x82c3bb88e511b6)))) (q (q (q (w 0x4264ba874314a6 0xc4e0a48c4d1355 0x2f9c13884031d05 0xf4c41c831313ae) (w 0x178c50c86b308e2 0x13a64ba85831ca6 0x81c1ea80e312b9 0x25d408484e9127a)) (q (w 0x28dc58385831ca6 0x1b9c2fb88ce8213 0xba433886450956 0xcd421c8afb1592) (w 0x28644eb847104ca 0x282407985e31132 0x2192255c8bb14be 0x8442f444e9827a))) (q (q (w 0xf5441c895d05ae 0x12ac49e8a091482 0x238c42f88351102 0x82c3bb88e511b6) (w 0x4240f389a914a6 0x2c1c00d80f3146e 0x42600887c10e86 0x79e084834d0945)) (q (w 0x4240f383291461 0x12c4056887a8213 0x63c48a853500d2 0x1adc0a38ba70462) (w 0x2b60098a9f08e2 0x269405681750bdd 0x2b6323834d0b06 0xffc0a48b831501))))) (q (q (q (q (w 0x5d67528be6828f 0x974563819711a9 0x162c450885f06ea 0x274c19983ff0292) (w 0x191c1e1883902ea 0x4c54f84710652 0x31d41194175815a 0x189c4e98be704e2)) (q (w 0x24e41ea883912b2 0x160c05681750bde 0x28ca056c9710c8e 0x2c1c52380ad13a2) (w 0x7c45a381f6815b 0x10d20bac0b714f6 0xf0c0f3c40516d6 0x82e11381f787a6))) (q (q (w 0x12fc40b4375815a 0x71c3138a3313a6 0xf0c41c895916d6 0x2b41ba893907aa) (w 0x2c1c0848a470c8e 0x4600d80f30022 0x186415d842105b9 0x160c3cd86371386)) (q (w 0x25943248d6d069a 0x1ddc46d85e309a2 0x294c1a689930a26 0x2e52056c7430ea2) (w 0x16340c089490a8a 0x17bc09b820701c6 0x201452f80ad124e 0x144c3bb88e511b6)))) (q (q (q (w 0xd342c1899314a6 0x259432487430ea2 0xaec21f88be815b 0x1acc18989c30c32) (w 0xd342c189e308e2 0x42620b89651ada 0x1c2466e84bd1b9d 0x206c18b86f116e6)) (q (w 0x13344a480ed0c6a 0xe8409b820701c6 0x42456889dd124e 0x35b43a88013015a) (w 0x1a42056c9650c92 0x1bbc1658b530e56 0x18ac2b986d719ba 0x314420c8c37057a))) (q (q (w 0x35b4056858710d6 0x6c1a680f30f96 0x2b600880bb0f1a 0xe0c0a48b8311d9) (w 0x1be41d840e38666 0x274c3b686190576 0x160c519847101c6 0x4264b889e9069a)) (q (w 0x3b3c1b0891b0845 0x71e76783b5103e 0xb844ac86351559 0x2d640848aa116be) (w 0x25c44f48013038e 0x197a084c9710c92 0x276c61b82bd0772 0x253415e41c78f1a)))))) (q (q (q (q (q (w 0x38645a984190e56 0x2aec2b9879f0dde 0x35b43008c51038e 0x4405d80ad0212) (w 0x1c22008c0f30036 0x18340d6401b897a 0x1c02056c7c10022 0x337436786f11ce6)) (q (w 0x1c0a084cd6d0c56 0xb74367810905da 0x26b442486f10f36 0x1f2c00880ad0176) (w 0xaf432b8c50815b 0xf3c1e983c30196 0x32e6b684131c32 0x4263f78ef10eed))) (q (q (w 0x6b20e3c13d05dd 0x2b43e080110196 0x35b42c38c648197 0x2b406589ad0176) (w 0xc0a056c0110f96 0x145401d80b10fe2 0x7940f4858b0352 0x10ac40a8b6f061a)) (q (w 0xd4c5e4886d10ba 0xe2c1f8814904ca 0x2c648d8a328077 0x28e442482d70076) (w 0xf6c4ac82010c92 0x255c4e989e9134a 0x17ba01dc9bd12e2 0x6e2bf857b0036)))) (q (q (q (w 0x2852065ce9f1379 0x229429c8a5f1bbe 0x192455d87cd1a52 0x2c0c1ed89590402) (w 0x19c50a41ad878e 0x146c38441e5922a 0x6c2a98a7511d2 0x3a743fe820501da)) (q (w 0x6b40658939071a 0xfc40a48d6d0b06 0xf1c581895713a6 0x19244f4803b0de2) (w 0x2c44de884912e2 0x3cc1e789bd1092 0x6e0568011137a 0x6c01dc3cf0175))) (q (q (w 0x6e00880ad137a 0x2b44de8d6d11a1 0x26f401d801b0022 0x2d6a008c011015a) (w 0x1d8400dc3d3080e 0x1b5c16487068077 0x2c61c2842c815b 0x13340c08719161d)) (q (w 0x3ce3af86268197 0x28620d6cb11030d 0x7a64ba893d1d56 0x24f2102c911030d) (w 0x1a2a16ec9d7070e 0x1b3c6f182e18ae6 0xc0e5948f5285db 0x1e043bd872b05d9))))) (q (q (q (q (w 0xdd65d884b085db 0x2d0a1d8c7111a85 0xf1e53b88770f1e 0x1b02008c2ed0021) (w 0xf6e5e083710e42 0x105e15383271231 0x1066449872507b5 0x275a210c6310c95)) (q (w 0x2dac6864423980a 0x330a255c3c31072 0x7f446144bf8b82 0x104c70c44cd8ca2) (w 0xca44f7883889a3 0x17042de892c8a27 0x51e32881468a2b 0x1062065c1370195))) (q (q (w 0x16f61328419827a 0x17a613284710831 0x3242274c5c109d1 0x236c5718a7907d6) (w 0x38409445f7827a 0xfa61f48f148c1b 0x16f63ad83910b79 0x17a230cc7251bd1)) (q (w 0x2b222f4c5bf0ebe 0x1ed413288db0c7a 0x26d437889cb13e2 0x6c1e788390eda) (w 0x289405586bd143a 0x1f2c3e086b913be 0x4450685b70ea2 0x1adc2f446278026)))) (q (q (q (w 0x18de5938a208bd3 0x4c008899b0c4e 0x2a541948af28c4f 0x1f2c3e089df144a) (w 0x4431b865f8f36 0x2892313c6270026 0x18f42c546378bfa 0x4f446d85f714be)) (q (w 0x3c943958b5a8bef 0x2a541e980ab09aa 0x19c63cd87c1144a 0x1de42d6847b1541) (w 0x25444da82b10162 0x30141ea83cf1396 0x44510899b0932 0x19d63ad86270026))) (q (q (w 0x288433a8b771439 0x4400986270ce2 0x1f1431b8a208ce3 0x19c433ac9df0f96) (w 0x2762338c0110026 0x28843bd87810e56 0x4400986270cbe 0x4c00886750ce2)) (q (w 0x189e18d88388023 0x1b3c53b873111f5 0x19c61088cfe8cbf 0x19d62f18089099d) (w 0x15e233cc2310869 0x3cfa358c4590bc6 0x18465f46bd80c2 0x1b5e0308bd68d83))))))) (q (q (q (q (q (q (w 0x3d1a33ac4590ce9 0x11c42fb46db8286 0x1f3609e8df68df3 0x1fbe07e80f10fb9) (w 0x2ce23f8c4590991 0x1a5c2c548158792 0x1a2a34bca5f1652 0x2d0c004800d088e)) (q (w 0x26144c1851d001e 0x1b3c1948e610e06 0x207e0048444902f 0x215651b86b31431) (w 0x2e92430c16b088d 0x154c1eb486b88e2 0x133c02584c487af 0x4f41ca818090db))) (q (q (w 0x3e475348938b82 0x1b6c6bd489f8742 0xfb406e883b0fb6 0x22fe09388cc81bb) (w 0x230e29c853d0011 0x612466c55501d5 0x16dc50a48d183fa 0x1a9c5be82bc91ab)) (q (w 0x1cc43c987950612 0x10343748b931b9a 0x23b6682877691cf 0x60247dc6eb1935) (w 0x11020edc1db03c2 0x2d342b348ff9ac6 0x171c08081809203 0x246e07e87d49223)))) (q (q (q (w 0x1dda495c1630701 0xe6e3a1839b0d7e 0x376a35fc7591c69 0x2daa328c7590ca2) (w 0x2e443ce4937877e 0x252e3de8a44928f 0x37fc649406d80da 0x310a4a6c745020a)) (q (w 0xe24492495785e6 0x444f049258742 0x260e02b838092c7 0x13363ab81370999) (w 0x28524c4c0f90195 0x20e22e4c5cb0b92 0x17224ccc42f162e 0x148438345c98abe))) (q (q (w 0x1d363a68a2e936b 0x223c4708d030acd 0x273e3a0882f1062 0x3ac226fc06509bd) (w 0x4c44549d98ee6 0x37bc5b1488b916a 0x27be3b58b5293b7 0x32f21b5cef306d5)) (q (w 0x282e3d089f78e52 0xf5a50ec0111295 0x116434943d78c5a 0x29ee2cc849494f3) (w 0x1bd637a84891d19 0x29f60b881690881 0x1d7c13584790831 0x11e62e88c3e8833))))) (q (q (q (q (w 0x16042be86050c75 0x2a061e984048c0b 0xb6a545c40b15ad 0x312a54acf5d00ae) (w 0x6421e4aaf84b2 0x61c2b28567006e 0x1cec2d04abd8302 0x4c4e54acd8e5e)) (q (w 0x44f04ad1939a 0x2b8e38c8d9895af 0x18da578c22d1849 0x3840b94af38f7a) (w 0x4b4076880695f7 0xfa2403c185030e 0x20447c43e98666 0xe9413c82a51b06))) (q (q (w 0x297c5488de884f3 0xf643ff87fd161a 0xa961cc85bf01f2 0x16bc31485471789) (w 0x131472088fe874b 0x120c3b7891f0bba 0x23e600889b687b3 0x169a47fc6cf1495)) (q (w 0x1dcc0b1850d1b7a 0x2eea48fc5d90aa2 0x3d3a548c7410b8a 0x1ad43bb4b0381ea) (w 0x2c262fe88b2960b 0x1ccc37784930b55 0x2c3e3b587b30f6a 0x389a588c4710b79)))) (q (q (q (w 0x81c4884b1d8666 0x2d1e2f38b1a965b 0x163e38a871d0b1d 0x1c5600987451489) (w 0xf925adc0111489 0xf961da82b50822 0x313a5c1c11d0af9 0x2e4619f8c8300a6)) (q (w 0x32a3e9c0f10fa5 0x275a065c5b50202 0x1d9c1ad8ee51622 0x2e566eb8a2e9623) (w 0x2e96009861d1491 0x27025d8cb7b1449 0x2ddc5234bbb84a2 0x1adc588877a9783))) (q (q (w 0x1e042d685e11432 0x24f45238bc1146e 0x1f245244b119352 0x2efc14b4bc18022) (w 0x23ee24488fa852f 0xad416382cf1281 0x2efe5c08a2e9283 0x291c5d88bbb1621)) (q (w 0x17a47724b11944a 0x4f45df4bb186b6 0xccc3ae826506e2 0x2bd43b189d7146e) (w 0x33b25ddc8c71352 0xccc586835701da 0x2bd45dd89d710b2 0x24f446382410e8e)))))) (q (q (q (q (q (w 0x1d742dd847a9777 0x25744eb8a37177e 0x292431a8af50ec6 0x24f446389a91776) (w 0x1d8e1328bce88f7 0x1df257acaf5148d 0x286457a89d71762 0x24f446389a908f6)) (q (w 0xc4499447b948e 0x96c59e89409267 0x291c1a6847b1266 0xd3401689a088f7) (w 0x2bd65e08a2e9267 0x81259ec9ed0bae 0x24f403580f90422 0x2d7442681849763))) (q (q (w 0x16b42118bbb827a 0x2f26524874700d6 0x25d41e0c3c11231 0x18d45e482070432) (w 0x231c1208bb112ba 0x28642eb8a2f0b5a 0x2cf44d4893d0bc2 0x332411180b29793)) (q (w 0x17a475581e913ae 0x1cb439d8b77146e 0x286449e89a90afe 0x2ce2eb8a2f0bc2) (w 0x2ce05982cb1d1d 0x25720f4c3191049 0xd341208bb10166 0x16b449e88c71352)))) (q (q (q (w 0x2cf449985e11432 0x2ce523847b1792 0xf6a23dc655120d 0x24ce3af826508e2) (w 0x2ce5238b7b0165 0x61259ecb7b148d 0x2ec602f826b0982 0xe1c0c283b11775)) (q (w 0xf044ae4bc9827a 0x86c108821913da 0x10d416584048783 0x108a5e7c229064e) (w 0x2f3c48c80671792 0x286451784710b7e 0x2ddc6c58b81146e 0x2bd21e0c3c10482))) (q (q (w 0x24f41e089ed1702 0x108e2dd86708783 0x19c60b3816d1165 0x2cf405983c1148d) (w 0x28ba1e0ca251622 0x2bd65238b810022 0x16c033825d082d 0x25d47298a571712)) (q (w 0x16fc5bb8a3708e2 0xb745178d8b1432 0x2e043bd876713ae 0x2bd45248b8d127a) (w 0xf0459e80b3148e 0xaf2059ca251622 0x3d8a1e0cf63068a 0x19bc21044178ee6))))) (q (q (q (q (w 0x17543e38a491252 0x26a2210c5df08b2 0xe841d489c104a2 0x289421080b28bbf) (w 0xf1e28983c68843 0x2ec3e38a490d9e 0x205c52445138eea 0x15d405d87678f8e)) (q (w 0x1dd4165825b0a26 0x2cc512835d005a 0x21fc31e88aa8a27 0x24435c8c631cee) (w 0x14d42e687671352 0x8c40cf8a191232 0x1844224819d03f6 0x15f40188da30af6))) (q (q (w 0x144c05d85510bb2 0x2cc3ba8a250842 0x180c28f8b428aeb 0x1dbc2a88a1f0b4e) (w 0x1a9c29285a0902f 0xf3c12d48ab8ede 0x1f1c4a087671492 0xc405987750176)) (q (w 0x289428985510afa 0x144c2be86871156 0x2ca018ca250aa2 0x146438047678f8e) (w 0x18ac5a180310a42 0x15ec34487671492 0x289428985510afa 0x148429285a28063)))) (q (q (q (w 0x22ae0358d408ecf 0x1dd405d83c70cbd 0x270451f895c878f 0x292232fc3cf07aa) (w 0x1a242b987c7078e 0xf1e51280310166 0x36ac2b9c6cf0d41 0x15cc0594a1f90aa)) (q (w 0x2ec2968e608ae7 0x2f40f84af58cfa 0x20940e784050c96 0x25744ba89ed0c5a) (w 0x7ec10882070436 0x17c01e8184817b 0x2b4c078891a807b 0x232c415803d04da))) (q (q (w 0x1a6c17286e7119e 0x145c2d584690d3e 0x22b405e8af50c7a 0x238c40287e51176) (w 0x270474d88e511b6 0x28241458251049a 0x174c2a887750482 0x2ea01ec6110bbe)) (q (w 0x275c6d380bd8806 0x904149825d04ca 0x1ac39c85df0eea 0x28dc77d803d1352) (w 0x1a2c395867f1b56 0xf1c68a8a1f0ae6 0x286451280b30a26 0xf62ba893d0842)))))))) (q (q (q (q (q (q (q (w 0x2ec3e3865f1491 0x1dd4120882f161a 0x2cc2ba893d0bbe 0x73c4a0803c839f) (w 0xf61e385731b56 0x345401e86310d41 0x289405983c70a26 0x270443289a8807b)) (q (w 0x5bc12c825313ae 0x73e3a7812d0ce2 0x1cfc3a181030175 0x177c3ba806b1a0e) (w 0x81c359874f025a 0x174c01e81cf12ea 0x24f405984211432 0x5a467141038aea))) (q (q (w 0x73c5ae89d6839f 0x1d0c74d88e50fca 0x26a412882531382 0x9043a786b30206) (w 0x177c2108a190ba6 0xf40598575127a 0x1cf43c886a08207 0x1ab44598ba101ce)) (q (w 0x1544129824d1e12 0x16642cd8a250166 0x28dc3418031007a 0x24d46b041cf8206) (w 0x3534356426d8d06 0x5bc4ba8207030a 0x26a435c806b04da 0x40c51b8683039e)))) (q (q (q (w 0xf4096859b0b32 0x24f42e985df0062 0x9042108a190aea 0x18b400440318166) (w 0x174c476403d8c66 0x13ec383410380d6 0x28bc00886a0839f 0x3592018c0b30062)) (q (w 0x1d426440b38aaa 0x22ca136c541090e 0xb3401542e580f2 0xb3642382e48057) (w 0x3382172c4ef08a1 0x19545a143c78b9e 0x114619482a08843 0x16bc50c8b95148d))) (q (q (w 0x2d3a289c5c30b8a 0x28940188a191caa 0x145c2db8bbe8a2f 0x116c5c14517944a) (w 0x14e429e864a88b7 0x11642bc84c70c06 0x26cc45984850b46 0x24f451285511b46)) (q (w 0x28bc2a8845b059a 0x17342dc893d1432 0x289428b8a470ba2 0x15ea166c5130b5a) (w 0x44c2bd44c78c5a 0x1c9447a45138aaa 0x39422145178e3e 0x1b644c54573805a))))) (q (q (q (q (w 0x16662df886a8aeb 0x166e26c84e30c75 0x177e61a847d0011 0x66a32ac011137d) (w 0xbf40614115822a 0x19c617d82bc8cbf 0x195632a8e3b136d 0x19c234dc0050251)) (q (w 0xed4385870905a6 0x1cfe3de86548ce3 0x1e4633e88df18c5 0x191c3a285af1b39) (w 0x185e32e86169057 0x20be1168b9f1049 0x1082435c5fd1379 0xc6c41244218cb6))) (q (q (w 0x1cfc4de465b9032 0x209a39fc86b1382 0x2edc542482783d2 0x1e4c3d8486b9426) (w 0x14f46cb48cf8822 0xa441208eb691bf 0x3aa148c8df0602 0x182c39e40eb8692)) (q (w 0xd2607080e50b4a 0x181c40b80e70e79 0x15441a4857b0afa 0x23ea073c6830ede) (w 0x1b446d543498ede 0x39a47acb43102f 0x39e424940e7800e 0x1dcc2d548fb9afe)))) (q (q (q (w 0x14a432f491b82de 0x197e1298b488a53 0x367a49ac6cf0791 0x284e2ee8a098ee6) (w 0x287e7ae8a950921 0x2972542c76d15d9 0x297628e851914ea 0x1d942eb85510b41)) (q (w 0x2bd63698daa94eb 0x168a588ccfd1af5 0x20c6dc4b3d8bbe 0x2e3626c8e429707) (w 0x27be377865913dd 0xaaa5cac44b1771 0x2bb2155c58311f2 0x123470848f98ed6))) (q (q (w 0x15540888c6a973f 0x1ec24087f09743 0x2ede08e8c9e8fe3 0x2ee6118832d01ad) (w 0x110a39fc7750e7d 0x29d471e852701c2 0x1cfc3e089bc8a4f 0x1a6e005869a94eb)) (q (w 0x12ba5dfc2191c8d 0x34a172c4b105ca 0xbec5a940b5816a 0x34e3c687b3186e) (w 0x2dd25a9caef1375 0x1f940828b4d969a 0x2f26453888f1162 0x165e2c985970f71)))))) (q (q (q (q (q (w 0x3b5a5ebced50af5 0x3f43e94bed844e 0x2fbe0ae8a988fa7 0x2c2e1da82c91615) (w 0x254a3a6cb070e99 0x26dc583c93101f2 0x301e0438e2a97e7 0x302e248851f1aa9)) (q (w 0x15a42b384f5089d 0x1dc42438f5689eb 0x30563418dd89827 0x92415e855b1695) (w 0x1b443b883a30612 0x304c48488af067e 0xe022adcc150d06 0x1dc413f823d05f6))) (q (q (w 0xed40748c729697 0xcfc341877118f2 0x9fc6ec82bc81d3 0x2602609c0e90d06) (w 0x1dc40748c131bb2 0x374c5fb40e98d06 0x31e24c0c2591212 0x1b4c27182bd0aba)) (q (w 0x964484868d0922 0x2d2c424455d800a 0xcfc14188f300aa 0x11043454b4b8d06) (w 0x1a0c4c08b4b0d9e 0x110a5a5c0e9067e 0x1a9c11e82830aba 0xcfc34187710d52)))) (q (q (q (w 0x23ca11ec6e901d2 0x1a0c3b882831852 0x1eec501455d867e 0x304e4578c0511e7) (w 0x2d2c074855d1166 0xcfc3418981047a 0x2d0c5bc800c847b 0xe041de873d0aa6)) (q (w 0xcfc352849100aa 0x1a0c1848dd9057a 0xef63758771047a 0x96401888f3115d) (w 0x2f4422044918506 0x3014248455d8d1e 0x1574374855f0d9e 0x3a41de86ad0506))) (q (q (w 0x1a2c3b8823d0d06 0x1ab4141855d1a36 0x8f40748683077a 0x9642ae43bd8ee2) (w 0x1aa435382830886 0x1dc411e80e90d06 0x1b3c3de855a8923 0x116450380310d16)) (q (w 0x157c24883bd0dd2 0x3d5a11ec683047a 0x221dec771091a 0x123622084630dd6) (w 0x136c01086cf1825 0x1234347868b04b2 0x9fc60a82bd173a 0xcfc3b886ad0d4e))))) (q (q (q (q (w 0x1a0c11e83bd01d2 0x245ce83dc8043 0x110c12c868f08c6 0x3a419f8771182a) (w 0x842448683077a 0x174c5074021847a 0x3a655c8a2b0a2a 0x24c211ec2550dbd)) (q (w 0x1a2a1dec92f0026 0x151c4a643dd9686 0x28840098a2a88c7 0x15e4316869a891b) (w 0x1382248c5530afa 0x22fa28ac10f023a 0x116457a455b8226 0x15f607c87848abb))) (q (q (w 0x1f520e3c391038d 0x23fa356c6c100ba 0x1b063678dab12f2 0x1d3236fc7410e29) (w 0x16e446a47158eea 0x1e1602a8a7a8e9b 0x3a2459c7c51781 0x47c2ad40e982ee)) (q (w 0x22fe3af8bb48ab7 0x2aba2f4c3910bd1 0x5bc5454127824e 0x23ce3b9892a91ab) (w 0x208a495c65914b9 0x1d7c27449798812 0x97e1c2825e89d3 0x239a4c0c74f1609)))) (q (q (q (w 0x1d1c4b348e78eda 0x166635b859892cf 0x2e52338cb0b0ce1 0x173c5df4a5d8b86) (w 0x71e2dd81c68b9f 0x1f32432c75d10c9 0xe1c1f447cd870e 0x22ae35b88aa87d3)) (q (w 0x12fa10bc30d042d 0x1d74084430d8ea2 0x12fe3a1889e8213 0x24ca181c13d0605) (w 0x1d74588489f8d6e 0xf6e3ad83da9267 0x2eea1d2c0fb0749 0x4e45d84a7b870e))) (q (q (w 0x21ae2da886a8273 0x372545c5b51b01 0x1acc51a40dd8eb6 0x23400f4aaf942e) (w 0x24ec08089be9573 0xccc545837095eb 0x205e22a88169517 0x114228bc5171299)) (q (w 0x2c6475e4b0584a2 0x2e1417586a89623 0x269a5a5c7690e62 0x22da5caca170d72) (w 0x22de221844513b2 0xccc1c3874706a9 0x2e76201837893b3 0x24e003800b0125))))))) (q (q (q (q (q (q (w 0x399a547c747151d 0x4451341118222 0x20f641e82bc9763 0x20f258bc225162e) (w 0x2c5a41ec739068a 0x269a58bc37b068a 0x205c1244bb58022 0x134c2574bbb8f26)) (q (w 0x20c08a44af90fe 0x2efe5c08a2c822b 0x27525e0cb771469 0x22ec5314c13980a) (w 0x298e47288db10be 0x174c5118a8d142d 0x3b2c51145cb8b96 0x298c4c04c1f8e82))) (q (q (w 0x298e3a786b504ca 0x29244b98d3f1a55 0x1b8431e86470c92 0x1c44389810912da) (w 0x9442288d2a9857 0x30ac12e8265134e 0x245a228c743137e 0x30ac1b54c2d8432)) (q (w 0xdae09e83950ea6 0x13d2615c211097d 0x1f0452244f58032 0x27ac01f89be985f) (w 0xe9c1d0842d13aa 0x2b0201fc3a9072a 0x2bd2560c12d027a 0x30d60bb80fb1a02)))) (q (q (q (w 0x151c0de866b1789 0x2c5c4d34c398b5e 0x1db44738a350d6a 0x4f409b89d51992) (w 0x34ac61a8c39025a 0x1b7c6178a49007e 0xfe52280010ea2 0x31445ff86570491)) (q (w 0xcb426888250de2 0x86c4f58219122e 0x81c4b9821112b6 0xfe5228e6d007e) (w 0x34aa617ce6d1489 0x23f44ea4c35905e 0x4346d2880e9873 0x1f940768c39137e))) (q (q (w 0x30d44ad8a91112e 0xfc49d8a450a8e 0x34aa407c0ed185e 0x203e4078a450652) (w 0x2a4608d810d115d 0x360c76c82c70571 0xb1e1b088af020e 0x142418f818b0571)) (q (w 0xbc13c82a9155e 0x36941638005005a 0xd1c7b28d2a8317 0x160c407818b02aa) (w 0xfc49d8a450002 0x126c557418b985e 0x291213cc24d04f2 0xca4756449b9a56))))) (q (q (q (q (w 0xae40aa8da5058e 0x20bc64a427984f2 0x7c19480530512 0x9e4557808d0836) (w 0x27d44108a70858f 0x30bc24d82c70652 0x2914000803f1276 0x223c10e89be858f)) (q (w 0x3724610889b020a 0x32cc4ad86490c3e 0x3b5c5f6822d12e6 0x126c13c89d5058e) (w 0x151c2af85830316 0x43a886df0b5e 0x30bc01f893b148a 0xa144678248807f))) (q (q (w 0x1ba43b488e70d5e 0x2a5416d8e091a56 0x2e5435a8a350d06 0x4617803f134e) (w 0x62e2fe803f948a 0x1d6c09e82651515 0x1f144f5421d8e92 0xb1e0c58d3484f3)) (q (w 0x28d224dcc13007d 0x2a9450b8b770d6e 0xfa3adc03f15ea 0x2a9449d480f96ee) (w 0x233e10e8a171043 0x28f44078a350d6e 0x2c44d3803f140a 0x269c3ad849b137e)))) (q (q (q (w 0x71c5b389168eb7 0xa8c4fac7fd12e6 0x2a9449d83911e42 0x28d435b8265142e) (w 0x1d6c3e289eb16ee 0x269c01f85af0a8e 0x126c0c58a490c8e 0xcec27a82928937)) (q (w 0x214c5328831112a 0x2c4c1ab884b10a2 0xccc3db82650e92 0x2c6c524433b8a8e) (w 0x25b450b86470bce 0xfc2d78547113e 0x35e406e44f584ca 0x28f450288ce81bb))) (q (q (w 0xfdc536475b807e 0x28f421c85fd1492 0x281412282430666 0x29747868a4c919f) (w 0x216442e888f16de 0x50c36d875b119e 0x28f410e893b09ea 0xccc3db8749140a)) (q (w 0xfc12285470b5e 0x11c45f58a16843b 0x1a3c6e8867f0d3e 0x293c60485630892) (w 0x21744478bf516de 0x8e4467885910b6 0x90410e8af501ea 0x126c01f8a05147a)))))) (q (q (q (q (q (w 0x269c13287490ebe 0x26fc19980b10f6e 0x66210ec5470b5e 0x13d40968cb3043e) (w 0x24ec076895b00b6 0x2e8c1ab8b750526 0x216c586888f1062 0x1d241b0849b10b2)) (q (w 0xccc05889a704ca 0x8742a385af137e 0x20c45f8829289eb 0x256c10f8b5d10a2) (w 0x87e3a480ed020a 0x113422585111591 0x2c4c1ab884b0676 0x4f4659893b043e))) (q (q (w 0x28f427a8371025a 0x1d7c1b0849b140a 0x1edc4d382650e92 0x16bc4df83330162) (w 0xcea10fc21d0a8e 0x87c0a180f5113e 0x126c4d385af043a 0x3d64df83330162)) (q (w 0x3d40a1c80f1469 0x2ca44fa89ea81eb 0x292432387c50546 0x3d42d785470316) (w 0x269c1c8813d04ca 0x45c5de421d8286 0x20c19e421f81da 0xfc10e88208547)))) (q (q (q (w 0x12c45b38edc8677 0xcf6113819900b6 0x1c3c10f82c713d6 0x223444e8bf50d3e) (w 0x11c45648a4d10f6 0x4b4659833b142e 0xd8424d85af0a8e 0x269c0a182650ebe)) (q (w 0xcee07a821d1276 0x309a19ec33d142d 0xcf619e897307fe 0x37521abc96f122d) (w 0x25cc3bd804f04b2 0xd8c19e8c2717fa 0x285c3f084710d86 0x99424d85470abe))) (q (q (w 0xfc10e893b134e 0x36ec44e887f01ea 0x27ac2d781430676 0x11c431c821e809f) (w 0x151c5528a17009e 0x269c132875f0936 0x3d401f821d1276 0x22745fa889b111e)) (q (w 0x16bc0a1833b1b76 0x29245a38a16809f 0x13c1c587c50fc2 0x50c4d385af0676) (w 0x13e01f821d1276 0x3d6323818b1491 0xe745e2404f809e 0x13c60941438e92))))) (q (q (q (q (w 0x195c3d9404f807e 0x1394143421d8f26 0x4dc0de433b9b5e 0x301401f41bd8202) (w 0x193c21d84ae867b 0x28d444e80d908e2 0x2ddc328805b1b4a 0x20644ab8973158e)) (q (w 0x184c30f895b104a 0xfac5528a170a8e 0x2cbc01f8329076a 0x16bc51e817913d6) (w 0x8ea1b1c93b009e 0x247452688bf08d6 0x223c52f8563179a 0xd8c33e88a7114a))) (q (q (w 0x27ac59786710a5a 0x16bc2a38a3d02f2 0xfc0278aa5142e 0x8ee32387571276) (w 0x229c5e684a10cf9 0x16bc446888f14be 0x2acc5e643638c8e 0xd8c2b1849d094a)) (q (w 0xd8e32385af0a8e 0xd6402d85610959 0x39a44ab8241158e 0x27ac5978825076a) (w 0x187c4ad87490f8a 0x227443f88a10fca 0x9740a580428717 0x15a460380a90472)))) (q (q (q (w 0x129476e8be909ae 0xe2c296852f0952 0x16bc2a38a05147a 0x8ec1b1861b0c26) (w 0x285c19e89d50666 0x24ec01f804f154a 0x226c447889d0e92 0x11ac24e8ede8087)) (q (w 0x226c447804308e6 0x16bc2a38a05147a 0x8ec1b1861b0c26 0x285c19e89d50666) (w 0x1d2449d803f154a 0x10c5268bc08087 0x2a9450b85470c8e 0xfc613893b007e))) (q (q (w 0x256c6598db08087 0x27ac19e822d044e 0x1d242d78a3d02f2 0x1d5c021804f1276) (w 0x2a60c58a490c8e 0x187c4ad822d04f1 0x2a943a48a1706c6 0x10c0c58a490152)) (q (w 0xaa2021c93b007e 0x245c0438327179e 0x80410989eb12e6 0x13c49d8043042a) (w 0x82460389168153 0x13ac412897312ae 0x13c49d82c713d6 0x2a44ad804303f6))))))))) (q (q (q (q (q (q (q (q (w 0x97463a89168087 0x3d4553896d0432 0x2754199813d070e 0x4043c085eb067a) (w 0x157c2c1804302ee 0x13c01f85af0a8e 0x2a61088d008087 0x1a040bf805b003d)) (q (w 0x3c0445088050152 0x30144ea85af027a 0x17f452486470eae 0xfc0218655009e) (w 0x24ec5528e908153 0xfc32a855f0152 0x27aa021c04f0086 0x10e01f80431642))) (q (q (w 0x265a027c71118e1 0x2a60218a2318ba 0xe4c3f086ed1469 0x285c17f89d51966) (w 0x12403c804506ee 0x3d64b986490b72 0x3d445788470121 0x31b46118433085e)) (q (w 0x67c4d380431446 0x3d60ce82270462 0x285c5ca8edd0f21 0x22bc224861100f2) (w 0xd0c5db8c551546 0x25cc32480f50e76 0x7ec1188227122e 0x10c511819d033e)))) (q (q (q (w 0xbfa07ac5b9134e 0x52e140866900a2 0x1f045648265075d 0x16e423884b110f6) (w 0x28d402c814a82f3 0x308c219842f02f2 0x5dc1a68583115e 0x1a476e8197172a)) (q (w 0x285c4d38231122e 0x10c51180f50bc6 0x16611389730c92 0x1a0c01980a50d21) (w 0x8c40cb846504b2 0x10c51180a901ea 0x150c1158dce8067 0x10cc27184dd0c12))) (q (q (w 0x1f7c1af83b90382 0xcc02c85550686 0x1a43248179146a 0x89c48b8edd12e6) (w 0x269c0bb834d0462 0x3d42f18b95142e 0xce05480431446 0xcc02cc8c11cd9)) (q (w 0x2965bd8a448067 0xce0218a230066 0x18142c084fd099d 0xcc0c7818d08b2) (w 0x19f207ac0431446 0x21fc4528c631882 0x1e420a5c89d14be 0x315455184490c22))))) (q (q (q (q (w 0x3b740a5858d0a8a 0x16e407a8a17172a 0x25cc32480a50ea2 0x63c1188227122e) (w 0x269c0218a2303f6 0x164019812d0152 0x2edc39d8c328153 0x288c05480a481eb)) (q (w 0x3d7473640a98086 0x44c73784bb0297 0x281c03f88af04b6 0x2e5422c826d0aba) (w 0x1fe4d386b5146a 0xd0c6f887691cd9 0x35746e788af0c0e 0x154c22c86831212))) (q (q (w 0x29242fa8d2082f3 0x62e324864712e6 0x4dc4ea839712e5 0x62c2c8812d027a) (w 0x180c4ad821101f2 0xb4635862d0c0e 0x154c0bc89bf04b6 0x11a423f8a2d0492)) (q (w 0x133c26485ad0baa 0x157440b826d00fe 0x1ad451a8a0708b2 0x269c1d48b950a82) (w 0x28b46898e6c80ff 0x1fc511803f0317 0x1a0c5ca87751276 0xfe4d386b5146a)))) (q (q (q (w 0x288a03fc48313cd 0x1fc51680430cea 0x28d45ca8541007e 0x2cea01fc9a70d6a) (w 0x9244578553005a 0x133c2658539090e 0x281c2f188470546 0xd2a03fc81708b2)) (q (w 0x1c32b8be517aa 0x295c12d8df112e6 0x92423481790aa6 0x2a547ae86e91776) (w 0x281c3418e090ed2 0x1941d488170aba 0x1fc49d803f122e 0x1ad451a80431446))) (q (q (w 0x37c2003cb95134e 0x9241a287970aa6 0x1dc418483a3057a 0xfe40b855d0d06) (w 0x1a0c0c580071cd9 0x269c5ca86b5146a 0x256c3168c6a800f 0x26fc12d8c2b005a)) (q (w 0x170409e855302f2 0x205c49d89d50492 0x281c2ae807f007e 0x28b402187511446) (w 0x52c241847f090e 0x55c457403f800e 0xf34054407f82c2 0x1e0452287cb13d6)))))) (q (q (q (q (q (w 0x68c07a807f145a 0xa8a07ac11f033a 0x52e08f819f0e4e 0x34c404886031ced) (w 0x15ac62f8551004e 0x8c41168033145a 0x9e08f819f01ea 0x9c019cd2b0149)) (q (w 0x36940cf40278296 0x9e013811f1a3e 0x28b462f846500fd 0x47c0198b330152) (w 0x9e07a8027031a 0x9c2f287cb1489 0x2a411680588067 0x291408f803313d6))) (q (q (w 0x9c2ec8a2d0bca 0xce54a8a34804f 0x288c0218f411459 0x1646954091804e) (w 0x2924378809080b3 0x34ac3e08c23085e 0x2461288d5900b2 0x288c0218d871459)) (q (w 0x2a652280a5804e 0x7c69540918122 0x2914048810d1b4a 0x152c2694091814a) (w 0x2962b285670a92 0x3d60b085dd15fd 0x29120a5c025115d 0x10c51680591b0e)))) (q (q (q (w 0x3b0202cc0271446 0x169473b85590296 0x5e669580a88297 0x28d446f83010d8d) (w 0x19f41248edd0d5e 0x52c31e86530cb2 0x8c40fd819f00b6 0x1dac116895b0c3e)) (q (w 0x239441a8043145a 0x1d4c3bb88e3115a 0x39f41c980070e82 0x171404889a70f46) (w 0x9c511805902f2 0x3b7433e414b8152 0x2a1c2d3863d090a 0x7ec548821f0a8a))) (q (q (w 0x8b44ad861f0462 0x223c0218a2d0ed6 0x1ddc47188ad11ba 0xe4c00387410ea6) (w 0x2444d387a31cfa 0x288c02c81790b8a 0x52e0a580a9004e 0x92429684571db9)) (q (w 0x167c32986590cfa 0x2b345fb418b8c7a 0x3b7403484b108d2 0x269c0218a2d142e) (w 0x8c448b8091000e 0x288c02c81790b8a 0x1eca0cbc0a9004e 0x1dac2d08733085e))))) (q (q (q (q (w 0x120c5318a34833b 0x62c0cb819d08d2 0x1ddc4718881115a 0x6344ea87530726) (w 0x4b40b1807f0312 0x269c0218a2d0296 0x244003874103f6 0x187c05485c50462)) (q (w 0x9c511822d12b6 0x31da0a5c05902f2 0x18f42d588f90e76 0x22b4258867d08d2) (w 0xe4c3bb88e31102 0x3b7473e80690ea6 0x17740ca818f142e 0x28b43d1876b0296))) (q (q (w 0x1d040fd89a70086 0x8c448b8091000e 0x256c30f80a90b8a 0x5e40138a23045a) (w 0x2a4736802780b2 0x1c34323858c80b3 0x117c11e40918e22 0x169412485f10153)) (q (w 0x874398873311f2 0x25cc55a8d0b09a2 0x165a0a5ca490ed6 0x1af40c341799b5e) (w 0x1dac00d418b8302 0x6762358d18832f 0x299452f8bd306dd 0x11842c042138ebe)))) (q (q (q (w 0x8ae4d186c8843f 0x1cdc4fd80251691 0x8ee36987028473 0x9b615e8b8516d9) (w 0x9e62d586a50f71 0x3d12140c83d06f5 0x1cd40bc42a38a6a 0x3d9470985ab1412)) (q (w 0x10343b981631dfe 0x1dcc0b78b1682f3 0x3ad414042c78816 0xc060428eac8503) (w 0x26f2193c1370b15 0x26fa155c73f0556 0x1f2c3e389ad032e 0x29d44e0873f137a))) (q (q (w 0x3182155c2ab136e 0xca468742d585aa 0xd2e0248288867b 0x341a1b1c7691be1) (w 0x3ce2101c0670406 0x1404053438b8a46 0xbe4053cc9701aa 0xe5e41183cb1616)) (q (w 0x29e15a8319014d 0x12aa18cc9370869 0x22d429c83af8d9e 0x28bc5168d6d087e) (w 0x294473a87c10f8e 0x10ee3e589e08867 0x230415544338866 0x104c4fe896a887f))))))) (q (q (q (q (q (q (w 0x208c155445787d6 0x11ce4ed89aa88d7 0x180c7398b431435 0x1ed438381051ede) (w 0x1bc44a9872b0482 0xf5400d8b5d11fa 0x1b3c3138aad1072 0x1d0c4d588e50fca)) (q (w 0x1ad41c983cf0556 0x2732243cecf144e 0x2ac4ce8487078a 0x1f1c4f08a2d15b2) (w 0x28ba055c4330f96 0x28ba055c0ab0f82 0x115a219c7c115f2 0x10344e6806502fa))) (q (q (w 0x115e1df82aa82fb 0x121e21987c71459 0x4141998aab06a9 0x10ee243843a8937) (w 0x288a243c3cf0555 0x22ba24ec0110f8e 0x2c1415480491a3e 0x9441df831d024e)) (q (w 0x1c44186431d8022 0x39b2186c5c1099a 0x12864ea833f189e 0x1a7446584770dcd) (w 0x20145fa86ad0d3e 0x18f42c688a1113a 0x380c4b981fd15b6 0x1f045248ac11cfa)))) (q (q (q (w 0xd34387871118da 0x17041d48751140a 0x24ec07784a104ba 0xcfc1e6895b00b2) (w 0x8a46f5447793aa 0x3a5a254ce03094b 0x15546358adb0b36 0x292473e84a902e6)) (q (w 0x16c17a8583079a 0x19448b806b142e 0x1ddc47288350526 0xb5c13e82eb08ee) (w 0x128412e85c10ea2 0xad42048c47146a 0x90400383a91046 0x275419f80ed06be))) (q (q (w 0x1f044d380591276 0x245c114817482e7 0x16449d89a700ca 0x61c0fd895682eb) (w 0xea414988331006 0x380c0ba447784ba 0x245a0bac05b0812 0x16c0328175094a)) (q (w 0x24ec4d3824108ee 0xbac17a800700b2 0x12960898d2482eb 0xbd40ba84a91905) (w 0x19448b805b05d6 0x12941af824108ee 0x24ec003833f04fa 0x2a120bac9a700b2))))) (q (q (q (q (w 0x31ac175c59b1d2e 0x12941e688af0aaa 0xc345248e7d182e 0x1ac50b817512e6) (w 0x12941af824108ee 0xad4250827d02e6 0x1c1d485c11046 0xcfc02c893b134e)) (q (w 0x160c4ea83cd12b6 0x5cc6028a4482e7 0x31b467b417393aa 0x348a0baca2d067e) (w 0x5cc516817512f2 0x19dc3eb417393aa 0x1f043fe87131492 0x844035818711da))) (q (q (w 0x24ec1c885d5142e 0x256c076875300b2 0x3a9a0bac5ad024a 0x108c10887fd1cfe) (w 0x1dda13ec13d0ea6 0x200c53288e31d2a 0x9f451642f58ffa 0x24ec1c885ad02ea)) (q (w 0x4944ad80ed00b2 0x9f63a982f482eb 0x208a17ac2110301 0x9f40c0430d881e) (w 0xc344b9813503fa 0x16449d83eb0722 0x3b4092895b0ba2 0x285a207c0591276)))) (q (q (q (w 0x16b42e98bf908b2 0xe5a23bc0591276 0x245c02d8c970052 0xe4413e84df030a) (w 0x10bc61183cd07d6 0x24ec68081fd026a 0x11dc516439780b2 0x25cc1cb84778b82)) (q (w 0x269c1af8c77080a 0x1c0b980591276 0x1642e8893a872f 0x1c20783968943) (w 0xbd21cbc9a702e6 0x32207c39104fa 0x25cc202847b0152 0x103c09681351c3e))) (q (q (w 0x16449d80ed02ea 0x307c50b40a987d6 0x61446d806b0eee 0x7f4672827d14ca) (w 0x5d63a98391026a 0x5d4207c30d12e5 0xfac02c893b0152 0x19244b940a99a02)) (q (w 0x11ee2c68a2d061a 0x2dbc46d87770e22 0x4f41b7885d14ca 0x24ec1c880a9145a) (w 0x17441f5875300b2 0x172a054c0591276 0x12a602c893b0b5a 0x24ec1c88ce5081d)))))) (q (q (q (q (q (w 0x2aa207c3eb00b2 0x10bc09a817508f6 0x1c4418689731a02 0x29945b788db0eee) (w 0x22bc254840f10ba 0x1cec1a180a9094a 0xe5c39783310e72 0x24ec4d3839107d6)) (q (w 0x5cc3a9800700b2 0xd0c09388ae8153 0xdc20bacc6d0157 0x9941b584010672) (w 0x163401c86470c92 0x18409e87530722 0x297c79088670b0a 0x236c01cc0f710be))) (q (q (w 0x1ddc6838ea711ca 0x99420c85bd08a2 0x84409e803f146a 0x1c9c76585ad145a) (w 0x269c1c88a050932 0x1d4c00380591276 0x342c3da406181b2 0x1a7437087a51492)) (q (w 0x1c4c3878d2f06da 0x299445d88e10eee 0x17a44168831145a 0x1d4c1c882651156) (w 0x342c47c40d98ba6 0x16449d83911a5e 0x1dda07bc7a30ea6 0x238407b830d8e26)))) (q (q (q (w 0xa4c416883114ca 0x1dbc6f88d670cee 0xefc63b87530722 0x1ac2e9835f0482) (w 0x3de02c893b142e 0x2994470830d06e1 0x1d4c149882d1062 0x7ec1068356861b)) (q (w 0xd5e68080591276 0x306452487a704f9 0x297c2fd858d08d2 0x341c0c287110ffa) (w 0x4f4186825d06ae 0x28d434180f7145a 0x285c2e9806b01b2 0x5d4457855500c2))) (q (q (w 0x16449d8391084e 0xefc6808c770ea6 0x308c16b835f0482 0x5cc00380a90156) (w 0x12ca07bc4a5134e 0x33a0bac2971da2 0x7f448b89730642 0x2d0a13ec1fb041a)) (q (w 0x25cc0dc876f1c2e 0x4f409a8e99145a 0x28d413e8175025a 0x1a24343802b01b2) (w 0x15fc50b80930892 0x31b4457855500c2 0x24ec1c88361084e 0xf341df8d0100b2))))) (q (q (q (q (w 0x308c16b835f0482 0x5cc00380a90156 0xae07b84a5134e 0x15fc2aa8c6d0889) (w 0xac0358a1708b2 0x269c05580591276 0x129423b80f7094a 0xdc2015c0591276)) (q (w 0x1f045328a490cee 0x3a9c030c7fd0e26 0x8443a9839105ea 0x1dac677814a8127) (w 0x1dd402c8a491a16 0x2ae09681350f82 0x3b4092895b0126 0x24ea049c0591276))) (q (q (w 0x341a055c0590156 0x340410883c700c2 0x3b2c50b806b0156 0x24ec4d383910126) (w 0x5cc3a9800700b2 0x2922030c4a10152 0xdc4048825d05b6 0x1ff43898a6514be)) (q (w 0x17a41e38d07146a 0x4f43a9839100d6 0x236c07780388123 0x341c75382e911ca) (w 0x11441b581090eee 0xe4450282650b7a 0x844048813d0ea6 0xe401f8a348073)))) (q (q (q (w 0x269c1088091142e 0x109c02c893b000e 0x28b4250802b006a 0xae680817300c2) (w 0x614683804f0ff9 0x2ddc52240398b82 0x269c50b85e9146a 0x5cc01580591276)) (q (w 0x2efc0158a451b16 0x288a027c02b148a 0x7a406740618c3e 0x445074091904a) (w 0x2a632c8ccc8127 0x2e7a010c0210555 0x261c15540ab82c2 0x1d843de8786819f))) (q (q (w 0x2c5400980430ef6 0x3663c08a9d0eea 0x285a077c0791b81 0x28641e780f78f7a) (w 0x10c511414b9182 0x5d63de8173945a 0x19243a2878b1841 0x28945d289750292)) (q (w 0x10144608175145e 0x1dec3a583cb0632 0x23045cb83cf02e6 0x17842d683cf02e6) (w 0x20a40a587810bb6 0x2cc20a5c0d90556 0x130c59c8b1f05e6 0x1e0421a83b50ce2)))))))) (q (q (q (q (q (q (w 0x8645d741b98652 0x25ac50d89cd145e 0x81c065427d9226 0x254214bc9750ff2) (w 0xf54568801301e6 0x9f414b87bd02e6 0x100c20384051ca6 0x289408083e884fb)) (q (w 0x7642098cc9145e 0x29ac4b4429787d6 0xdcc2f686491992 0x4d40be42e987d6) (w 0x25ac4e68a2717e6 0x10341748913133a 0x231c1a68e5316ee 0x2f2433e417d9c8a))) (q (q (w 0x1d1c50d89530c3a 0x32c1f48cc885d3 0x2542065c3eb0202 0xba406589691312) (w 0x5d414b8e4502fa 0xf441e981730e8e 0x19c4296854104fa 0x362c0dc88c7086a)) (q (w 0x15da065c7810bb6 0x28bc69689a9052a 0x1ef431b81010bfa 0x2dac1e181730e8e) (w 0x362c0dc88c70196 0x2762065c7810bb6 0x4042bb88970fca 0xf540ba417d8e92)))) (q (q (q (w 0x286c32380f312a2 0x2d2401689f284fb 0x1cb42f084591676 0xa5e5a782958e56) (w 0x32e06c80cb0295 0x4f459487fd038d 0x1ef417842e98c8e 0x3ca186c0cb05eb)) (q (w 0xf54507894f0c8e 0xec50c877b0eca 0x30144e4830d142e 0x283a01dc14b0196) (w 0x286a065ca0d1702 0x32c0dc82971b6e 0xec2d685c70b76 0xa3201dc14b069a))) (q (q (w 0x176c1de81730f7a 0x24b42af80cb8f02 0x1df2079c0d90076 0x3cc550892f052a) (w 0x6e40a5834d0eea 0xee06c803b125a 0x283a079c2f30511 0x200c3e6814b9c76)) (q (w 0x6e63c085ad10a6 0x29dc59386cf05c1 0xccc0dc8a8f142e 0x2724394872b070e) (w 0x1e040fd8c050ef6 0xf5417a8a168373 0x6e601d81b9129e 0x266a14ac34d1241))))) (q (q (q (q (w 0xa5e4ce899102fa 0xdcc45182291215 0x151c44b8143100a 0x4040be861d0aee) (w 0x28920a1c74703f6 0xec0a189cb04fa 0x9f63de835a8287 0x16b40b982970286)) (q (w 0x1e043bd85fd1bae 0xa544638c051b16 0x27fc38141438372 0x130c40a42958e16) (w 0xa5e194870b052a 0x1ef40b98b770d9e 0x1e046eb8d8b0f46 0x28920a1c1b90286))) (q (q (w 0x1dec2fe835b0026 0x20144c68ee285c3 0x28940808577112e 0x1d1c3c085ad145e) (w 0x375c6c582e102e6 0x7ec0dc81430bfa 0x362c06541438076 0x3640a180cb925a)) (q (w 0x16c00f842c8287 0x6e61d28bc70722 0xb862c18d8b02e9 0x16b44ae8b450371) (w 0x4f430e87450a8e 0xb8451289d7079a 0x160c0fd80cb02e6 0x30143c085fd1b16)))) (q (q (q (w 0x3da065c2ab0022 0x99418140f78022 0x32c07b82f08373 0x32e0a180d90076) (w 0x17f451783cf02e9 0x32c0a58dd71b16 0x2bda065c1430556 0x3de3c98653036e)) (q (w 0x50e3b58653120d 0xe20a5c4810989 0x237a01cc649026e 0x1d3c51341758646) (w 0x20a415541b78ea2 0x124023837685c3 0xbd667a82aa85e3 0x285a181c3291b2d))) (q (q (w 0xf34155430d8f8e 0x1f041e28a188633 0x21c4366430d861a 0xaa190c4f10a6e) (w 0xae5168173063a 0x254218ec0591275 0x1c221abc61d0c46 0x1f1c013436b8a82)) (q (w 0x9c1b58232804f 0x230467a8c8303da 0xbdc1df8b6b079a 0x1a82013c6a11046) (w 0x1f0419f8027189e 0xaac1e782ab061a 0x7b62ef85aa804f 0x10ca1b5c4091071)))))) (q (q (q (q (q (w 0x150405f43738022 0x1c241c081eb009a 0x9fc16c873905fe 0x1363b883090dda) (w 0x1c0c39587390455 0xd3436784a31e4a 0xc6c1e9836b004e 0x139c44540bf9072)) (q (w 0x18341b382c702ca 0x1b3c46f82970466 0x106c63a8ef700f6 0x9c45638b73009a) (w 0xc6c05f8be71332 0xc341ea88390786 0x1361b58027069a 0x15da05fc6f704d9))) (q (q (w 0x5962dd87470202 0x7ae1e787bd0639 0x285c4b98207078d 0x24e0498a1684db) (w 0x9fe37584890cd1 0x1d142a385af0299 0x2eca0a6c0130086 0x214c1aa42978c7e)) (q (w 0x87a163c7470666 0x33a210fc009007a 0x1d7c65842d982ba 0xc362a984c68613) (w 0xdae2f385db0779 0x21aa1cbc13d1ae1 0x10b21dec0fb0c52 0x4d413643bf8722)))) (q (q (q (w 0xf36006881e8787 0x24e2f085d70125 0xf3e42e88030305 0x27721f4c38714d1) (w 0x21344ec44018196 0x10661c38181081f 0x59e2ac81670b49 0x1e62219cc1b0781)) (q (w 0x17f45cc43bb8776 0x14744918b2688a3 0x1b3c313870b0e06 0x32c24c89a71bc6) (w 0x1b943d4445188a2 0x11ee71c849688ef 0x36d2240c46517f1 0x6c4d3448988a2))) (q (q (w 0x2ed200dc76b0912 0x269400d899d0f8e 0x23e200dc9a908a2 0xcb45e144898da6) (w 0x18cc2bd44a1845e 0x4644bb44a38232 0x1d4c09a82028953 0xb6623e82d88407)) (q (w 0xaaa23ec6270869 0x1d1c72f4125824a 0xece0d483b2895f 0x1f2c3e0801b1325) (w 0x1bc473587b08037 0x1ec405689448967 0x2f7c4c940ad8f1a 0x6e00d89a508a2))))) (q (q (q (w 0x1602228c65d1a9d 0xaaa25dc63308be 0x194c47d4117822e 0xd0c15544c389c6) (w 0x131e20f821c8687 0xaaa1afc35f0555 0xf2c155437f86fe 0x47e08f82aa8797)) (q (w 0x4aa094c34d0251 0x434155412b869a 0x44e08982aa821b 0xaaa08dc11b0555) (w 0xcfc155424f849e 0xf9e1a683e6867f 0xaaa1efc34d07bd 0x94415543418682))) (q (q (w 0x95612a82aa84a3 0x96a12cc2590555 0xd341f1425b869a 0xf861a683e087c7) (w 0x2eaa1aec35d0555 0x320c15544cd869a 0x137662a82aa89a7 0xaaa26fc8490555)) (q (w 0xd3464a44e597ee 0x13c64dc82aa89d7 0xaaa27acc230555 0x2d9c1554501951a) (w 0x48609082aa8a23 0x291ce990555 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,1805979735667294212),(3,1134999473396588649),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,2072663),(9,16979255381),(13,1376296),(15,106115020169352),(16,15503646772),(19,869295341517209652),(21,9298122889584891101305),(24,139649050722388),(25,1148556452505288806),(28,2454463747326404766710851002638344),(29,136902150979656),(30,995412629462950021),(31,9298199455175730495609),(32,1148544913472233631),(33,138546787311701),(38,9372085506265330950216),(39,9298118385985264091260),(44,138550613057660),(46,693273021577830168732083888135),(48,1135023662652170269),(54,1116962534630023253),(55,178283314408939000453610389508),(63,9298127371192272715900),(72,58336574470668106882711688),(73,1121515618522071112),(78,62871559003799854209179781),(82,56494542842844045061542538519756570630),(83,3914977999496187675971710406951044),(84,9408956492909435781240),(85,8523368657784918974599),(86,631425893670504620832362758300),(88,92362802389045),(89,972894630655205523),(90,62870636594538024132509831),(93,17047683264),(94,1144050657613242540),(95,9408879933364702208172),(100,9371815253445391384600),(101,16711688264),(103,9408969986661927780404),(105,1148557009710989532),(108,16711360584),(110,28317776302992558027903688022739890441053253287940),(113,232759326963731770060076130335),(115,8523382169133892935827),(116,1117010368754556953),(117,7748474768760792842387),(119,7969898751339229552775),(121,1035932929870848134),(122,968384431541919879),(123,631415919036265033522105000068),(127,140203236540614),(129,20106967047813607353775170580394483732),(131,76167972019532010070442038),(132,2454443940286366640565195148410902),(133,9150292209824074612856),(134,84122639949876),(136,990910679572783251),(137,117107988783156),(138,65289410570969868984828037),(139,86321931657268),(141,84122639835188),(143,117108257234996),(144,97867072053300),(146,117108525670452),(147,14295670917),(148,5756068780064155664437),(149,7822122130718134927413),(151,693273021504043187489376247827),(152,14647012062339038109700),(156,19608202243916197124102777795615334407),(161,1148538315999994006),(163,314463369556566863255616004127),(165,7969930302377963323527),(166,186922815889428),(168,212945636025492529259076435972),(169,9150301217023463555192),(175,855784545856987271),(178,12544348967910376906777),(179,9076798002144061153427),(185,138552828133500),(186,112713432309933),(188,77077212323181371967471769),(189,77078171409751417705103480),(190,37782178881774035107487769),(197,67962460577096589955951829604918042644),(200,262474421489161483201370275844),(203,140204712845505),(206,99135754527531525179252744),(214,17281748995341499459411999600389816328),(217,9335052420825128099997),(219,126458199482487),(220,17115717210137278237742970286637260820),(222,2393557092255555536858890199359513),(227,10330568524684251570193),(229,9150409306713055330424),(231,1071986467445186736),(237,693275137234939515924220420116),(242,9150485859658302169097),(243,869296994207924383),(244,106114751635601),(245,106115019825176),(246,609133602755144512689227243670),(247,122607224676495),(251,139101174235295),(255,389300641935232441916208542080267184160785),(257,20106926453279003404306745268128391185),(258,217894373831218552184353488904),(261,139101174227097),(265,1022565072027804383796517068822),(267,2109588495873798739760253547741201),(270,1148553159608090783),(271,65894427121817113412665477),(274,124807321936022),(277,74357756485899307592335528),(284,64383085325809398305849481),(285,15973351597),(286,1017926228882399405),(287,623987674226953477861527462021),(291,36573252918026623925821462),(292,1135026966690889852),(295,92919806599220),(296,11342749748),(298,11611185204),(300,11074052148),(301,774711505958502453),(303,93696437024583479422476329),(304,106111194005532),(307,32702415028987521927355516847590023453765615820804),(308,886458763716739079472035536943),(310,5679698671254388260699673343500310),(311,93096623153727417405054996),(316,42374213577181429352227435052864430230),(318,136905774571606),(319,127008023109798),(320,9076667383459068846230),(326,136899399237656),(327,99135754527523827859398673),(328,89468074721833483308965926),(330,9372008965413839175854),(331,12618104421207048380438),(337,99135754527523827993616401),(338,255041944922882352690147565590),(341,1474612),(343,140204712902852),(344,139104798277800),(345,1806001728584532012),(348,1148518521837527190),(349,105565197295772),(350,12483674284),(355,15790975907838814494740),(358,17046683737),(362,130302598029444),(364,7969961827575354613913),(365,17114652838),(366,9371765728147973546037),(367,762606125114837128110189740037),(368,106115154313268),(369,77075773310452154306338839),(370,6653432566578523140752670048976900),(371,1148555358832697527),(372,2576083923406879230444645222916113),(373,5172638437512023399232252767617180),(374,16980582613),(375,84628054252205135909535761),(376,104465886683271),(378,1148539963723669556),(384,110512731136133),(385,114362968187049),(386,14610298719827592028177),(388,12617969311019002421279),(389,140204511649982),(390,986407079945412756),(393,2454429081983027260147209089753119),(396,12953296948),(398,138550612819992),(400,4021755042524284944400),(402,139102180974737),(403,103366625961301252495368217),(410,108202919607636518030991401),(413,591804859687790478531419766951),(414,1148544912532709545),(415,12282388532),(416,12550823988),(417,12013690932),(420,15503909071),(421,1035927981531652233),(423,138548666638360),(424,1387139475112755220),(425,8376890210369236453171560085528607),(427,116558702551133),(429,136905774579798),(430,11074183220),(431,97867541938228),(433,1148555359436816562),(435,1139529467276370068),(437,9335174016915488710680),(441,139102583791737),(442,17281748995341499459411999600389832712),(443,104465886920854),(447,1107989974219931700),(453,126457260597391),(455,819738703185846329),(459,963857185367072791),(461,299617156656059777922722201620),(465,1108012517094449353),(466,2535588428842845786547071446360086),(469,77078245480481431196590214),(470,1071986468653228208),(471,139102181253313),(472,84931355762405548220669977),(473,124826092160020063264694301),(477,139654890217690),(478,20771540409080593310691008480488431641),(479,92362802389017),(480,9076667379610174193814),(481,46528091514915948631651731727609749529),(482,140204712665271),(483,84627500849882925092773910),(484,15839125671),(485,12953428020),(486,981900731069595794),(487,93997229354209715719143432),(491,1148538315798208669),(492,69823399128566814393819289),(493,17282053251296826103403107055718154262),(494,1062973771504853198),(495,864793394580521013),(496,1135012671697289269),(497,138551351279669),(498,1148556456263803036),(499,1135009372222750773),(500,2393542229418190921537392270819348),(510,9150346253019401756792),(512,136902620020800),(513,106115691372716),(514,106115691282591),(515,140200686117036),(519,10367633149618316058644),(522,8438096456904337566030303368257556),(523,7932969247040450429078),(524,309511608218757147048789852180),(525,905329639316308121),(528,1004420928699408543),(529,84628017358724685340286996),(532,9335047910077265846336),(534,11274756136),(537,74356059205296692323942550),(539,1491011),(540,11437445230550093045801),(541,14362288214),(542,32039670540121858879045636),(543,140200685862964),(544,108311694327940),(545,109411205955716),(546,116008275722372),(547,124804368744580),(551,2804229396311381688324),(552,1148553159339507871),(553,77078171553884201188122744),(555,12953542708),(557,7969952822025367265413),(561,309511609399492896150295822365),(563,954875284611965060),(565,12953436212),(569,2454463747326441687233791936340006),(571,4259615216634865371870020713575019373090258988),(572,136353669652505),(573,569519521350397852855865434266),(574,139101174481056),(576,972895731307413637),(579,16980123700),(580,1148548212007297217),(581,8191327264457945718919),(582,1139547059529613432),(583,136353804632183),(584,66196658576715274691739783),(585,1035941177416278150),(586,1035945575462789254),(587,1035945575865442438),(589,19275530104648536072677763754773184541),(590,116556353429588),(591,16577822916),(592,7674768878700193783944),(593,7969952822025635733657),(594,9298118379386046562428),(596,959382182841000089),(597,1139540462057152705),(599,11363757330148522106900),(601,9408965512754483560623),(605,972894631258988692),(607,2454463747326441646688199405412374),(608,84931392511760914035556374),(609,77078097834465200302645448),(611,1148553159608033439),(614,864791187838902297),(616,140201625657503),(617,1148524020133707828),(618,1148557007429116085),(619,15053020595190753755202),(621,112709740839044),(622,7969952822025031721012),(623,16979968052),(624,113809252466820),(626,97866468073524),(627,120406322233476),(628,36573806464465124410597401),(629,138550210428981),(632,1148557007630098484),(634,106114550038580),(640,7969952822025367101492),(643,1148538315932745878),(644,69521204585161854402232454),(646,999917329071923353),(647,71334740861516989099909265),(648,106113543577652),(649,990910679572979859),(650,959380530352267398),(651,309517654065484471737440968733),(657,959351393092788276),(659,9187478466036428349572),(660,131402243891334),(661,71939277558301698171330705),(685,959366236432547864),(690,12544200349672429617172),(694,1148524019664019609),(697,896314743211597958),(698,112713432170669),(699,102763306875727848363696148),(702,693273020434118518765669982216),(707,9408843892471847182400),(711,12618126937555850543126),(712,1906764406486890619787100750528532),(716,99135717629532080812924953),(717,138553297854620),(721,999917878962077846),(724,9408812373322373521543),(729,124809201172684),(740,1117002664724045849),(743,10330505474838150430737),(756,3800421132487614603289),(758,126456051982423),(763,62645041573335752944782996772183531545),(764,12986917703841495646235),(766,2089209),(768,9408956492908697215096),(774,6641530511650326749316),(779,9408947481310657765533),(780,103366958002694579468787734),(786,9408965512753543741599),(787,16980123825),(800,14610393321811133169730),(805,1144034165945630846),(813,12953313437),(815,1017930627264356485),(816,19608465930102068645621777045601361942),(817,1148524020132798487),(818,1022569908321486752808014635049),(822,107764287611028),(823,1139531116745236676),(824,1704127),(827,9408974452871380934695),(828,869299193499558033),(843,8376895164849698054275101964558358),(844,2454389456415757203387290262618132),(845,810733705035423879),(848,139654889193593),(853,99517144965267),(855,140203236368577),(856,990909030104375449),(863,11437553313092724842521),(864,1139537714150539464),(865,2089306092920198452038083394478102),(866,1387199398697934868),(867,89464975227449398050234376),(870,200118431744044),(875,693273020434118525363209576453),(878,9335070422577039343748),(879,136347294294101),(881,74960153085638142573183096),(890,1148544913740849359),(892,62645041573335752944782998421450973209),(893,1144045712428351662),(906,139652339015799),(909,1139497577679945758),(934,136352864346199),(945,767558491468895913001538101270),(947,1076479072627450006),(962,1035947224730230935),(964,1040437629076996246),(986,140203706269886),(993,138551351042169),(999,140201625723056),(1000,1751936540138848260),(1001,14499438108649850052614),(1002,1787965337157812228),(1004,32038895664264827462058000),(1005,1823994134176776196),(1006,1842008532686258180),(1009,3514653),(1010,3547445),(1011,124825944559043676800860182),(1012,1769972931565568044),(1013,140203773141149),(1015,15089733919008555704326),(1016,7859249837935705792647),(1017,3481873),(1018,3547409),(1019,7416311777694326096007),(1025,3514649),(1026,3547417),(1027,46527969778375318000805243712182624264),(1029,3416349),(1032,3547421),(1033,3383583),(1035,15503827145),(1037,16979968157),(1038,1144053406526062620),(1042,12953436317),(1043,869295344135151761),(1045,38388006873161903863152660),(1047,1148524019664003225),(1048,3481897),(1050,3547433),(1051,11363446580124294914068),(1052,16980123822),(1053,1783483730447679532),(1055,1819512527466643500),(1056,140202632290487),(1059,117111478493331),(1063,3449141),(1066,9371981927318366920809),(1067,10367592617771425742868),(1071,3547447),(1072,8375646055617254277252),(1073,106388940528352774368518161),(1074,299612622593791787319033012246),(1076,13154754729),(1078,972891882211803271),(1081,9408947485157673500831),(1083,16980345028),(1084,138549069291550),(1086,3449161),(1087,3481929),(1088,3514697),(1089,32947139699609123953328172),(1090,14610298737421724516418),(1091,130869429986006400537894943),(1092,900800198816596040),(1095,3416405),(1096,3449173),(1097,84629271876933286239608852),(1098,3514709),(1100,1139516820879040665),(1103,2089306092919866334079714331009046),(1105,84628054252205135909519377),(1109,732891635790277066021579030553),(1110,3514721),(1111,1134987379439861884),(1113,17046364225),(1115,65289927048272686871511094),(1116,69519950026403262925840521),(1117,3383655),(1121,119860794826885),(1123,92362802372633),(1124,1765480330611507246),(1126,7859114700806403817619),(1128,693273020434019439573867872264),(1129,1148539963052384409),(1130,968380035039117471),(1131,129756332138661),(1132,419247152002633911266214393359402937663492),(1135,13758963888),(1139,140203236270263),(1140,1117012568181407864),(1141,9150409303414520447096),(1142,20106967047813607907177487843408904200),(1144,3416445),(1145,7932955736241568268441),(1146,1040451374985887949),(1147,3383679),(1148,1148539965200146604),(1150,1387175209375014932),(1151,16980435108),(1152,6896781871368011104488712133058580),(1156,124258304303237),(1159,15839387824),(1160,84627943571747291191779350),(1165,8191322758108935544991),(1167,69521167687169556727668870),(1170,819738703185780789),(1172,118211795869897),(1173,1148536666665394383),(1177,7261870192367526728186649626689543),(1178,16979976359),(1184,139653413183653),(1185,103366958029716727928602697),(1186,864796143896592540),(1187,114856734306271119425831004),(1189,138555109138552),(1190,309511609325692409056575504413),(1194,11363577186163427287069),(1195,106114617499808),(1199,140202632208556),(1200,136902083592256),(1201,139102583783488),(1203,93091900048575593386975273),(1206,1906764406487333341657515841339414),(1212,106115691372725),(1213,819723306197762076),(1214,93393873249063318258499606),(1215,11437274089914821238809),(1216,113643491678315167663718441),(1217,74356280566225577106915463),(1218,16980336853),(1221,129756131041456),(1223,1017934476562047109),(1226,869278299288141848),(1231,1076464776828543126),(1232,98967322140804),(1237,13872496536165005320245),(1239,1148518522240204950),(1240,36574359943365023043592217),(1241,968391028141875336),(1242,1062963875161890992),(1245,9408965508355497320620),(1250,67),(1251,299617156656059771325451018260),(1255,735372957178896372704135806996),(1256,16980435137),(1271,140204712845519),(1272,113643491687314119574593577),(1273,1017921280006226052),(1275,1130522268155822230),(1276,3813588059840100953665745196412329075820142596),(1277,950367285595668612),(1281,1116972980930379896),(1283,127007888842916),(1285,76473265944738765915865238),(1288,1035937876733272169),(1289,8191322758109136871577),(1294,136347965653079),(1295,1148544912935469256),(1300,5030552625516973389041000359534712),(1304,139103724642480),(1309,2150190453584401461496005454520324),(1311,11363446580123690835993),(1313,1148553160883183793),(1317,15839584420),(1318,12618036868861838114889),(1319,12618036865563303231567),(1321,92367097372725),(1322,1906764406486890619787100750528520),(1323,3210048751587784073224),(1324,1540278906014392345),(1325,1387155418165714969),(1327,3383639),(1328,103669226351082535891025928),(1330,3383607),(1331,2547993),(1333,2393542236369772647757286555721750),(1335,9150287705672744869909),(1337,74960817064825511073480744),(1339,16980590812),(1340,129756667912356),(1341,2352977417766673953283129603203080),(1342,968382234062151812),(1343,9335115471769868869780),(1344,139101174489247),(1345,140204713017564),(1346,1148539963723669676),(1347,9408839395470833500310),(1348,9408812373322977501337),(1351,93091900048575593386844185),(1353,12618144951403463237657),(1354,17114652807),(1355,139104798736604),(1356,7969862721992052097160),(1357,8006751685094735937600),(1359,977365239832674376),(1360,977347095474798616),(1362,16711753881),(1364,2531613),(1366,17114833116),(1367,9298194951023394496617),(1368,77076142159802075190575246),(1370,623997346740324037168890609694),(1371,9408965512753074151583),(1372,905329640121639065),(1373,9335169515514951745656),(1374,31060032055518113687527301553520585352446738636820),(1375,1130507972356915350),(1377,1148518521434792086),(1378,1148518522240098454),(1380,124825428261900238379884582),(1381,15200540505685084471328),(1383,16980394180),(1384,1139528367697477686),(1385,11363739315200122454036),(1386,2352987311010934225596850825756684),(1387,7896071221203576725568),(1389,1148539963052540076),(1390,2793757),(1391,2352987320683521518249789710565388),(1392,1139528917520589001),(1393,15975416359963360264212),(1394,7969952819276588228756),(1395,38387674831768577091616788),(1396,9150274193224595308596),(1397,507587455961990950708201242668),(1398,1148553159809441964),(1399,140203773083820),(1400,106115154288793),(1401,136903425761364),(1403,968384434159108228),(1405,7895918115861831000198),(1406,3088693),(1408,1148522370866495638),(1409,14647097636781151133702),(1411,7895909108658213396501),(1412,1121476580557750398),(1413,1564849),(1414,3416373),(1415,631418941461494533986939224198),(1416,9408947465916823994534),(1418,977365239832690760),(1419,1107989974220087446),(1420,140200551833772),(1421,17114800344),(1422,93696104730988573517619222),(1424,16913473601),(1425,16980492496),(1426,7969961814377993674887),(1427,139104932757704),(1428,1022566885453503851782761398294),(1429,1144045712428294318),(1430,84627943571747291124670486),(1431,106115624149152),(1434,74961259836229473207877752),(1435,12618117933655130685462),(1437,972894631594893460),(1438,67103426741923787264565398),(1439,15168315597),(1440,1139529467276443853),(1441,119861063303365),(1442,9371648634557662142485),(1443,140204444295321),(1444,124259109773476),(1445,9408970011955728621740),(1446,6896781871367863517009380454408212),(1447,136905708183753),(1448,106691540900119108827791368),(1449,9408965499556988379308),(1450,5829855722268025618455),(1451,2535593389368047305812987735097364),(1452,136354877857879),(1453,136347764326487),(1454,11363716797751875772452),(1455,1116998264529788953),(1456,124827752556162073682960457),(1457,93696104730989123407880230),(1458,93696104744499372399837215),(1460,2150158270771006118234128973406212),(1461,12953534641),(1464,9076870067985174896847),(1465,113812943798447),(1466,12544182333624451244061),(1467,2040039),(1468,15168282820),(1469,16711852185),(1470,1071976571437711533),(1471,136902083584064),(1472,16711868629),(1473,950370032562618505),(1474,140204578291884),(1475,869295345141801113),(1476,232759326963731764562383650841),(1477,130855776870576),(1478,139652943683742),(1479,139652204830804),(1480,1148524020133961863),(1481,140203236270257),(1483,139650191564854),(1485,122609909473438),(1486,9076667379610442629286),(1488,990909029500035219),(1491,139101174423712),(1492,16980394148),(1494,93090424309049696622772249),(1496,139103657705574),(1500,7674714813513627435144),(1506,19275672138467955724196192034754838548),(1508,106691983621979625495109661),(1509,1148557009711120574),(1511,869287647889318033),(1512,124259109470341),(1515,66498779337617298539855896),(1516,1107989974219931699),(1517,990910679572783237),(1518,972894631460675720),(1520,1139516820409344160),(1521,959367336615452819),(1527,7969961819875954598024),(1532,972895731307806868),(1533,77078097771412606093090966),(1535,15973589168),(1536,113260906135695),(1537,89765988985562362099695624),(1538,2039991),(1539,92919873872017),(1541,631424986976031819071848169606),(1542,129755526881444),(1543,6752269527285920596103),(1544,102763306749625409193877524),(1546,15503630509),(1550,9150553435095270719608),(1552,2393611563733162676467502080507924),(1554,106115154313373),(1556,1107994922022486151),(1557,299617156656059771324041732118),(1558,1134986279256334361),(1560,287233222348656069942127542292),(1563,1139548159443722414),(1576,140202632143007),(1579,1148548762098712766),(1580,99139185693987379016704008),(1581,140203236311206),(1587,138004548583588),(1589,990909030104375444),(1590,117110136520837),(1599,869295345141809302),(1604,9150404799263056273449),(1606,1108012517094187174),(1608,140202632265839),(1611,7047444454062500708488),(1612,1148553160883159219),(1614,16980582553),(1619,1116992766971650089),(1621,1116976274297233449),(1622,1148553159809417388),(1634,1148557007630352543),(1635,1148557008100319422),(1636,869299739899117598),(1637,9408956476415150063646),(1639,77078356169944825700270200),(1643,9408812373322977894601),(1644,9150589481488032718968),(1645,1148557008100057247),(1646,981897982156210240),(1647,1148536114761842847),(1653,9150553421901131186296),(1655,9076798001594171465878),(1656,2353014557480190524965911041089556),(1661,1148547662855405744),(1667,20106967047813607907177487843408920584),(1668,1148557007630295199),(1669,9298163434072474353694),(1670,1062963875161702575),(1671,140203236393136),(1672,140203236507838),(1674,990910129817288852),(1675,812120101089506725772310945817),(1677,108312969494662),(1678,693273021061321334668216442900),(1685,16913006713),(1687,767558489734897463723427094553),(1688,76170370389032406965518484),(1691,7969961829224622252167),(1692,9076798001594171441302),(1693,9335169515514481582200),(1694,1004424227167240348),(1699,12987449131896866013216),(1700,1117012568382709880),(1704,1785005566613209172068741805162504),(1705,17281748935912820717348933904443293704),(1707,1116971880478416921),(1708,138000857333908),(1709,108202698242201285109932073),(1710,959376134184804486),(1711,7969930301278451204229),(1717,1148555360443285679),(1718,140204712829133),(1721,102763306749625409193877529),(1722,136352864346137),(1724,93695551342177711003418671),(1726,9150337241971252297848),(1727,1148538315999994054),(1730,1076486768202145926),(1731,16711868569),(1732,3088737),(1733,16711852233),(1735,1035950524204638342),(1737,9076694401208206639236),(1739,13960323248),(1749,15839584452),(1750,9076770979996407218326),(1755,16711876823),(1759,4990042280206309504225034221305990),(1761,102763085514801162939441172),(1765,954862087519248519),(1766,1148555359906750654),(1768,16577495204),(1769,1017930077441392789),(1770,1112505669616312484),(1771,16711868617),(1772,15168086189),(1775,103366958029716727928528918),(1778,1148557009912316094),(1780,103366958002694580072947734),(1782,124523196739434889154707464),(1784,1126035162276708530),(1785,990910679573217413),(1786,1121513969188143256),(1789,1531270607113789465),(1790,972894631594926228),(1792,140202632265903),(1794,8117540287063193264261),(1797,140204511650014),(1801,1148524020133838998),(1804,140201625632927),(1805,7563957791726800871560),(1807,9076770979996205965462),(1810,5152341173232510891605297156309142),(1812,93696104730988573517668377),(1814,9408879927867479834831),(1815,140202632405182),(1816,972890232944361608),(1817,138555176222785),(1819,9076798002144061571207),(1821,2040023),(1824,9076770979996205637767),(1826,86871888756769),(1829,869287647956377735),(1831,972891332455989384),(1833,139652339318879),(1835,8523368650087397916807),(1836,1130525566757953671),(1838,139650191532151),(1840,129756332302505),(1841,139102181138601),(1849,140201759989950),(1851,999917878961578119),(1856,140203236450505),(1866,11437508280944943357974),(1867,1004424227301474462),(1869,113643491687322916674248729),(1873,9408960991561059467416),(1875,20106967047813607907177487843408920596),(1876,9150404802561591402519),(1877,31133049917339088586006553),(1882,869295345141883030),(1883,13758963876),(1890,1022438075987951764),(1893,118211795820692),(1897,16711131190),(1898,977398225181523992),(1901,1144036915731349662),(1902,1135017066924834897),(1904,136901412503606),(1906,136905774579814),(1910,262470492037476332790507159556),(1917,139653412757623),(1919,968389931113570457),(1921,129755526832261),(1922,130855843791021),(1925,136352327770232),(1926,14610298740171107565634),(1931,9076766458802244731033),(1936,1022566885453503851782761398297),(1940,7969952794534355320979),(1942,7969961814378463568008),(1943,968378385771577497),(1944,1035941177416278183),(1945,7969952812676565639318),(1946,7969714099905612619911),(1947,972894623742074901),(1949,2150098843603716468584700197396484),(1950,1837514832556367876),(1957,7969952790685863182469),(1958,1139547058119573532),(1966,17114652870),(1968,9371648620261259255829),(1969,9076667379610442629270),(1970,1148524020133937302),(1972,9408663734191759081622),(1973,16980148388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaaa29bc34d13f5 0x357415545498d56 0x15861a68dca8abb 0xaaa15dc34d0575) (w 0x19b4155401f803e 0x15a66ea82aa8ac7 0xaaa2b5c34d0db9 0xd34158417b82f6)) (q (w 0x15ee48482aa8563 0x251226ac4d50555 0x201c155457f869a 0x49e09382aa8b0b) (w 0x18322c5c34d13e5 0x144c1554597869a 0x167e1a689a08a27 0xaaa059c0b30555))) (q (q (w 0x25e415545a59722 0x8f611e82aa8b7b 0x12422e5cdd90555 0x156c1554491869a) (w 0x175e1a6869a8ab7 0xaaa2edcc6d0555 0x3564155405980b2 0x8e61a682388bbf)) (q (w 0xaaa18ec31d0555 0x1294155402b8056 0x179655c82aa894b 0xaaa0f5c1eb0555) (w 0x3054155404f809e 0x2b61a680ac8557 0x35a1a6c43b1455 0x1b452340d78a7e)))) (q (q (q (w 0xfd41fd883e80db 0xc3ed87fb029e 0x15f6033857c829f 0xccc1b8825f1e75) (w 0x1c2c27d869284bf 0xf3c1b844fb8da2 0xb7e07e82de879f 0xe1c5b183f704bd)) (q (w 0x28b212fc2450486 0x28bc15883f78f7a 0xac614585fd0ef6 0x16b4114857d1225) (w 0x196c3c0843512a6 0x1d745b183eb0652 0x26741c38b77144e 0x214c4018a0f0562))) (q (q (w 0x212c53286bf12d6 0x2f3c48945e786b6 0x200c12e857d0542 0xca41c388530bce) (w 0xac44ce87810b5a 0x90410245e7941e 0x17d615382a100b6 0x8442fa89351071)) (q (w 0xccc2f38a8f145a 0x1e042d68329070e 0x2c1c4a982b1133a 0x7f41f442b182ee) (w 0xac44b5839707fe 0x1d740bb8953160e 0x1e042d68b77144e 0xf541fb41fd86b6))))) (q (q (q (q (w 0xd6c065849903fa 0x1aa45ff85b283fb 0x16d42a38d728563 0xfde3b58d3886b7) (w 0x172650a85c91a39 0x179e30184fd11d1 0x335a2face051669 0x29122fdc5510baa)) (q (w 0x183600886058f92 0xe3e1ca838f124d 0x22ec1b687231ab5 0x184e47288db10be) (w 0x1eba30dc231087d 0x18de3b587930ca6 0x18e6199838906e1 0x184a021c0130085))) (q (q (w 0xcd2309c2650eba 0x184c45d83eb1922 0x1f1c021461391b6 0x194650e8a468c9f) (w 0x19a6519865591ce 0x24e453781650631 0x7ac523466d8086 0x25620bdc17702f6)) (q (w 0x19b40bd810515e2 0x226c447857701da 0x151c32486691286 0x274c36f85b10086) (w 0xf4c52241eb8c9e 0x3d8c7b28a470f7a 0x58c3b98a03068e 0xc141fc83b28aef)))) (q (q (q (w 0x113405787d5019a 0x294392871d0a96 0x1fd44478b750aca 0x19f445888a7114a) (w 0x41429a87490c9a 0x292057c0690c3e 0x223c43e84b108da 0x28cc45388a90d6e)) (q (w 0x384c31e82830cfa 0x1a40578a4702f2 0x170c3a48a01134a 0x14d40fd803502c6) (w 0x187c0828231122a 0x57a0bcc22d12b2 0x291a0afc179085e 0x1c47098915015e))) (q (q (w 0x303c0cc89a50092 0x157c0e282010256 0x1c601a800b1402 0x57c0388c2512b1) (w 0x1c62e181630aee 0x10d20afcc7f0781 0x1ef45238179881a 0x57c1e982c9148a)) (q (w 0xa1a0afc1630ee6 0x291c3d886e90502 0xdec1bb87bd0e6a 0xad41e9842f148a) (w 0x1ec45234283800a 0x19f423a8b508593 0x1a4164864d015e 0xbdc39a89a50d6e)))))) (q (q (q (q (q (w 0x3d8c1bb8a331d6a 0xa0c20187890782 0x24544ac85350c3e 0x57c0fd8231045a) (w 0x1dcc500816300e2 0x215c0c040718b86 0x2c344478900815f 0x1c4515415f8e92)) (q (w 0x1c651c81eb13a6 0xdc20eec1dd16c5 0xdc20f5c263028a 0xa820eec33303ba) (w 0x2de2131c2a91172 0x5840cd428388aa 0x1a4a0cdc0790bba 0x230c26742c984a2))) (q (q (w 0xc163bd8a2a85ef 0xc121d9cc9d1455 0xecc5168a2b04fa 0xc162fe8a2a84fb) (w 0xece5e58b0b0e05 0x9f21fcc5fd145d 0x101c3da45778876 0xc1621d83048b63)) (q (w 0x28aa334c0110875 0x178c5ee466d8022 0x18ea33ac8471706 0x14641e6468189fa) (w 0x116434584cb09fe 0x2e0c2a987370bc6 0x9f227fc675108e 0x291a33ac6690022)))) (q (q (q (w 0x1a6e52286878f7a 0x133c26280790885 0x132c046858a8d4b 0x13744238443088e) (w 0x178c27f845b08b2 0x5244be84ae8b17 0x274c653833304ca 0x8dc3de8a471c26)) (q (w 0x2a6478546a992e2 0x3b44d281a10d52 0x291413e8b591466 0x1aa420d8f0a8d53) (w 0x15402b8aa5148a 0x395c265862b090a 0x13742c58079001a 0x1ac427e8b3b0952))) (q (q (w 0x116c35285390a82 0x116442385e309fe 0x18ac20d8d2a8b17 0x1a9429c84fd001a) (w 0x13fc358884708b6 0x178c03c84cb00ae 0x391220dc58b08b2 0x275223dc1fb08f6)) (q (w 0x29244c086131c26 0x34ac2dc8a35000e 0x10ec00d87c10f8e 0x106c52984690e86) (w 0x18ac242805500ae 0x3472b84cb0c06 0x14e435884fd00f2 0x162c423845b0d4a))))) (q (q (q (q (w 0x11642f184ff09ba 0x18ec046856a80f3 0x110c27384470996 0x116c35284fd00f2) (w 0x13fc26e84a90d62 0x1e622c88470bc6 0x18ec2d986cf07b9 0x34ac2d8803087bb)) (q (w 0x1db4523441b8f82 0x29ec3de84a993a6 0x28ac2dd82110e8e 0x106c49c8a4512b2) (w 0x1cf437e82411b16 0x1e42af868b1692 0x106e22c886900b6 0x1bf43d78b4f0d35))) (q (q (w 0x8443a38a7a89bb 0x24e4522895913a6 0x90414d877f06fa 0x16c03c84dd14f2) (w 0x249c3df82cc8537 0x24ec49c80cb1636 0x1e424c829b0b76 0x13763bc8a2a8537)) (q (w 0x2bb4524429b8536 0x21a43e387c11a56 0x106c395829b08b2 0x23c2cb80e50b46) (w 0x181c59d80230252 0xf742a986030c56 0x131427e85410a72 0x23e03c84590996)))) (q (q (q (w 0x1da4072c7c10061 0x181c59d85731be2 0x281c40b863b0aa6 0x160c008859b092e) (w 0xa0214dc08f0abe 0x1e420183010b2e 0xa06194845910d2 0x1164570866f07b9)) (q (w 0xca412d441b9252 0x3adc46f8175005a 0x165c3698f02898b 0x18ec301814311f2) (w 0x1f046958a49098a 0x116476587c70836 0xa6e14d843b00f2 0x21401182391675))) (q (q (w 0x18dc34d423988b2 0x133c34986fd1702 0x1164011802d05ee 0x2a1c34d44cf9d96) (w 0x1e426785970a4e 0x26ba267c5511d96 0x3c2a27fc8c710d2 0x1ef40188b1b098a)) (q (w 0x18ec75b8ecb0abe 0x1dfc522841b0c06 0x23c20d84cf0b3a 0x205c24b441b8536) (w 0x166c24b44c589b2 0x149e20d808f099f 0x1ef42b983630061 0xf742a986071676))))))) (q (q (q (q (q (q (w 0x157c522852708fe 0x106c14d808f098a 0x106c14d8a2b0022 0x281c7b584ce8537) (w 0x106c04784590536 0x1484591859a8537 0x2ddc28484970972 0x1164047841b0536)) (q (w 0x1cdc141863a811f 0x175c2488b3b06ce 0x23e03c8459011e 0x1cdc2aa898f0251) (w 0x116404785790b02 0x393c006408f80f2 0x14dc222828300f6 0x2f6c08887370aa6))) (q (q (w 0x44604784590af2 0x14dc22285390fe1 0xa6e22c8555079a 0x52e00685390295) (w 0x18b414d81d51675 0x75604781110c66 0x18b40ea823905ed 0x23e22c808f0222)) (q (w 0xf340a5857b09c1 0x2b9459d830d0e6e 0x116404780b3024a 0x11141ee85788223) (w 0x23c05984db09c2 0x21b20eac11108b2 0x14020a5c14b0a7a 0x75211cc57b0e6e)))) (q (q (q (w 0x23c11c84590296 0x1f0c3dd802a8297 0x191c64481b883ab 0x26944e985bb0422) (w 0x13744ac89391466 0x157c3d7803103aa 0x3b4337811100f2 0x1a4c6c986830c0e)) (q (w 0x1cac71b87391676 0x180c059823909ce 0x154c22c808f0af2 0x22ec35141b98296) (w 0x322421182650ffa 0x24e451989a513a6 0x123c03c84dd12b2 0xc41f58cac83ab))) (q (q (w 0x16443fe86470426 0xd8e2e0813d1126 0xd8c1b3c7c713a9 0x106e1d4842c86c7) (w 0x106c234847b06c5 0x1b840ea843b069e 0x1a4c12a8d930372 0x138c08880790abe)) (q (w 0x182459d80ed0cde 0x19fc39c886d0a82 0x139c3958e370d06 0x15e430180b30472) (w 0x52c2a98459011e 0x1f0435041b988d2 0x1ebc1b1c69b03ab 0x181c33781b90dfa))))) (q (q (q (q (w 0x8e4273872b10da 0x23c2bc86030166 0x6e60a5855308b2 0x6e416486ff054d) (w 0x1cac3bc804b00ae 0x2cc11c84e710da 0x6e622c808f0296 0x7ce0fd81f31c89)) (q (w 0x1cac3bc866f06c5 0xd3a164c4590296 0x10b41be8c890752 0x9545768d2a86c7) (w 0x10b63d786fd0d26 0x19243d98ccb13d1 0x2014458867d0f92 0x24542dd81f31146))) (q (q (w 0x13745398939148a 0x1141b182c9085a 0x132c03d80470092 0x1ce471b87790372) (w 0x19bc08880790e56 0x180c3088b3b01da 0x154c2bc86070c12 0x139c43685410a5a)) (q (w 0x23c05982390296 0x16c44f4404588b2 0x44650e87c90062 0x6e62428e770995) (w 0x7ce52281111455 0x1c4d3841b042d 0x13c18e89eb122e 0x10ec12085b90f8e)))) (q (q (q (w 0x1bf46c581b903e6 0x2d2434585cb04a2 0x180c4368541008a 0x139c59d857901da) (w 0x8e40a585530cde 0x11642af808f0166 0x1f1c0278d2a808b 0x27543b6821c809f)) (q (w 0xe427489731992 0x245c0038a3500ca 0x13c655893b0492 0x7543e087c71a56) (w 0x1e0db843b0036 0xd3c10c87c7122d 0x17842ea8079000e 0x1142a0853d0a72))) (q (q (w 0x1e02285d50cd2 0x1c5038f5d01c9 0x1e02284b70abe 0x1ed457686fd093d) (w 0x196616893a8073 0x23e31a862b07b9 0x195c11981d118d5 0x101c01c84350c06)) (q (w 0x1e40ea8d2b0652 0x116400388690a82 0x1f1c29e85390492 0x1e02285d50cd2) (w 0xe62aa85530799 0x1e29e8539000e 0x237a0a5c13d0831 0x18f457641b78652)))))) (q (q (q (q (q (w 0x12402383808373 0x2c643d841f38992 0x15602a8982842f 0x8e636982550d25) (w 0x158c00f807b0ab5 0x11644928395071e 0x3b1212ac36100f2 0x13a451a42c9824a)) (q (w 0x1f1c027803f1276 0xfe03c80110036 0x2ab43808525011d 0x11643678d6d055e) (w 0x175401f843a809f 0x175421d403f808a 0x1cac3d8408f808a 0x34aa1b1c6ef0e62))) (q (q (w 0xfc4348381880e 0xd8c047801108b2 0xe3e1cb8b5486c7 0x1a621c0c0110701) (w 0xaf4762845701da 0x24ec3788603040e 0x1f1c69587b10f66 0xe0410e838f0022)) (q (w 0x16b401f886904aa 0x16cc22c872b0e62 0x17540478eb706c6 0x87443c8079008a) (w 0x4475b83630b66 0x21a404783810e56 0x34aa1b1c459007e 0x1c1b186851cc2)))) (q (q (q (w 0x7540478011007e 0xa6a1b1c08f0022 0x91c4ad429b8aa6 0x19cc34b42478c5a) (w 0x200c46e81810eee 0x2b4c4258853161a 0x9241238c6b01da 0xca419e87cf146a)) (q (w 0x16b409e87c71a56 0x9543a98007008a 0xc4120808f0022 0xa6c3a1855f0f82) (w 0xfc32f8b4904a2 0x441a783630506 0xf8a01fc079011e 0x23e3168603150a))) (q (q (w 0x1f3c3e389d50492 0x21a401f81d5036e 0x1c731832908b2 0x1142ea8668848f) (w 0x91e12382559a56 0x23c3d886ef0b65 0xd9c39881d51632 0x3dac5a486930da6)) (q (w 0xfc22c8dd11d6e 0x2428f895e867b 0x132426281d5011e 0x116412d8005004a) (w 0xcf402280070baa 0x1b4c46b408f848e 0x23e19e8007011e 0x1c5458386b50735))))) (q (q (q (q (w 0x258c6d5899d144e 0x440278635009a 0x116424c808f0d9e 0x1142ea85ad00f2) (w 0xcf41208247000e 0x27340088366811f 0xfc2ea808f048f 0x1f044eb408f808a)) (q (w 0x9c05d433d807e 0x1142f08499067a 0x9c695433d811e 0xcf4027808f0932) (w 0x13c1b3408f800e 0xcf401f808f000e 0x1142ea8246811f 0x874124403f807e))) (q (q (w 0x1c02787c71c32 0x13e01f841f0eda 0x2d4a123c4d10019 0x1e4c32b860f0376) (w 0x89407088608377 0xfc20f804f0506 0x363c3778c56809f 0x2d242648009067b)) (q (w 0xb40118a071d6e 0x11640dd804f000a 0x15c404780070baa 0x13e01f841f008a) (w 0x116436988d70d25 0x13e02781bb800e 0x132202ac05503e5 0x9c403d82ff00a2)))) (q (q (q (w 0xaf412d86f1062e 0x15439c83451692 0x2c643b6800708b2 0x96a0f9c03f0376) (w 0x6ec58c876d162e 0x13c0f98afb007e 0xbfe03c80450baa 0x2d2219ec33d092d)) (q (w 0x7cc57d82ff044a 0x13c02285d500f2 0x13e01f81bb1632 0x8c5a4833d0991) (w 0x11640278005005a 0x2c6400380450baa 0x2fa027c03f0376 0xfc0dd804f0d06))) (q (q (w 0x394027c0450ae2 0x3dac0ea40bf8abe 0x13e22c804f017e 0x363c29089bb03a9) (w 0xe8c00280250992 0xe414d86cf0da6 0x1a2c141872d0e66 0x13c7628c6b1692)) (q (w 0x1c02285d508b2 0x952003c03f011e 0x126401f8007004e 0x15458c80bc800f) (w 0x178422c8dd10472 0xfe5a48739008a 0x32241df8a73003d 0x27a42038650809f)))))))) (q (q (q (q (q (q (q (w 0x28ac22c82390f92 0x11400385d50bc2 0x2a8403c804e80ab 0x17844e9855f0932) (w 0x7a027c007008a 0x6e4790408f80f6 0x71c17487fd148e 0x35411782d4817b)) (q (w 0x1d4264805101a2 0x99405e8915065a 0x16b4027808f134a 0x28ac2af84991542) (w 0x1a4c6e882390baa 0x2c5038a3308b2 0x1142f089d3000a 0x1f2454d404f800e))) (q (q (w 0x126401f804f00eb 0xfe02280070abe 0x1c2af849900e9 0x44c1af404f808a) (w 0x280a05ec739011f 0x1c01f80bd024e 0xfe5a480450bc2 0x374402a87b10ca1)) (q (w 0x1bf439885d51456 0xfc2f080070d26 0xfe02284591692 0x175402aca1d1455) (w 0x2f602280070bc2 0x27a205fc62d0591 0x18043068233087e 0x2f452380bf12be)))) (q (q (q (w 0x28ac22c823900f2 0x352429e85410baa 0x2f602285e1000e 0xd7463585e70221) (w 0xe405e868b0dfa 0x28ac2af853d0a72 0x1142ea85e1000e 0x2f601f84590472)) (q (w 0x1db41158a430e11 0x27a42de8a1d148e 0xcfc01f82510f92 0x17540038a2b0042) (w 0x2f605e80450bc2 0x25c45238c5108d5 0x28ac31e86490c8e 0x1142f080070baa))) (q (q (w 0x14416a80d0817f 0x343c38587cf092e 0x245402d832d0992 0x28ac09e81c7030a) (w 0x99416d8a3281cb 0x1ff4790811184ba 0x84450e8a4701ca 0x2562072ca2b038a)) (q (w 0x2fc07281138632 0x9642d687c913d2 0x9444d28c891542 0x116405e89d3007e) (w 0x1142f080070baa 0x39624c855f00f2 0x14b433e80bf00e9 0xbbc40288b10432))))) (q (q (q (q (w 0x32240728541122a 0xfc12889a500f2 0x28ac05e89d3027a 0x1c55085e10baa) (w 0x1142d6855f0932 0x31ac0928958807f 0xe401f86110c46 0x1c072853d0a72)) (q (w 0x28ac5ad80450bc2 0x1142ea85e1000e 0x1784003866c807f 0x8aa05ec0450baa) (w 0x3a5c30087b1036e 0xed452389d3150a 0xf8c1f387bd0296 0x71410880f90b36))) (q (q (w 0x343205fca451456 0x23a403a88250636 0x256431686331a92 0x1ce43418685017e) (w 0x126455085ad0e56 0x2f452285d50abe 0xfc02285e1000e 0x1d452240bf8596)) (q (w 0x209418d8b7281cb 0x1cf20dbc62d11d2 0xedc3de814b0952 0x25641f3821101f2) (w 0x2fc14180e5036e 0x157c24c8aa10b5a 0x29142b785d51456 0x1142f08007017a)))) (q (q (q (w 0xf8205fc2cb007e 0x1e54141863b036e 0x2fc39886070776 0x178400380bd0596) (w 0x291a05fc03f008a 0x18ec30187bd15da 0x1b4c03a8a45036e 0x2fc6e88eb70d26)) (q (w 0x29142af849908b2 0x1142f08007017a 0x84407c814a817b 0x3b141418038817f) (w 0xe605e845918d6 0x1c515804f16b5 0x13e02285d50bc2 0x165c3de82b9148d))) (q (q (w 0x396201843503a2 0x24544b881d30121 0x864103895900b6 0x52c211818303f6) (w 0x3b41a888531006 0x24607289d3027a 0x165c1db84ff0d0d 0x100c21a81d107ce)) (q (w 0x31ac048838713a6 0x16b403c88df0536 0x28ac2af84991542 0x21dc52282410baa) (w 0x1142f08007017a 0x94c22c8869007e 0xfc2cf804f0652 0x363c57686508123)))))) (q (q (q (q (q (w 0x1cb429c83a30992 0x946358ec50072 0x244002802d04ae 0x1c5158459009e) (w 0x2f402285d50bc2 0x3963f587b08123 0x15041968ba11451 0x84448a897112b2)) (q (w 0x12645508219040e 0x1142f080070abe 0x1bc419d41b7817a 0x274c20387b11ed2) (w 0x3843de814b148e 0xeac52340e181da 0x4a401187bd0992 0x101c07240238bae))) (q (q (w 0x28ac07080230ca2 0x291c20387b08047 0x6dc01186fd143a 0x157c24c8aa10b5a) (w 0x281c6e885d51456 0x1ce43988f6b148a 0x2d2476286930da6 0x1e405e84590122)) (q (w 0x1c02285e1007e 0x29142af849900ea 0x1142f080071ed6 0x1b8a011c4590122) (w 0xa041bc83011742 0x1c02285e10806 0x3b1439c8dd1007e 0x1a4c36980bd1692)))) (q (q (q (w 0x8c19484590122 0x8c0a589d28047 0x126455085ad009e 0x1754515803f0abe) (w 0x17840038f6b148a 0x2d2476280ed008a 0x8e05e84590122 0x8c10d81b713d1)) (q (w 0x1142f080071542 0x1fba011c55f0932 0x284201fc18b00ba 0x19645a14007800e) (w 0x89c20281f0808b 0x169c70f866700a2 0x292027c1611c6e 0x2af202ec7491606))) (q (q (w 0x206a03ac56509de 0x24629e86d50966 0x2f64d58afd15a5 0x38650a8ddf1455) (w 0x1642072c51d16e1 0x153c6f44129827a 0xd8421b80dd06d2 0x4d41ff83e881bb)) (q (w 0x10a0a5c759040e 0x1844ad41b78f7a 0x4c517406186ae 0x1c945e24013944a) (w 0x1f141fc41b98e26 0x1ac60188aa8377 0x71e128801a838b 0x1dec4e681fd090d))))) (q (q (q (q (w 0x1dd413e8931180a 0x10d20ddc1bb13c2 0x57c46e41d18452 0x7ce154801a83a7) (w 0x1620fec34306bd 0x8e63e3822b890e 0x152412883fd0551 0x1ef411542518652)) (q (w 0x94e11c8a470457 0x55e0ab81611405 0x9562bb8d8704a5 0x2ffa12bc3cb11f1) (w 0x2a46b587ab16d6 0x115c235840704ae 0x9546c3876b0796 0x3cd212ac2390aee))) (q (q (w 0x5643fb42578462 0xa063e38a2082b3 0x150a141c6c3146d 0x1bc45ff87091ce6) (w 0x2b2a14dc61b16d6 0x11aa154ca5f0a6a 0x115c1e584070536 0x19f429687088537)) (q (w 0x25c41848a5f114a 0x38042b681fb0c7a 0x101c5b5843f0de2 0x274c2d7835708d6) (w 0x115c1e5831904aa 0x2d1c2af848700b2 0xa0214dc29b0472 0x1c2473985430072)))) (q (q (q (w 0x101c30d86f117fe 0x121c02c83cb08d6 0x115c5b585fd0536 0x1ef43e38a468073) (w 0x121c02c8b8f16f6 0xa0c01d42818072 0x5243e38a4716ee 0x151c4eb82cd12ea)) (q (w 0x255c603801b0f7a 0xcb421a83eb084a 0xe4243805908ae 0x144412a82810462) (w 0x115c1e581e68077 0x2882140c22703cf 0xe412942838046 0x25d4154830884a7))) (q (q (w 0x1ef44eb8a251232 0x160c72985b706ae 0x391412980cb16f6 0x95401c803b0502) (w 0xe624380590632 0x8e401c8c0502f6 0xee11380ee8073 0x1234269868700b1)) (q (w 0x9542c1802711d6 0x36401c811f0236 0x89c21f868682f7 0x223452f830912e2) (w 0x3b44e985af029a 0x12640bd80d90072 0x20bdc2550086 0x9540bd82538d6a))))))) (q (q (q (q (q (q (w 0x8e4574417b8036 0x126401c80d902f6 0x1274574417b8bca 0x8e612a8039023e) (w 0xe408f817b164d 0x1ef402c42818472 0x65421f42818502 0xa045128b1b0537)) (q (w 0xa0601c811f0472 0x10c3a2835715cd 0xe408f811701da 0x95406c84710502) (w 0x65458d8e52822f 0xe412a8583044e 0x297c4a1843f023f 0xe4076814d111a))) (q (q (w 0xa042d7854701b2 0x79c4ba419584aa 0x250c324811f032a 0x45c0a6888d14be) (w 0x16bc2a3803901da 0x45e06c82550502 0x47e52388550001 0x45088077003d)) (q (w 0x46c12a8a151112 0x5ec34a8039021a 0x6a00fc1170502 0x45c35b86b304a2) (w 0x89c21f4195803e 0x19240ca800112e2 0x297c0db811f1286 0xe4076814d111a)))) (q (q (q (w 0xa042d785470d2a 0x7c08b825502f6 0x7e32782548003 0x291a03bc0770035) (w 0x280c12a8a1d152a 0x28cc01c810d0236 0x7e11c8001003e 0x3b9451b829b0ef9)) (q (w 0x400f8b770456 0x2c444f40018072 0x218a00fc3330036 0x301c33889190a5a) (w 0x20941168957165e 0x7c61888a51ec2 0x25d4526814914be 0x160c00087491ca6))) (q (q (w 0x6dc51b85af0a8e 0x904131401f96ee 0x2c43f2832906b2 0x13ac5ba894d112e) (w 0x7c32d895d1ec2 0x16bc30e80d9036e 0x151c3cd874916ee 0x3b4c19983610bfa)) (q (w 0x7740e4401f8002 0x361c13e40398fc6 0x7e3ba801f01b3 0x1dd400f804301b1) (w 0x361c5bd8172803f 0x2dec00f8af3193a 0x100c1e98a48803f 0x1dcc72083770f8e))))) (q (q (q (q (w 0x58400f8a4713ae 0x1f1c6b689d481b3 0x387c0068e1313a6 0x7c3b581431c82) (w 0x2752086c8b702c2 0x3c1208bc7c7130a 0x100c20484311656 0x45e0d0811706ee)) (q (w 0x1ef42048c371489 0x182c08b89d306ee 0x2bdc3338edb0a86 0x39046d68e1f171a) (w 0x43406c801f1c6e 0x26cc45b816104ae 0x1f044e9411797de 0x43406c81170ee6))) (q (q (w 0x2ac4d9801f116e 0xe206cc9b3116e 0x12bc425885314ca 0xc0c00d80b104ca) (w 0x2a45a185790bce 0x188c3de8a470286 0x67c07681fb0002 0x2fbc4b88f3312b2)) (q (w 0x3640558a330eba 0x147c0b0801f0342 0x342828a828073 0x2aec2bc89850cce) (w 0x2fbc28f8039148a 0x26143334039803e 0x1ef43cf8a448163 0x29dc255801f148e)))) (q (q (q (w 0x1ef452280b10a36 0x36b44fb876b148e 0x58400f8bef0072 0x291455d8a768073) (w 0x39642458a470f7a 0x58400f8039150e 0x1e72580068073 0x2a1c72c8a7703a9)) (q (w 0x13a058c03902c2 0x261453b81bf0e52 0x112027c1d507a6 0x2fbc4d9804f0286) (w 0x15e401c81611e66 0x146c1d740458162 0x180c5c68edb0c76 0x13e0b08f3317de))) (q (q (w 0x17343bb8d890cf9 0x18c43e38edd142e 0x1964720800d000e 0x1844301804f0ed6) (w 0x95c055863d008a 0x1d4c0b081a103f6 0x36401c83890e86 0x18ac00640078002)) (q (w 0x2c40ea80458c62 0xe40038a870916 0x6a003c07902c2 0x2e4c5c54039965e) (w 0x13e7ae86e9143e 0x196437a87311c15 0xdec0b182328163 0x52459440d9886a)))))) (q (q (q (q (q (w 0x45e0b88376821b 0x7c11680f50215 0x2564107893881eb 0x11042238ace8217) (w 0x440dd411b915e 0x5360008994823f 0xdaa0bdc7c11439 0x177416c41958bc2)) (q (w 0x6fe1ad80428343 0x131a0f3c51b0bcd 0x594021420f8eda 0x48e091821e82cb) (w 0x130a10fc4d911e9 0x14fc250422b8ed6 0x9461c189548473 0x18e212ac5e308b5))) (q (q (w 0x10446b542578ea6 0xa0601184d484c7 0x22aa14dc22f104d 0x20ac02142a98722) (w 0x6762db819c8573 0x1142164c33f1739 0x117417b42d58ed6 0xb7e1ce82de85b3)) (q (w 0x1b5a10bc76d042d 0x1d245e442e9873a 0xbde2e88c2a85df 0x220a17fc6b70cc9) (w 0x16d40be43018d76 0xc0e3a9847282fb 0x10a053c2f9014d 0x1d7409c42f9874a)))) (q (q (q (w 0x9e63b482788273 0x10a184c3830935 0x174c101433b877a 0xfe1ce803e8407) (w 0x40a0e2c3910389 0x27140a741038752 0xb1e1c382c6829f 0x6a18fc31f0035)) (q (w 0xc5400d424b8496 0xca6194801a862b 0x6a195c32b0035 0xc5c00d42998532) (w 0xa7614e801a862f 0x6a043c0870035 0x23400d408b8116 0x206040801a811b))) (q (q (w 0x6a03ec07d0035 0x1ec00d407380e6 0x93e127801a80f7 0x6a138c2710035) (w 0x9d400d427384e6 0x9ee13d801a84eb 0x6a126c24d0035 0x9dc00d4085810a)) (q (w 0xa86150801a84ef 0x6a14fc29f0035 0xa2c142401b854e 0xa1e1458286850b) (w 0xcba12dc28b04b5 0x1f1c08d428b8516 0xcbe2de837e854f 0x25fc69783390fb1))))) (q (q (q (q (w 0x1ddc472885f0406 0xb3c12d43398ba6 0x6a167c68b0d1e 0x64c0f9433d8652) (w 0x23943f28b5c8327 0x1db464c8378869f 0xd5e194882e86a3 0xca2179c2f30509)) (q (w 0x1ef408d42cf859e 0x46e1538a031612 0xa9e2098d11161d 0x1db42c281fb05c1) (w 0xe9c01589ea85c3 0x8c50b435b8742 0xd8e2c1817306bb 0xa7a1b3c21f0491))) (q (q (w 0x3c5a1b4c31f049a 0x9dc08d436b8ee6 0x35e19580d686f7 0x382c37487310d4d) (w 0x17e4253844e8703 0xdc0018809035e 0x13c405d400381be 0xc440988844871f)) (q (w 0x61c0628d79002a 0x1ffc18483330872 0xfac15f8a3310b2 0x382c3a4815f13a6) (w 0x1e3466d8cc50c4a 0x2ec1c7876b0cba 0x157c2468a0113d2 0x25c430f80fb0b8e)))) (q (q (q (w 0x19f4298809a818b 0x10f40018641055a 0x22546fd8b7509ee 0x1f5452d87ed10a6) (w 0x61c01b81510fa2 0x404177815f0ffe 0x2aa452d400381be 0xdc0018151039a)) (q (w 0x4040af87ff030e 0x1c9456f400381be 0x5c00c801515aa 0x213c5a640158e92) (w 0xc0e4880d1122 0x57c3ff8187002a 0x6ba001c1010e92 0xc5c15e40178bfe))) (q (q (w 0x2c5459e4019863e 0x138c26c8583142a 0x3a423883268137 0xdba06fca151456) (w 0xdba098ce951b86 0xaca0a8c3f30eb2 0x5c3ce8809058a 0x7240e6871d0a96)) (q (w 0x13c452287451822 0xfbc1f883ed12e2 0x6e40a88a470262 0x2994478880b1472) (w 0x28ac58682510ffa 0x6043ff888f037e 0x5dc537810b071a 0x7a405a401792b2))))))))) (q (q (q (q (q (q (q (q (w 0x42e008893a816b 0x45a098c077000d 0xf4702411784ee 0x35fc31680f6807b) (w 0x3aa01ec5fb007a 0x2047a540eb836a 0x54629f80d081ef 0x36b20d7ce410511)) (q (w 0x2c9400341b59b7e 0x2a5a0dfc551000a 0x154471b848b008a 0x199c29283ac808b) (w 0x1163678627008a 0x4c600285510261 0xdac00d83450031 0xab622a8e3083d3))) (q (q (w 0x6d2159c241053d 0x12c6d641b58aa2 0x9c415e42c5808e 0x26bc58c834506ee) (w 0x2b0c1a3837a8613 0xd1c7b24327958a 0xd9406e415582aa 0xd963b68b1081bb)) (q (w 0xa821b7c5230235 0x16821bdc3791616 0x13221c7c4b5097a 0xe3c38543978b26) (w 0x23e412686d30d26 0x26d21c7c5570ca6 0x1dac30b439b8a32 0x11ac13882c8873b)))) (q (q (q (w 0x13f425942c98796 0x1e3436a87a109be 0x194c31780d28747 0x1bc431b43a58ed6) (w 0x1dac1d184df19ba 0xdaa1d3c19713de 0x23f434e89c304ba 0x225c44687e51176)) (q (w 0x11244d88565124e 0x1a3434987390cfe 0x74c4c0436b8e9e 0xb2c1b543ab873e) (w 0x15fc4f185c5020a 0x331c70586e113be 0x1e3432986370c56 0x10a44a486110d9e))) (q (q (w 0xe9c0cb89ef155a 0xeae3a183aa875b 0x6405e83651385 0x1c2c120824d0532) (w 0x278c37083ab06d6 0x36ac05685c5020a 0x35b428184fd13be 0x1b3c3b583ad19ba)) (q (w 0x2ab421489490c22 0x661d3819713de 0x3adc14e83970559 0x34f428184fd11be) (w 0x35fc66e42998046 0x19c422a84b5097a 0x277414c8cc7055e 0x1ba44f186b50d66))))) (q (q (q (q (w 0x65c21480190766 0x1b3c55689ef0ed6 0x58c24985068033 0xa6632985571426) (w 0x1f2c00880190875 0xa7632984888033 0x73e36881cf0d21 0x18dc32c8bff0019)) (q (w 0xabe20886f11c02 0x5cc69588250636 0xd963e380190abe 0xca42af82af02e5) (w 0xdae2068116855f 0x4144d5838903a5 0x171455782af08d6 0xdac4ea895b00c2))) (q (q (w 0xac2157c55f02e6 0x1ba413d863704fe 0x5cc3b58329055e 0x844081427b8abe) (w 0x9fe35c874101f6 0x534157c1050755 0x2a5451a874f04fe 0x1842e28a1704f6)) (q (w 0xaba13dc95b0abe 0xa4412342af8b8a 0x4d4132850712e6 0x3a9c4ea89cf025a) (w 0x169407d82110752 0x1d3c35a82af063a 0x1d042e28a95146a 0x157c0b9800515ee)))) (q (q (q (w 0x14c1b440fb8016 0x34329850711f2 0xca403d87cf11be 0x256c13d8af701f6) (w 0x157c0b9836500c2 0x2c00c8d2b0f8e 0x4c421d407b800a 0x16b42e885b91276)) (q (w 0xa8207dcd2b0f8e 0xca40e381f30092 0x342c09a893a848f 0x6bc12b83f70bb2) (w 0x974029827300ae 0x6be4ea85510ed6 0x245c1fb82031a15 0x12c03980471276))) (q (q (w 0x217c0d7801b00ee 0x27541c489ab11ca 0x1d0c359869506d6 0x974324810c808f) (w 0x1dc2b6801b12e6 0x26ac46d85f70216 0xbc400d404b8712 0x12c4ea840d04ee)) (q (w 0x288c023830508e2 0x285c19482470d66 0x34ac51180fb0046 0x7e2023c7c70f82) (w 0x1e541fb81c300a2 0x104c1ce821d02da 0x2c4b98ab51a16 0x11c019404b8ed6)))))) (q (q (q (q (q (w 0xba479e40338f8e 0x345c2cc867b007e 0x2e1c219403f88e2 0x220401f810b044e) (w 0x239447184ed100a 0x83c0b589f1001a 0x1d3c3e3876d0b4a 0x16e420984d10d6a)) (q (w 0x184c31e82fe808f 0x5344d588db00a3 0x11c4ea83930bd2 0x16e40118a1708e2) (w 0x1f044b9804b060a 0x1f1c5118a051a56 0x384a023c0330d6a 0x275408388db16c2))) (q (q (w 0x42c0a6831313e2 0x19242e686b50e9e 0xd6c755404b88e2 0x3452025c3050096) (w 0x3407dcb430c66 0x11a428383f70cb2 0x1f744ad887505ca 0x3f407c812d1102)) (q (w 0x341c47180ed01b6 0x28143a189f10206 0x1ac1d48a23006a 0x1ff438987e6806b) (w 0x99409a826d1a0e 0x1ac01a85a513aa 0x1ad43a783a9040e 0xd650b85cd03b2)))) (q (q (q (w 0x46434082cf0e0d 0x37f42bc867f0dc2 0x11a46ad83350da2 0x22ec4ea800d1686) (w 0x6fc1158e1f0b4e 0x27c42ec816111b6 0x154401a814d1276 0x285c2e6804b0ed6)) (q (w 0x288c002800b0046 0x2a5451a86b50e9e 0xcc54a8a35008e 0x6469587c700f6) (w 0x2b243318b368067 0x27540118a1708e2 0x297c35a864906a6 0x16e41cf898111b6))) (q (q (w 0xa1c70940358e86 0x142023c15b170e 0x27541ae88db08e2 0x260401a8973008e) (w 0x1d0c2dc86950d6a 0x8c0274035873e 0x42c0a68035146a 0x126402740359446)) (q (w 0x220401f82e0808f 0x1ac47288e3100a 0xfc4f8802a807f 0x134410e824909da) (w 0x27544b98cc90eda 0x11c51a85e91d56 0x16e43a88a050d72 0xcc182803506b6))))) (q (q (q (q (w 0x1f1c00c87c11a56 0x1f1c00c8a2306ba 0x1abc31b8248806b 0xd74511403f8dd2) (w 0x217c0968762808f 0x176447289d5036a 0x24ec1cf89f1123e 0x28d43a78499029a)) (q (w 0x25cc68582a68097 0x219419c812d00a3 0x1d3c24c8a3d0e86 0x9a415482c104ca) (w 0xea403588350d8e 0x217c35c88db1176 0x7641e1407b91ca 0x41e1e582d481b7))) (q (q (w 0x201403d80db12e6 0xea451a849911ca 0x36a03dc76b0096 0x41c4b98d2f14ce) (w 0x1ec4c089f10e26 0x28d43a7849904ca 0x1ee3b5804b0752 0xc6432985951a61)) (q (w 0x27c425282f506fe 0x10343a785510ed6 0x18cc22f8d14820f 0x1964329895b0492) (w 0x3b42698b0f01f2 0x81c1368187025a 0x42e20683a912e6 0x42c0ec816f00a1)))) (q (q (q (w 0x275408388e5100a 0x28d4025806b00f6 0x34ba025c4990ed6 0x341c53287130cee) (w 0x1d4c06d82070ffa 0x342c020407b8726 0x1ac03d40db92e6 0x2203dc6b90932)) (q (w 0x176403f8e2d043e 0x1544096807b1276 0x387c1b3410781b6 0x42e2a8893b0bb2) (w 0x41c085813500f5 0x18dc47389d501b6 0x288c023804b0dd2 0x17341ae40478ed6))) (q (q (w 0x1f045118035008e 0xcc00c8d2b0f8e 0x1ec43748286806b 0x58c7b2873504c6) (w 0x11e3b5840d1e5e 0x1964025cbff0491 0x18dc5c98d1100f7 0x36e2af81730dd2)) (q (w 0x36c208828505b5 0x157c0b9893b008e 0xa4c034891681b7 0x285c38382410a7e) (w 0x92446f86d1039e 0x1ec43da87310cb2 0x41e3b58a430c6e 0x2dd4085c82512b5))))))) (q (q (q (q (q (q (w 0x1b84378869d0e42 0x223c45d83eb020e 0x237446d8303106a 0x1ad44c0826511ca) (w 0x27543a980db146a 0x53449d839f008e 0x157c0b987410b8a 0x1ccc0ba81ec81b7)) (q (w 0x342c02882d5043a 0x4b409a8973156a 0x28d435a82650212 0xea43b586e10dd2) (w 0x18dc03d87b4820f 0x1dac2e281071486 0x11aa03dc55f02e6 0x25cc103813514d6))) (q (q (w 0x1ec1f584130822 0x92203dc5c50ea6 0x237c3e7870b053a 0x228c48b832d0a82) (w 0x28d44c088e5100a 0x9c08083a911ce 0x5cc3a085c50932 0xe744b940278abe)) (q (w 0x23b413f820712b6 0x4044738a350e9e 0x157c0b987410b8a 0x9fa083c06b0752) (w 0x841308a350e9e 0x9e0138a17020e 0x9c35a88e71469 0xd406d807b13aa)))) (q (q (q (w 0x6469587c70f82 0x17c449540278066 0x18dc5ff82490f9e 0x5cc19486e91a1e) (w 0x1bbc4958708806b 0x4041d088ec80f7 0x245c032806708d6 0x1bc4368870b0a7e)) (q (w 0x8ac03d824917fe 0xca450b8aaf0be2 0x1d3c0b987410ba2 0x5dc2af8035146a) (w 0xca446f40658eea 0x81c09a8a6a80f7 0x1ecc55a89d507d6 0x1dac329879305ce))) (q (q (w 0x92206dc55f02e6 0x1d3c2e880db00f6 0x1ee19487cf146a 0x11ac37886370095) (w 0xca403287cf00f6 0x5dc2af803502e6 0x2f644e340358eea 0x174417b80f9025a)) (q (w 0x1bc413883508097 0x1ee0118aae80cb 0x20943a7895b0096 0x10344738065146a) (w 0x33bc028404b8eda 0x4d421d876b1a16 0x1f1c3e0812d027a 0xa241b440519a56))))) (q (q (q (q (w 0x61402d823b0dd2 0x104458e885d1006 0x174419483eb080e 0x12c4ea87530742) (w 0x1ec17b810a81b7 0x27543a986f10dd2 0x1be474d41078096 0x373451a807b06c6)) (q (w 0x9243298793060a 0x1c245ff87b51ce6 0x174419480db020e 0x12c4ea87530742) (w 0x20943788bfe81b7 0x13441eb8249020f 0x844103895b12e6 0x12c4ea805101b6))) (q (q (w 0x9c01a8a230652 0x643e08d2b0066 0x16541b7404b8f8e 0x177c69881c1049e) (w 0xb5447c82630ca6 0x115c18c83cb09ea 0x1294015876b0aa2 0x1f0401a8a230096)) (q (w 0x34ac01380330f8e 0x1fc0da402b8032 0x11c421d876b0bb2 0x26ac47188810962) (w 0x46c76e815513aa 0x34ac02d8081010e 0x1f1c50b85cd146a 0x234374807b006b)))) (q (q (q (w 0x1f1c16981f30e06 0x46a025cd2b0652 0x64c040818d119a 0x10d41dc83b703e6) (w 0x13ac0258407057a 0x12e6958329105e 0x1d0c1c4834f1355 0x62474b858080a3)) (q (w 0xc2468d86ef031e 0x239c48f8a85042e 0x1fe194856d02aa 0x1fc01a82890035) (w 0x2e14185807b086a 0x101c194882f09d6 0x53449d804b0596 0x34ac01980270056))) (q (q (w 0xd601187c70032 0x3b7404685dd0559 0x27541c482ef0cfa 0x196411880d90492) (w 0x10d41db863d0ca6 0x80420382bd11f2 0x1714275856d12e6 0x1dac194882f12b6)) (q (w 0x92414c82888097 0x1f3c01f85750036 0x7ca01fc329011a 0x1fe194807b8596) (w 0xa2405e82410541 0x20408d815513aa 0x4142e28aaf00fe 0x20bc275803f12b6)))))) (q (q (q (q (q (w 0x19641c0403f8652 0x2ffc31b8b7d0492 0x1dac025803f0dd2 0xd4511817300c2) (w 0xac0a6893b105e 0x34ac01980270652 0x28c200cc7c70032 0x9c441c40278652)) (q (w 0xac2178f2e8057 0x74c4d54033974e 0xd61c482cd10aa 0x6c36783c90529) (w 0x3d8430f8035011a 0xf544ae83290002 0x3dc0968256806b 0x26cc14f811b04ba))) (q (q (w 0x31645fc403f8bb2 0x46c48c810f0a6a 0xfc02d8081010e 0x2394471885f1102) (w 0x1e442a8a191356 0xc451285d90262 0x9c01989d7006a 0x9e00082cd0652)) (q (w 0x7ac00e8243029d 0x25d447e8051027e 0x5dc520847d044e 0x275c1998e5d073e) (w 0x1f943b183eb0002 0x994472830310be 0x8c51b88551302 0x1d0c0188a2511fe)))) (q (q (q (w 0x44eb8e5d073e 0x25544ae401d93da 0xe7c3f2803387aa 0x275c4d588e50002) (w 0x44013801d0002 0xb340ea89ed06e6 0x763e087cb0032 0x7435a89d1146d)) (q (w 0x27b40ea8373004e 0x763e080190f96 0x4144e883ab146d 0x389201ac2cd0c3e) (w 0x15442ec850d130a 0x1dcc0648035144a 0x741b0889902c6 0xdcc0bb8001004e))) (q (q (w 0x7543e087cb13da 0x23fc77d401d8032 0x9e35c87430206 0x207201fc0f91039) (w 0xf544f6404b8422 0x1f0400c81d50f96 0x1860118a1880a3 0x1444ae80f9004e)) (q (w 0x24f4512804b0062 0x1f2c4f681d5003a 0x27b424387c10032 0x1f0400c81d50f96) (w 0x39743c48efa804f 0x14628d85aa8097 0xccc096841713ad 0x3e44e384bf0662))))) (q (q (q (q (w 0x20e449a82a080f3 0x75401880270652 0x1f0400c87cb13da 0x1fe3988ba8804f) (w 0x2ba05ec2751919 0x274442a40c98372 0x4b4025807881b3 0xb3424383a10192)) (q (w 0x8445a2874106e6 0x257430f801d127a 0xca44c580d907aa 0x27b40ea80270daa) (w 0xf4c3e080190f96 0x7543e087cb13da 0xd4243404b8032 0x27b41ea895d0096))) (q (q (w 0x1f0400c81d50f96 0x9fc40e4035804e 0x3bec3e589ed1432 0xcc4eb404b8f82) (w 0x121c0258499009a 0x28dc4c088e50fca 0x1d043e589ed059a 0x27443e0893d0752)) (q (w 0x7543e087cb13da 0xce013801d0032 0x4b409a81f912e9 0x1ffc026891113ae) (w 0x84403c815f0d66 0x34f41d086110c12 0x121c3d0895d168a 0xf5415a82fd05f6)))) (q (q (q (w 0x147432586fb0f1e 0xb3436787030e16 0x28dc194855f127a 0x740ea83731df6) (w 0x27b40198035004e 0x27443e087cb0032 0x1f0400c89ed03aa 0x9ac05240198f96)) (q (w 0x1b4c18f870a803b 0x28d42f489d4804f 0x34004811a8067 0xb7c4fc4009801e) (w 0x364a187250a9a 0x3e03b80810235 0x168201acad713bd 0x1ed43998e591b0a))) (q (q (w 0x22025c76b0f66 0x194412404d8172 0x2440044065881a 0x1dac3c689ef074a) (w 0x5740a1800880f3 0x22040c5dd0342 0xca43e788df071e 0x4d459640918ed6)) (q (w 0x8742ba8008814b 0x1dac3e7841305aa 0x150432b82328173 0x38045ff87090012) (w 0x10fc23583e50de2 0xc6424380010f9e 0x3663608aac8193 0x1ba431b80b10011)))))))) (q (q (q (q (q (w 0xe8c31b80088163 0xd041af40db93de 0x71c05e8dd3057a 0x2c205ec6830556) (w 0x3de19486e917fe 0xad420e899f1375 0x190c02e88848207 0x2b0c39d827880bb)) (q (w 0x42666f816f0e6a 0xbca085c40d0cf1 0x259a086c2db152a 0x1bc426f410f8666) (w 0x3206dc76b01b6 0x34da006c06b033a 0x11e20680471dfe 0x1f40eb81b10235))) (q (q (w 0x386c31980a100e6 0x14c2d5414d8656 0x2c0e140539e62 0xe2c3c2849303f2) (w 0x58603e80d082bb 0x5720b5c11d0901 0x2bb415b891b073a 0x12c17387930ed6)) (q (w 0x10343da86ef1a22 0x40c08482868097 0x337c561873500ae 0x15e20f816f1236) (w 0x3452081c13511a1 0x102c08b41099686 0x386c02680d4822f 0x14ec004404d8442)))) (q (q (q (w 0x1361958e1b009a 0x576205802b1e5d 0x16c026c2210099 0x38ec55680ba82db) (w 0x220c4c4270c22 0x1c0c39886f3167e 0x35b4054418d8e16 0x23a2069c76b01a6)) (q (w 0x109c05d418f843e 0x6760c486048327 0xf42fa8ae511d1 0x15442ea845319ae) (w 0x46608c8bd68343 0x6260c48b210339 0x63a02bc65d00ad 0x1b3c0c6418f8692))) (q (q (w 0xf544f4418d94ee 0x144255419d8312 0x11945a18a7d0736 0x189c53b826f0f1e) (w 0x1dcc2a886110d9e 0x1ac0c387ff161a 0x27a40118a151aea 0x256410880f90312)) (q (w 0x38ec6558939033a 0x33ac1cd85aa80a3 0x1e3c2328b430842 0x189c53b826f152e) (w 0x2c340cec5510d9e 0x52c0c389710ffe 0x8c50a8d7500d6 0xf544ac80f90422))))) (q (q (q (q (w 0x27a4308805113a6 0x38ec65589390312 0x29dc3c7818c80a3 0x18440d7c8390652) (w 0x38ec028818913d2 0x1440698a4680a3 0x3d32028ce3b0c22 0x27a40288a210c3e)) (q (w 0x2d2028c1891c76 0x286111853f0142 0x2d671d80511295 0xf4447c81070151) (w 0x1fbc20c41078652 0x7920e0c13509ae 0xdd20e1c05b0472 0x4e40e0846d0a5e))) (q (q (w 0x7061038333026a 0x2914311810712b1 0x27a405a8a4700a2 0x23e2083ce3b0312) (w 0x1c6413341cf87a2 0x1ec433f83550dc2 0x1a446338b0d1176 0x9143ff87fd081a)) (q (w 0x61c4e982410486 0x28cc07681c1040a 0x117c368818f0212 0x18843a38a011472) (w 0x1ac6ba876b0c2a 0x187451081a1142a 0xe744b882070c22 0x188c4ac818913d2)))) (q (q (q (w 0x73c05486530cb2 0x41c655818913d2 0x291c31189591272 0x38ec0288a45016a) (w 0x2c45c98bfe8213 0x1adc51980b18dd2 0x41c0d08a150212 0x28844ac80b5148e)) (q (w 0x144522861d0c46 0x6243088e3b13d2 0x2d6287891480a3 0x15e45a181571c3d) (w 0x187c5108ed51be6 0x2a5c399878f12b2 0x160c3678a7707aa 0x29144f481770c22))) (q (q (w 0x462083c18900a2 0x188c51089590aa2 0x18442c181070c3a 0x1446c3805102ee) (w 0x21604281f280a3 0x6bc367890f1575 0x84405741078652 0x1d241c3833301f2)) (w 0x52c0838a210006 0x280451c80510b06 0xe1c4ac80f90422 0x7)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953264180),(1,2821381863449026676408822965208561551556280345),(3,4381532852988701921359624315920516),(4,14631420108),(6,140707112654039586281339179267438332688488580266592242348102852633),(7,84122438541352),(8,2072663),(9,1144053407936053374),(10,227806658857675784396950544389),(11,41209232222363979689956355765726027798),(12,121),(13,96768164429864),(14,3791284592382817509654997283036485772770598932),(15,16711688345),(16,15503646772),(17,1745097),(19,13960060968),(21,1139516820879106088),(24,139649050722388),(25,623991299749632836744430034969),(26,7896161332229927927872),(28,106115624075304),(29,7969898769481171411079),(30,77077101647232625978974365),(31,76776124467294250498990101),(32,1148544913472233631),(33,8322211925),(34,42208120855607949893057447179142242439),(35,631414709962808411509350408233),(37,631416523351578369698720833695),(38,8043496574799511093288),(39,1148544912935420097),(40,118205553811509),(41,4990042282019698233650276585496711),(42,136353804181624),(43,9408807866972759121961),(44,138548733771828),(46,31058091862099796471825465241793437473737489506310),(48,139652271947848),(50,1148524020133765160),(54,1144050652847726677),(55,178283314408939000453610389508),(56,5030515472806618623608389731000351),(57,79723788034088),(58,31060032055518113687527301553631274824088250687508),(59,84121834545192),(60,1148557007630442653),(61,96768634191912),(62,79723788017704),(63,16980598948),(64,9408807863675432198297),(66,905320293131657256),(67,84122371432488),(69,110510650499112),(70,110511187370024),(71,959364588171845684),(72,1148536115969925160),(73,1121515618522071112),(77,614085362801569509209841533000),(78,62871559003799854209179781),(80,7564034352370710356103),(82,84627943571748392112742425),(83,477902587829124472164515381380),(84,9408956492909435781240),(85,8523368657784918974599),(86,631425893670504620832362561589),(87,2352977408397425050780460285870100),(88,140203236450497),(89,972894630654926900),(90,5030621955902751812313624775426064),(92,9408807862025628024991),(93,17047683264),(94,9076838532340676722728),(95,37782178881757542298656793),(98,2821381859626015396817175999958829353580814349),(100,1148528418851520564),(101,16711688264),(103,9408969986661927780404),(105,77078356169947575217725560),(107,7563885725885284810792),(108,1148557008704274632),(109,140204712845364),(110,255943100479493417313745382518411280690967333384282116),(111,6937198167393267421107041014636569),(112,6937198167393267421107041015103510),(113,232759326963731770060076130335),(114,1108012517094465743),(115,8523382169133892935827),(116,1117010368754556953),(117,7748474770410060284051),(119,7969898751339229552775),(121,1035932929870848134),(122,64987179264684999394369656),(123,1148544913002471464),(125,65894390228328969214861460),(127,140203236540614),(129,693273020434127527064704851976),(131,9335169511115562352680),(133,9408708772937080184977),(134,1148544911391768617),(135,93091900048576693099929641),(136,9408956436273848197159),(137,1116998818513453084),(138,65289410570969868984828037),(139,7932969247039175057448),(141,9798992004),(143,16980582614),(144,97867072053300),(145,8043753310768690602117),(146,117108525670452),(147,14295277620),(148,1906764406486890619799745604034580),(149,7822122130718134927413),(151,693273021504043187489376247827),(152,65289927318514504312086568),(156,2089306088687998771623656480251911),(161,1148538315999994006),(163,314463369556566863255616004127),(166,527424420087501509101635117096),(167,17614015387373118663031096323856187396),(168,7563957783479456989320),(169,9150301217023463555192),(170,1148524020133732499),(171,9150553418602596302968),(172,7416311780993062305927),(174,76472491059872334475370536),(175,126033911292098154231930900),(176,62870636526974683537514536),(178,1531271707766464537),(179,9076798002144061153427),(181,972895731307454597),(182,8043496574799510306825),(185,138552828133500),(186,112713432309933),(188,1148524020133920928),(189,16644038743),(190,4612077878327904739353),(197,67962460577096589955951829604918042644),(198,1139531666634965167),(199,9150625511935057764472),(200,262474421489161483201370275844),(201,17047683137),(202,1139547609486663704),(203,140204712845505),(205,7933005263191407755399),(206,3434659167539570485345320290369203862596132884),(208,631424381553895830670951030904),(214,17281748995341499459411999600389816328),(217,9335052420825128099997),(218,609136020532996767301737037958),(219,8523538517),(220,1866199586674607837779829656305684),(221,139104932773974),(222,2393557092255555536858890199359513),(223,65289927318514506325500039),(225,614080224313370776626788507657),(226,2089306088687961815077417696567316),(227,11073388584),(229,9150409306713055330424),(231,1148539965200146589),(232,869299193499607185),(237,693275137234939515924220420116),(238,767558489734897465372694536219),(242,9150485859658302169097),(243,1117015317967151224),(244,7932924201696649871400),(245,767558489734897463723628421127),(247,122607224676495),(249,96768030212136),(251,139101174235295),(254,90169886793780),(255,389300641935232441916208542080267184160785),(258,217894373831218552184353488904),(261,139101174227097),(263,140202430881951),(265,1022565072027804383796517068822),(270,1148553159608090783),(274,124807321936022),(277,9408875425917187055816),(286,1017926228882333748),(287,623987674226953477861527462021),(293,95118829854760),(294,11611185192),(296,11363577191111229612061),(297,544992185599828009),(298,959382182840967301),(300,11074052148),(301,774709854475821097),(303,421971238869983576702597875999341021536281),(305,1148555360443310255),(311,93096623153727417405054996),(312,100617059360808),(318,117658012811350),(320,140204712730676),(321,136352931709012),(323,1035923583015108649),(325,7084346957107567919145),(326,136899399237656),(327,99135754527523827859398673),(330,9372008965413839175854),(331,12618104421207048380438),(332,631418941350814072842747060358),(333,106115154288785),(335,792724804889280552),(336,96768164659240),(337,99135754527523827993616401),(338,255041944922882352690147565590),(340,89464311009554755215458329),(341,15503564852),(342,118761014763656),(345,792724803009445925),(348,4685887373722404438036),(349,105564861595701),(350,12483674284),(354,9076770979996406718599),(355,15790975907288924233748),(356,1107991623486570536),(362,140202162356383),(364,981903479512563845),(366,9371765728147973546037),(369,77075773310452154306338839),(371,1148555358832697527),(373,5172638437512023399232252767617180),(374,16980582613),(375,13023797679539154755613),(380,287228386386983553665035608086),(383,124825391327875845084078121),(384,4021795574921199894572),(386,17114513494),(388,1148518521837371432),(389,140204511649982),(390,986407079945412756),(394,106114751782952),(395,11879702568),(396,12953296948),(398,138546787024920),(399,11879686184),(400,4021755042524284944400),(402,139102180974737),(403,9408663723744921944104),(404,12953460776),(405,11879456808),(407,1107991623487373364),(413,2352974941282796569023163608047641),(414,106114013265960),(415,12282388532),(417,12013690932),(421,1035927981531652233),(422,16644751446),(427,1148524018388901928),(437,9408807857626910089256),(443,104465886920854),(445,9076622340864584482856),(453,126457260597391),(461,129756265242800),(462,1148536115432775837),(472,84931355762405548220669977),(480,9076667379610174193814),(482,140204712665271),(483,84627500849882925092773910),(484,15839125671),(485,12953428020),(487,19607897928538539447156311339269521416),(491,1148538315798208669),(492,69823399128566814393819289),(493,17282053251296826103403107055718154262),(495,864793394580521013),(500,2393542229418190921537392270819348),(507,9408839394920943370390),(512,136902620020800),(515,140200686117036),(519,10367633149618316058644),(522,8438096456904337566030303368257556),(524,309511608218757147048789852180),(539,1491011),(540,11437445230550093045801),(542,32039670540121858879045636),(545,109411205955716),(561,309511609399492896150295822365),(563,954875284611965060),(565,12953436212),(571,4259615216634865371870020713575019373090258988),(572,136353669652505),(574,139101174481056),(579,16980123700),(580,1148548212007297217),(582,1139547059529613432),(583,136353804632183),(586,1035945575462789254),(593,7969952822025635733657),(594,9298118361792853803060),(597,1139540462057152705),(599,11363757330148522106900),(601,9408965512754483560623),(605,972894631258988692),(608,84931392511760914035556374),(614,864791187838902297),(616,140201625657503),(617,1148524020133707828),(619,15053020595190753755202),(623,16979968052),(626,97866468073524),(629,138550210428981),(637,13758759076),(643,1148538315932745878),(649,990910679572701236),(650,959380530352267398),(651,309517654065484471737440968733),(660,131402243891334),(661,71939277558301698171330705),(686,959376132037197876),(688,954848892909838389),(690,12544200349672429617172),(692,1112505669616173108),(694,1148524019664019609),(699,14362550358),(702,693273021061321341265084882961),(703,864796143359590453),(707,9408843892471847182400),(711,12618126937555850543126),(712,1906764406486890619787100750528532),(716,99135717629532080812924953),(721,999917878962077846),(722,1148524020133584948),(724,9408812373322373521543),(734,106115691372596),(740,46528010385266047790837651514914447380),(743,10330505474838150430737),(749,117109934825524),(756,3800421132487614603289),(758,126456051982423),(764,12986917703841495646235),(765,1148536116775346377),(766,2089209),(770,138555109081153),(774,136347495620673),(780,103366958002694579468787734),(787,16980123825),(808,139654620708951),(810,9150625498189014171735),(813,12953313437),(816,19608465930102068645621777045601361942),(822,139104865665144),(826,16980295833),(835,139654620749944),(845,139654890193016),(855,140203236368577),(866,1387199398697934868),(870,200118431744044),(879,136347294294101),(909,1139497577679945758),(934,136352864346199),(945,767558491468895913001538101270),(947,1076479072627450006),(964,1040437629076996246),(986,140203706269886),(999,140201625723056),(1000,1751936540138848260),(1001,14499438108649850052614),(1002,1787965337157812228),(1005,1823994134176776196),(1009,3514653),(1010,3547445),(1012,1769972931565568044),(1017,3481873),(1025,3514649),(1026,3547417),(1029,3416349),(1032,3547421),(1033,3383583),(1037,16979968157),(1042,12953436317),(1047,1148524019664003225),(1048,3481897),(1050,3547433),(1051,11363446580124294914068),(1052,16980123822),(1053,1783483730447679532),(1055,1819512527466643500),(1056,140202632290487),(1063,3449141),(1081,9408947485157673500831),(1087,3481929),(1091,130869429986006400537894943),(1095,3416405),(1098,3514709),(1100,1139516820879040665),(1103,2089306092919866334079714331009046),(1105,84628054252205135909519377),(1110,3514721),(1113,17046364225),(1117,3383655),(1124,1765480330611507246),(1129,1148539963052384409),(1130,968380035039117471),(1132,419247152002633911266214393359402937663492),(1135,13758963888),(1139,140203236270263),(1140,1117012568181407864),(1144,3416445),(1145,7932955736241568268441),(1147,3383679),(1148,1148539965200146604),(1160,84627943571747291191779350),(1165,8191322758108935544991),(1167,69521167687169556727668870),(1177,7261870192367526728186649626689543),(1184,139653413183653),(1185,103366958029716727928602697),(1187,114856734306271119425831004),(1189,138555109138552),(1194,11363577186163427287069),(1199,140202632208556),(1200,136902083592256),(1206,1906764406487333341657515841339414),(1213,819723306197762076),(1218,16980336853),(1221,129756131041456),(1239,1148518522240204950),(1241,968391028141875336),(1256,16980435137),(1271,140204712845519),(1281,1116972980930379896),(1285,76473265944738765915865238),(1300,5030552625516973389041000359534712),(1309,2150190453584401461496005454520324),(1311,11363446580123690835993),(1317,15839584420),(1319,12618036865563303231567),(1322,1906764406486890619787100750528520),(1323,3210048751587784073224),(1324,1540278906014392345),(1327,3383639),(1328,103669226351082535891025928),(1330,3383607),(1335,9150287705672744869909),(1339,16980590812),(1343,9335115471769868869780),(1344,139101174489247),(1348,9408812373322977501337),(1351,93091900048575593386844185),(1353,12618144951403463237657),(1354,17114652807),(1356,7969862721992052097160),(1359,977365239832674376),(1362,16711753881),(1366,17114833116),(1368,77076142159802075190575246),(1371,9408965512753074151583),(1373,9335169515514951745656),(1375,1130507972356915350),(1378,1148518522240098454),(1380,124825428261900238379884582),(1384,1139528367697477686),(1386,2352987311010934225596850825756684),(1389,1148539963052540076),(1390,2793757),(1393,15975416359963360264212),(1395,38387674831768577091616788),(1397,507587455961990950708201242668),(1398,1148553159809441964),(1399,140203773083820),(1400,106115154288793),(1408,1148522370866495638),(1414,3416373),(1415,631418941461494533986939224198),(1420,140200551833772),(1421,17114800344),(1427,139104932757704),(1440,1139529467276443853),(1441,119861063303365),(1445,9408970011955728621740),(1447,136905708183753),(1451,2535593389368047305812987735097364),(1452,136354877857879),(1453,136347764326487),(1454,11363716797751875772452),(1455,1116998264529788953),(1458,93696104744499372399837215),(1460,2150158270771006118234128973406212),(1461,12953534641),(1466,12544182333624451244061),(1467,2040039),(1471,136902083584064),(1472,16711868629),(1473,950370032562618505),(1476,232759326963731764562383650841),(1481,140203236270257),(1483,139650191564854),(1485,122609909473438),(1491,139101174423712),(1492,16980394148),(1494,93090424309049696622772249),(1496,139103657705574),(1500,7674714813513627435144),(1512,124259109470341),(1520,1139516820409344160),(1521,959367336615452819),(1527,7969961819875954598024),(1533,77078097771412606093090966),(1535,15973589168),(1536,113260906135695),(1538,2039991),(1541,631424986976031819071848169606),(1542,129755526881444),(1544,102763306749625409193877524),(1550,9150553435095270719608),(1552,2393611563733162676467502080507924),(1554,106115154313373),(1556,1107994922022486151),(1560,287233222348656069942127542292),(1576,140202632143007),(1581,140203236311206),(1587,138004548583588),(1604,9150404799263056273449),(1611,7047444454062500708488),(1619,1116992766971650089),(1621,1116976274297233449),(1622,1148553159809417388),(1635,1148557008100319422),(1639,77078356169944825700270200),(1644,9150589481488032718968),(1656,2353014557480190524965911041089556),(1661,1148547662855405744),(1668,1148557007630295199),(1671,140203236393136),(1687,767558489734897463723427094553),(1693,9335169515514481582200),(1694,1004424227167240348),(1699,12987449131896866013216),(1700,1117012568382709880),(1704,1785005566613209172068741805162504),(1705,17281748935912820717348933904443293704),(1707,1116971880478416921),(1709,108202698242201285109932073),(1711,7969930301278451204229),(1722,136352864346137),(1724,93695551342177711003418671),(1726,9150337241971252297848),(1727,1148538315999994054),(1731,16711868569),(1739,13960323248),(1755,16711876823),(1771,16711868617),(1778,1148557009912316094),(1782,124523196739434889154707464),(1786,1121513969188143256),(1792,140202632265903),(1801,1148524020133838998),(1804,140201625632927),(1812,93696104730988573517668377),(1815,140202632405182),(1817,138555176222785),(1821,2040023),(1826,86871888756769),(1833,139652339318879),(1856,140203236450505),(1873,9408960991561059467416),(1876,9150404802561591402519),(1877,31133049917339088586006553),(1883,13758963876),(1898,977398225181523992),(1904,136901412503606),(1906,136905774579814),(1910,262470492037476332790507159556),(1919,968389931113570457),(1926,14610298740171107565634),(1940,7969952794534355320979),(1942,7969961814378463568008),(1943,968378385771577497),(1944,1035941177416278183),(1945,7969952812676565639318),(1947,972894623742074901),(1966,17114652870),(1969,9076667379610442629270),(1970,1148524020133937302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0018197148d 0x1b64114898b03c9 0x8740d288e903ea 0x197420984d105aa) (w 0x1f8c4b881870392 0x4b409a876b1006 0x2a3c0578a4710a6 0xc52287470f7a)) (q (w 0x3e4108832900a2 0xe1c3833312b2 0x2be6ba802308f1 0xac1bb40038006) (w 0x4660b7840b0213 0x3074138807d0035 0x8cc21781091072 0x4665d383290232))) (q (q (w 0xae045802b0679 0x1ef4523865d0095 0xaf412580850097 0xd1c1a282710236) (w 0x102c46a83770e76 0x216194816f022e 0x46c29f80c302c1 0xd1c16880a90cb2)) (q (w 0x22e5808309161e 0x7bc29f809f01a1 0x544474409f8152 0x1e4c16886ef0a52) (w 0x27c17388f90f6a 0x8cc0458c1d00fa 0xdac20684eb0122 0x2143de8a4702f2)))) (q (q (q (w 0x274c08c8a450652 0x2744001c9390006 0xc07b8a471296 0x1a1a03ec3d50007) (w 0x1f45228003073a 0x3340f1867c8117 0x81c50a81e50a6a 0x18cc004409f922a)) (q (w 0x17540d085fb007a 0x4d41038418807b 0xc3c1608b5c8187 0x22c4714809f07f6) (w 0x20145868a650fe6 0x173c3ff87fd1002 0x4d41c38747122a 0x8bc01c409f942a))) (q (q (w 0xe41e884068073 0x4e43e98843013e 0x404510803d142a 0x109c50080510186) (w 0x1d7410383870666 0x1ef452380f71466 0xf423c403992e2 0x1ef452380391aea)) (q (w 0x291400189390116 0x194343403980fa 0x1f4522803913a6 0x2aec06940038006) (w 0x2ec522803993de 0x73201ec9e90f92 0x19642987e3018a 0x5c1288a45026a))))) (q (q (q (q (w 0x14401e8a210f92 0x3e44f4821b16be 0x282a00bc93912b2 0x33ec06a850b0716) (w 0x23a436a853f01ae 0x34244f78143046a 0x4b402d832b0176 0x15f44888187122a)) (q (w 0x1f240af8a450ffe 0x274c01e8a210be2 0x1444ac80f9002e 0xc4f4821b16be) (w 0x2ab200bca151272 0xf652289ef1a76 0x27a403ec7c90176 0x19200bc003002e))) (q (q (w 0x244407c8251014a 0x1965af89e90436 0xc1c406884f11b1 0x257c21581c9057e) (w 0xdc31e81db03be 0x732045c0f9030e 0x14c4063807515ba 0x4bc037808b0cfa)) (q (w 0x1944e98d0912e2 0x24440c38037002a 0xbbc0af886f0ffe 0x291401c8a210e92) (w 0x14407c87c90176 0x86c5af8a011472 0x291200ac49913d2 0xde3e480bb00f2)))) (q (q (q (w 0x24e400b801512b2 0x24e4057800313d2 0x563b58ab68007 0x274c132825f0389) (w 0xe6c519891b0eaa 0x18c455d818f19b2 0x1b3c313819d0c56 0x1ffc5868a011472)) (q (w 0x1ac0c387fd14ca 0x5e01c8a470aa2 0x73412281ab16d1 0x20dc40582050392) (w 0x3e40c387ff161a 0x19f4299852f0a6a 0x291c00b89710c9a 0x280451c80510072))) (q (q (w 0x1ac0c388051162 0x288200bc0f90422 0x1ffc028801702be 0x3e4108806b030e) (w 0x1a7c23787d0802f 0x1adc51d88c50602 0x25c451986cd0356 0x154402588e709f2)) (q (w 0x91451089d30f3a 0x1c7c3918337148e 0x12bc0e481cd0e32 0x2a3c3de8a3f02be) (w 0x20dc00b8a450e8e 0x202c58688f11176 0x1ac0c387ff0ffa 0x280451c8051142a)))))) (q (q (q (q (q (w 0x105200bc0f90422 0x189c385815f0a82 0x1440118a210d9e 0x25644f4801701f2) (w 0x12e49c80031956 0x1c2c037c0a90911 0x24542a0832d11be 0x57c03ac7ff1146)) (q (w 0x1ef452380231442 0x27a400b804b148a 0x3e40018cab00a2 0x26ba00bc93912b2) (w 0x150419283df068a 0x194096891513a6 0x1ffc2e489111146 0x291401c8a2102be))) (q (q (w 0x5c21387c90176 0x8440018cab00a2 0x2bc49c895901f2 0x27a41ea80179272) (w 0x1960e780168097 0x117c29685350169 0x2a433e86330da2 0x285402880650c7a)) (q (w 0xe744b882071aea 0x20144588939002e 0x35d4655818700cb 0x81c0018a1500d6) (w 0x1ef4523839d12e2 0x38ba03cc939002e 0x3cc455f408b8cb2 0x27e20683f705ce)))) (q (q (q (w 0x27c054865301f5 0x274c20688e70116 0x1941e3812d026a 0x81c50a80031956) (w 0x24e400b839d12e2 0x1ef4523807901da 0x1964f4804b148a 0x81c2e4815f0ffd)) (q (w 0x1ef4523839d12e2 0x288408083d5148a 0x32ac02889e900ca 0x24e40018d75002e) (w 0x194213807c80cb 0x1bc3494065802e 0x11245d682411d6e 0x223c2b385650e4a))) (q (q (w 0x4043a48051161a 0x1ef4523810100ea 0x288423c804b148a 0x32ac49c89e90046) (w 0xda001c0650006 0x5c0328003084e 0x5e32d89588007 0xd84038815d12e1)) (q (w 0x39c08d404b8006 0x8ac11f815680cb 0x5dc76a8551036a 0x46a037c76b0b06) (w 0x154409889b304aa 0x1d604685dd1442 0xa03cc6590135 0x79c383407d8416))))) (q (q (q (q (w 0xe6c53f87670b46 0x189c367851502ae 0x23a403e804502d6 0x1e8c4f489851682) (w 0x5dc5108ed50aa2 0x1164a585830006 0x14bc44a801d06d9 0x57c33e885310b2)) (q (w 0x1d7419982ef12aa 0x762e181050e92 0x13dc04b871d08ed 0x15945ba81ab0352) (w 0x223c47b81c9039a 0x22c445388a51022 0x170c08285350cfa 0x29a03ec64d0402))) (q (q (w 0x66414f8839005a 0x8c40438be108fa 0xa464b402d8652 0x11f40ab829f1072) (w 0x8c4043802d17c2 0x1f448a40298652 0x82c4b883ff0052 0x1d744f48a0100a2)) (q (w 0xb64a5800312b2 0x24cc34f846d0879 0x2dd4226844b0e42 0x22f442988950aca) (w 0xccc0af895510b2 0x1adc2e181050eba 0x26e653807d84ca 0x28e40288045005a)))) (q (q (q (w 0x28cc4e98a1512b2 0x1bc1628006805b 0x3b542a8876b02d6 0xc01c858302ee) (w 0x1e0168a4713d2 0xa840f980770511 0x22b46a38d96808b 0x23e4429863d0152)) (q (w 0x114120824d06b2 0x274c199800300a2 0x8040cb84eb0652 0xc194856d12e2) (w 0x2564082874913d2 0x1c510809b0b86 0x144519802d148e 0x274c50a89591472))) (q (q (w 0xb64e889e8800f 0x2ac0c7816b00c9 0x15442c181771daa 0x1ef40588a46808b) (w 0x1c0168a4500cb 0x6fc48f400793d2 0xb60bb85831daa 0x25c402580851489)) (q (w 0x12e001836100e2 0x12c44c80570d35 0x1c44b8840b1dfe 0xd8450a802d1442) (w 0xb2c525402d8006 0x58c016878905a6 0x1e4f48003000e 0xb621380390175))))))) (q (q (q (q (q (q (w 0x72025c7c9148a 0x25c466383f10c7a 0x1a4c12682d50afe 0x8542138a390d9e) (w 0x11241c187c5148e 0x214c44a85c30aca 0x4140288a1504a2 0x2564003804b1442)) (q (w 0x12c510860500fa 0x256450a8a3900a2 0x7651980070706 0x542016c02d000d) (w 0xc2411b831f0146 0x181202bc1631e5a 0x150a016c007005a 0x9340f984fd010e))) (q (q (w 0x27bc18f8aad004e 0x64c30281630612 0xc003801d13a6 0x1412d8692804f) (w 0xd1428188f3050e 0xc58c82bd199e 0x3032037caad0d9e 0x141c0028c2908ce)) (q (w 0x58c3b988e90532 0x1eb4029828680e3 0x1ce439b822506fa 0x140c27e8691015a) (w 0xaec03782cb00e2 0x109c4f786cf155a 0x274c3b981630326 0x1c0138003003a)))) (q (q (q (w 0x760038605005a 0x362013c193000d 0x181400e80270072 0xb5c1444007800e) (w 0x67c3ed8561107e 0x4b40a2813f0352 0x204c3f181ff0392 0x214c04b8099012a)) (q (w 0xccc1ac8ad51096 0x157c0828749122a 0x1ef452280750052 0x280402889d307fe) (w 0x7cc120801b1472 0x19344ac82010652 0x2345f78971148e 0x7600180070bba))) (q (q (w 0x1dcc13889410781 0x6c0f9801d02c6 0xc003808d0652 0x6e4f480070122) (w 0x25c200ec023000d 0x1d8c1ff812d03f2 0x29943048d3d0872 0x25543c7884b14ee)) (q (w 0x237c6a482fd05f6 0x1b3c3858703052a 0x256400e8a210c4e 0x291c3aa89e9000e) (w 0x6c65389d31466 0x3cba013ca471296 0x1b3c14a842f0792 0x27a40138ba70c4e))))) (q (q (q (q (w 0x291c4a58003000e 0xab4012825a804f 0x50c47481751d6e 0x1d8c1f5812d0116) (w 0x25544258a650872 0x329c3ae801d1442 0x6c013804713a6 0x1c2ee895913d2)) (q (w 0xc4200dca330006 0x20ec42187d5012a 0x9ac21582c30fd2 0x7741f881a9034e) (w 0xccc1c18d790eba 0x14f46af8a02803b 0x19742d4808102ce 0x96046876b0bba))) (q (q (w 0x21bc0e4801d0399 0x214c5868a650fc6 0x288408282511096 0x28e450080510096) (w 0x23a200ec959042a 0x1e40a18c0100ae 0x744e9816303d2 0x1264046802512e2)) (q (w 0x28cc00180070bba 0x7600d8193084e 0x2040b38b830559 0x2d944b8865d1512) (w 0x2884128884b14ca 0x2564132804b0eba 0x1dac00180070bba 0x224165828a804b)))) (q (q (q (w 0x12cc1568eb711be 0x1814213878d0daa 0x1e40a18d4911d2 0x7401289d302c6) (w 0x28cc00d81930ed6 0xc00385dd0932 0x1ef44e88a448037 0x1f1400d89e9148e)) (q (w 0x35241ec401d948e 0x3fc62d8d7f0e6e 0x6c241801d004b 0x1e00180070bba) (w 0x1c00dc3d51295 0x744178a46803b 0x27a400380030652 0x1c00d89e8803b))) (q (q (w 0x11d4236805c8037 0xa3c258867d0896 0x2174447887f115a 0x1a435b885910b6) (w 0x53a013c2090a6a 0x1f94149810f048a 0x4fc33e88b1106a 0x10e43b181eb03c2)) (q (w 0x1a429a8209004e 0x1d7419982650d6e 0x2454196882e804f 0x17645108027804e) (w 0x280402885830b5a 0xe744b881771472 0x8b46128ca713a6 0x1c1ea8a450006)))))) (q (q (q (q (q (w 0xb61e88aec8053 0x1dac2a884a30152 0x28842e180268073 0xf5452280290072) (w 0x25c461289d3194e 0x7400d8a47073a 0x1442c189e9045a 0xc0bb8a391402)) (q (w 0x7650a8a33000e 0x1f2401e40278326 0x76013801d000e 0x1a00dc01b148d) (w 0x2bba013c00301ea 0x3ac5b58bff02ea 0x9c0cd8a030ab2 0x1e40a1811511d2))) (q (q (w 0xc11685dd0932 0x74003801b13d2 0xb64329802c804f 0x1dac01381570106) (w 0x177400389e90036 0x1a00dc003003a 0x6c00e8427006e 0x1a00dc9d1000f)) (q (w 0x1a00ec003008a 0x27a400d8a4500ca 0x1f2406c8a448037 0x109c003801d0176) (w 0x274405d401b8036 0x1c52387bd148a 0x120c2ee8024803b 0xc003801b003a)))) (q (q (q (w 0xd2c0f940039c76 0x1f244ea40078542 0x763288a2a8037 0x8340bf40258006) (w 0x28aa013c91503ca 0xb6001802996b6 0x19b201bc0990321 0x103c0c140398006)) (q (w 0x2fc515403d870e 0x11649c800301d2 0x3b452a814d1aad 0x70c628803d0c7a) (w 0x88c1eb88e9104a 0xe1c2f4804512b2 0x28ac238893901d2 0xf62688a150006))) (q (q (w 0x25c32283010f39 0x73414b80e10b1e 0x1ff440588f114be 0x280448a80270ffe) (w 0x2854515847101d2 0x742013c2110c46 0x1d1c0018027065a 0x83c47484ed0826)) (q (w 0x5c49c80f909a2 0x2914012803d13a6 0x28ac5198b590072 0x291a013c00313d2) (w 0xc515817b009e 0x9e4f48027007b 0x10c49c817d13a5 0x291a022c0031456))))) (q (q (q (q (w 0x30c415c8a3311ce 0x24e408087490c3a 0x1140018a2b0086 0x28544f480271442) (w 0x1184125868e804f 0x874193830911d2 0x1ef452384d10eda 0x4b41128109148a)) (q (w 0x9c09e89d30816 0xc51589e91272 0x12ac55d826e808b 0x21fc36785990892) (w 0x1ffc400852d161a 0x3e41088187035a 0x27a407483d512b2 0x32ac0018a2b08e2))) (q (q (w 0x11435b893900d6 0x32023ca151466 0x2c3452f887f1e1a 0x1ffc3fe88010faa) (w 0x6b40c382450a66 0x1ac2388211040a 0x6b2006c7470d6e 0x28448a85350432)) (q (w 0x87409188e91406 0x2f8c00e84d10eda 0x28e4500800d12b2 0x11c42f7840b01d2) (w 0x1ac65580031456 0x3650a86b71272 0x1db410e84bb11d1 0x3e44ac801d09a2)))) (q (q (q (w 0x102c49c800d01da 0xc5158b590bde 0x1140238a451466 0x4f44e981330276) (w 0x27a45158939004e 0x364f4803d0006 0x18f43d9873505c5 0x291c52f876d1286)) (q (w 0x18740b28ae7111a 0x4043a4813d13a6 0x11c402185471272 0x285451980031456) (w 0x4f44e9840b01d2 0x27a45158939004e 0x76001800d1442 0x288400e804f00d9))) (q (q (w 0x27a40018a2b001a 0x760be8042801b 0x24e44e980278506 0x16d42318016808b) (w 0x4452280231442 0x28ac4e98333070e 0x344f489390006 0x11e011800c802f)) (q (w 0x1db410e88df11d1 0x28ac0db8a4709a2 0x11c0018a210816 0x27a400b800d0652) (w 0x7242fc84d68097 0x62c0e6832109f2 0x204430e82110a2e 0x2014451888f114e)))))))) (q (q (q (q (q (q (q (w 0x10c44b87e5106e 0x223452f8a4f0202 0x1462dd854702ca 0x6c40f880b71049) (w 0x256404e8a290396 0x1504196822900a2 0x225c40288a3122a 0x11c510810102ca)) (q (w 0x2804519804b1956 0x102c00684991472 0x24e42dd89e9002e 0x28ac32a80031456) (w 0x3600b89e90006 0x69c279852f1dd9 0x7240e6867d0356 0x18c0838a450c46))) (q (q (w 0x280407c817f00be 0x16ec09b89e91472 0x25c43248939040e 0x5e0018a2b001a) (w 0x29143a382b316b9 0x295c12e805b07aa 0x24e42dd83871712 0x11c400689710c92)) (q (w 0x27a419480031456 0x19f479b84ac808f 0x24540f2853502fe 0xa6c4e9404b942a) (w 0x27a400b8959008e 0x32ac75540179442 0x594510804b002e 0x2044447887f114a)))) (q (q (q (w 0x227452f88050fca 0x11c406f88a11136 0x81c2dd81371466 0x344b886491272) (w 0xc2f78a151456 0x5c01e89e8802f 0x5c0138938802f 0x8ca013c0031456)) (q (w 0x29141ea8ba70056 0x8c00b402b93d2 0x28840808b56807b 0x274c0158747007a) (w 0x16ec09b8b59004e 0x344b886491272 0x9e00b80031456 0xc5158045002d))) (q (q (w 0xac47386868057 0x27a40138011148a 0xa0a008c0031456 0x24e41038b59037a) (w 0x28ac00689710c92 0x4465580170006 0x291c0db8282801b 0x5c006802b11ce)) (q (w 0x360018a2b13d2 0x3600680390c09 0x2c3452f861906a9 0x460c187ff0ffa) (w 0x2a640d1811d02a5 0x9941ed4017844e 0x152013c333070a 0x15b4012402b8006))))) (q (q (q (q (w 0x101a01cc00d0652 0x8c45dc843505a2 0x19f42968535122a 0x28cc0708a5f114a) (w 0x1d3450a8329009e 0x1ba44a3403d9456 0x3842c68a330e3a 0x229c45288f114be)) (q (w 0x245424785350cfa 0xf4007808702aa 0x343118201004a 0x1d3450a83290e8e) (w 0x28ac01c89710c92 0xd5c328403d8006 0xc515803d12b2 0x15b4328403d801a))) (q (q (w 0x225c5718c20808b 0x151c2d78b75020a 0x256431180231442 0x25c4324802506ae) (w 0x2340f98241008a 0xc5158329007a 0xb43a389e9001a 0x11601389d2807b)) (q (w 0x288454f8f3312b1 0x12e2d78282808f 0x18f43238041148d 0x227c0278a328083) (w 0x28540018a2b0666 0x1adc469804480a3 0x1045238a3308e2 0xc515863d0c8e)))) (q (q (q (w 0x29840704041801a 0x1a429a84710d6e 0xcb45c989151466 0x1040bd8a470ada) (w 0x28ac3a68a15001a 0xcb408540418006 0x1141518914808b 0x9c44e89d310fe)) (q (w 0x3423886b701c2 0xc515874d142a 0x1461c28050804f 0x28cc02888e713a5) (w 0x19240bd8a47004e 0x28ac3a6804112e2 0x2b246f640278006 0xa0a020c4710d6e))) (q (q (w 0x329c199805188c6 0x196c469895913a6 0x191c3248a4712e2 0x340018a2b0c7a) (w 0x151c1414053804e 0xc515826512da 0x14202ac3850666 0xc5158333070a)) (q (w 0x274c0ad89ae80a3 0x2dac19183b700a2 0x3432d856d12b2 0x28ac0bd8a47004e) (w 0x198414140518006 0x2d643a389590c46 0x9c02980031456 0x28cc02a89d315e2)))))) (q (q (q (q (q (w 0x1560138053001a 0x19f41f588871161 0x39143c986230616 0x329c296854112b2) (w 0x1f3c41788e913a6 0x2e4c35788e71a1e 0x291c028897100aa 0xc515805302f6)) (q (w 0x280a028c027001a 0xec04181531e52 0x14200bc227002e 0xb401e80270096) (w 0x9e4f480031456 0xb621a83151071 0x1ea01cc03913d1 0x291c0aa8309001e))) (q (q (w 0x274c096800d0056 0xca40018a2b0292 0x9c4f4803912e2 0x1adc17f8dec801f) (w 0x18f429a806908e2 0x24541dc8a3303ea 0x104c1968b6b1726 0x25c411380250ada)) (q (w 0x2854096800d0292 0xae0018a2b0e9a 0x28cc03485350081 0x1ecc18589150c7a) (w 0x1034022873504ba 0x947b28e130eda 0x28543a6802b13a6 0x27a400680031456)))) (q (q (q (w 0xae0078027025a 0xe630e8623008d 0x2a7c1e280171d51 0x28ac5228043091a) (w 0x178c09540178932 0x2c00280ef02b2 0xc6c1dc8ab10182 0x134432d832d16d6)) (q (w 0xda002c2270ada 0xd640e68589048a 0x22343f2881114be 0x16bc5ba8105112e) (w 0x256414185f30a8e 0x2d64104882f11d2 0x2dac5cd86ef1466 0x1ecc3d8830b122a))) (q (q (w 0x1141988735068a 0x274c7b2876d081a 0x25c432481410292 0x5c3a38039000a) (w 0x3c0158499004a 0x28ac51c8027025a 0x18344f4800d0006 0x47a002c0031456)) (q (w 0x4a2005c0050006 0x2a04016400d870e 0x4f415289ea801f 0x2ec200bc5b7017e) (w 0x960028b770006 0x9e4f6801f1279 0x145bb80251469 0x24ec00f89ea804b))))) (q (q (q (q (w 0x24bc00f89de8057 0xb613e8930803f 0x27aa01bc1bb1459 0x745124039823e) (w 0xc143de8a2e8077 0x140018037007b 0x11624c85ea8083 0x16fc00883b10305)) (q (w 0x32008c13d08e2 0x241432381f703f6 0x11e0208917121a 0x9743f286c5053d) (w 0x191c5498b891142 0x3e114800e8097 0x19c023832b0095 0x16fc0a3801100b6))) (q (q (w 0x46020802508e2 0xc023c11f13a9 0x46008804b800a 0x19c10c864714a9) (w 0xe2028c5bf1206 0x25ca029c0050006 0x144029865b07aa 0x16fc0a3813d01f2)) (q (w 0x256a028c04108e2 0xc01c865b001e 0x1c6c49f400f800a 0x51c028800f12e6) (w 0x3e402084710b7e 0x301400880f912f6 0xfa2007c025000a 0xe1c0234011827a)))) (q (q (q (w 0x140018c05001e 0x16c12e83ce801f 0x7cc1508333027a 0x292401889d7007e) (w 0x1042f683290bfa 0x16fc029800516ee 0x140078041180a 0xe42fe82dc8073)) (q (w 0x140bb8c05001e 0xe601189de801f 0x1400780cb13ba 0x25d201fc7bd001f) (w 0x16c4ae8a570cb6 0xb7423881f3017e 0x17f4772803113ae 0x140bb83290ef6))) (q (q (w 0x2432023c0410b7e 0x200c2e7818302da 0x27b42df83d7058e 0x81c0064051827a) (w 0x16fc02889650c92 0x1e0c477879c801b 0x1c0c3d782130d96 0x2470c86ef07d6)) (q (w 0x18f4786866b09da 0x13448640518ec2 0x21ca029c05b00ce 0x18f46288051063e) (w 0x1d1c09c8a550faa 0x143b084710b7e 0x3f4020813d0666 0x14ec295405181e2))))))) (q (q (q (q (q (q (w 0x161c00484950dde 0x2434026814d00e6 0x2ddc00181fb0432 0x14c02883d7000a) (w 0x27b44f2849907ae 0x5c4a4800d01da 0x2ddc4f184710f36 0xaca006c041000a)) (q (w 0x1f944868b5d0656 0x228402d806704ba 0x192452c8a571712 0x1334238800d12ca) (w 0x10dc02389e31386 0x12642df8c051bea 0x1040bb8b770006 0xfc0078747000a))) (q (q (w 0x27b43b08b4e801b 0x3406589dd13be 0x1e02006c005007e 0x5dc00180cb008a) (w 0x10a007c55f000a 0x3c020801796fe 0x1f14006c005001a 0xc5c0d9818c801f)) (q (w 0x164440d863d1ca6 0x29244ae821b0c6a 0xa9423883990006 0x34020813d004a) (w 0x1e4c5758008807f 0x1ecc37782bf147a 0x19143da8cad1bca 0xfb41f7863d0c7e)))) (q (q (q (w 0x86c008859107d6 0x2ddc2f684370732 0xfc020813d000a 0x34020802508e2) (w 0x18d403f8a768023 0xa94524803112ba 0xc60068041027a 0x16c033804d122d)) (q (w 0xdc415f80dc807f 0x299452f821310e6 0x61431e87fd18a2 0x4f41eb803f14aa) (w 0x38a01fca3d08e2 0x86c01f89730c92 0x3f4018800b12b6 0x11c419983990022))) (q (q (w 0x17b40078025054a 0x10409e800516ee 0x3a8c512400b801a 0x2c3b080308023) (w 0x5dc00184990022 0x2e002800f004a 0x1403080931635 0x4408f8a228023)) (q (w 0x1400780030016 0x2c3e4800c8017 0x1f2402085bb0096 0x2e0028c05001a) (w 0x10400687c90085 0x47c019400b8016 0x2c0028b770006 0xe2006c7bd0082))))) (q (q (q (q (w 0x32c4ee89c3003a 0x1f140208005001a 0x2ddc2fe8a36801b 0x3b82007c00d000a) (w 0x34002800f0bd2 0x2582005c00b0082 0x1400580cb001a 0x342fe8060801f)) (q (w 0xea005c0050016 0x1400680410bfa 0x2b4400d400d8016 0x2c0078003001a) (w 0xaa005c005180a 0x1401382ed0f7a 0x2c002801f0016 0xc005802d1166))) (q (q (w 0x9a006c0050bfa 0x10c002800f8f92 0xc005802d036e 0x6400285fd001a) (w 0x5a41a38f628007 0x361c05d40058ee6 0x164001800101b6 0x19d402c400b8006)) (q (w 0x46a005c0030016 0x7cc02484a503fa 0x71c19481270542 0xc243400d8006) (w 0x645c08a448023 0x7606d80ba8037 0x965c080030036 0x6e01280110035)))) (q (q (q (w 0x9600d80190051 0x94719800d13d5 0x285c6028032801b 0x9401b8b770046) (w 0x34005893b0036 0x2e00d8025023e 0x2a006c5771261 0x6449c401b8f7a)) (q (w 0xa600c89e8804b 0x27a4015c7c90015 0x2f42018c0030002 0xc2019c00304b2) (w 0x23a012c0250032 0xa82018c0030686 0xca409381f31afa 0x27a400181c70062))) (q (q (w 0xee00c802b0073 0xac4f480030225 0x1cc411e403f8032 0xb5410e80091686) (w 0x1dac20984d1002a 0x11b446440158006 0xb046ad869d0fd2 0x20c41b882a90e46)) (q (w 0xfec1fa8a651176 0x35446a987fd1002 0x544b881350206 0x1f244f487bd148e) (w 0x35d40358a390016 0x1d74012803f0422 0x8c50a86b704ca 0x1ee200ac03b0032)))))) (q (q (q (q (q (w 0x1ba408687930ca6 0x6c523876f031e 0xec1b080151466 0x1c1200ac0191456) (w 0xc40598b4b0d12 0x43407284431816 0x291c3b48a951eba 0xaac37580330f7a)) (q (w 0x28cc34183610016 0x2450a803b0bd2 0x160c2f784bb061a 0x8c0128177002a) (w 0x2600181250032 0x4342ae80cf1815 0x13c3b48a951eba 0x160c1b0801b148e))) (q (q (w 0x9400a85e91466 0x640118a150076 0xe2004c0030012 0x241ca838d0722) (w 0x12408d4009804a 0xca40f982a1024e 0x5600181c70062 0xf2c7b185db1839)) (q (w 0xcfc3b9802b13d2 0xc004801913a6 0x280c17585128037 0x291c26985a50396) (w 0xc641e585ef0f7a 0x176c00d802b13d2 0x274c19f802502ee 0x1e6c00480190046)))) (q (q (q (w 0x2e04004c0030016 0x9a00dc00b007a 0xac00587bd0bfa 0x545bf40258012) (w 0x56004802b0016 0x17a43bd87bd1dc9 0x2c01180150802 0x6c012802b0012)) (q (w 0x2c2fe8b96802b 0x22005c0150012 0x72004c00b180a 0xc72005c003084e) (w 0xc006800b0f92 0x24e400089e88017 0xc00580018032 0x2c00c860c8017))) (q (q (w 0xc62000c0030002 0x74515400b8006 0x363e48043148a 0x24510800b13d2) (w 0x109c00640158006 0xc00c80091442 0x5600c8014801b 0x10c52280db1455)) (q (w 0x6e00180091442 0x7621387c90176 0x8e00183290191 0x25c416a83230171) (w 0x28ac09e82f8804b 0x38040548a2a804f 0x28cc00380f319e2 0xa842b48049017a))))) (q (q (q (q (w 0x71c19484fb03e6 0x288400d874513a6 0x1e0018a150012 0x6e0c081b90981) (w 0x1d7400d81350049 0x245108e811466 0x8c6448111004e 0x29143a287bd148e)) (q (w 0x84430f84790022 0x2884537801d13d2 0x544ac81770012 0x6e00c800113a6) (w 0x34bc0968bfb12e1 0x1c9438b8545079e 0x223c532876b1822 0xcec3ff87fd1456))) (q (q (w 0x32242e4806b0222 0x1d143de8a47000e 0x28542f88011148a 0x84400e89e90036) (w 0x544ac8a6f0c3e 0x2884000847902ee 0x1e00c89d30012 0xb200acaa5125d)) (q (w 0x65400a80431b6e 0xc18e87750012 0xc740048b26802b 0x560038003002a) (w 0x6e00487c9003d 0x6c2fe81b7001d 0x1c6c38577002a 0xa343de8014801f)))) (q (q (q (w 0x4a007c007001e 0x288c6eb82810f8a 0x1264065800913be 0x375c01b40138006) (w 0x4e00380130086 0x560048b271445 0x540218e3b006d 0x2dfa009c0070026)) (q (w 0x1c24c80cb0f92 0x1d946fa40138026 0x3c0bb80130ef6 0xda003c009000e) (w 0x64510400f8086 0x56001833e8027 0x11aa00dc00304b1 0xc26f401d8006))) (q (q (w 0x8e00184e4803f 0x16f2012c0030241 0xc01040278006 0xae00183ca8043) (w 0xcba016c003038d 0xc16440318006 0x5cc007848c8007 0xce138837a801f)) (q (w 0x288c5d4801f0e56 0x1c01680150012 0x2914019801e806f 0x3014003802d002a) (w 0x7e00387730032 0xdc00f8019001d 0x3014510401f8012 0xce00380090032))))))))) (q (q (q (q (w 0xa8201bc7c9003d 0x76194801d04e2 0x1c3b980030051 0x1dcc0018b7f006e) (w 0xe00f8037000e 0x1c016801d0051 0x744f08017006e 0xcc01b8007005a)) (q (w 0x94c52340038006 0xc0038021146e 0x3200bc0090026 0xd2006c007180a) (w 0x764f189e90d6a 0x644f480111295 0x1b446334011801a 0xa1c42082630152))) (q (q (w 0x9c1bc80030042 0x46c011802f0036 0x143b9803102e2 0x291c00380150056) (w 0x341a680290032 0x192461040058022 0x2c53789590c52 0x644f48971026e)) (q (w 0x2d642da80430dbe 0x840048013000a 0x40bb800d000e 0x84004801c8017) (w 0x160c0068003000e 0x18f456d4003800a 0x29bc4ac86291842 0x2b1417181cb004a)))) (q (w 0x16d436f8011002e 0xac00c8a21001e 0x142c18b590006 0x2400081770016) (w 0x340038021002a 0x7180a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h48 h64 h81 h92 h94 h112 h114 h116 h120 h122
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3436,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 Z781 48),Z4097,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1577,(R u37 Z2296 37)⟩,⟨⟨Z181,Z3658,Z181,Z181⟩,Z981,Z1798,(R Z2511 u50 50)⟩,⟨⟨Z475,Z3888,Z475,Z475⟩,Z1182,(R u101 Z1935 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z588,Z3995,Z588,Z588⟩,Z1393,(R Z2169 u122 122),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z805,Z4121,Z805,Z805⟩,Z1599,(R u48 Z2343 48)⟩,⟨⟨Z288,Z3724,Z288,Z288⟩,(R (R Z1037 u92 92) u116 116),Z1824,Z2619⟩,⟨⟨Z502,Z3922,Z502,Z502⟩,Z1222,(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨(R Z616 u92 92),Z4028,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1410,Z2217,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,Z4160,Z883,Z883⟩,(R u101 (R u65 Z1692 65) 101),(R u48 Z2385 48)⟩,⟨⟨(R Z349 u69 69),Z3791,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1077 21),Z1859,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z525,Z3941,Z525,Z525⟩,(R u121 Z1268 121),(R u120 Z2056 120),(R u57 Z2949 57)⟩,⟨⟨(R Z668 u69 69),Z4049,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u94 Z1529 94),Z2233,(R u64 (R u48 Z3270 48) 64)⟩⟩,⟨⟨⟨Z155,Z3582,Z155,Z155⟩,Z943,Z1756,(R Z2429 u112 112)⟩,⟨⟨(R u65 Z434 65),Z3862,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1140 21),(R u101 Z1894 101),Z2806⟩,⟨⟨Z547,Z3964,Z547,Z547⟩,Z1341,Z2135,(R u121 Z3026 121)⟩,⟨⟨Z743,Z4069,Z743,Z743⟩,(R u94 Z1548 94),Z2263,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z786 48),Z4101,(R u48 Z786 48),(R u48 Z786 48)⟩,Z1584,(R u101 Z2311 101)⟩,⟨⟨Z185,Z3670,Z185,Z185⟩,(R Z988 u81 81),Z1808,(R u114 Z2586 114)⟩,⟨⟨Z480,Z3901,Z480,Z480⟩,Z1193,(R u101 Z1939 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z592,Z4011,Z592,Z592⟩,Z1398,Z2191,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z811,Z4128,Z811,Z811⟩,(R u64 Z1626 64),Z2348⟩,⟨⟨Z300,Z3760,Z300,Z300⟩,(R (R Z1041 u92 92) u116 116),Z1837,(R Z2642 u116 116)⟩,⟨⟨Z506,Z3926,Z506,Z506⟩,(R u120 Z1226 120),(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨⟨Z621,Z4033,Z621,Z621⟩,Z1414,Z2221,Z3237⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3560,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z908 u50 50),Z4167,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1712,(R u48 Z2389 48)⟩,⟨⟨Z370,Z3820,Z370,Z370⟩,(R u94 (R u85 Z1104 85) 94),(R Z1867 u116 116),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z531,Z3946,Z531,Z531⟩,(R u121 Z1280 121),(R u57 Z2070 57),(R u57 Z2956 57)⟩,⟨⟨(R Z694 u30 30),Z4053,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u94 Z1536 94),Z2238,(R u64 (R u48 Z3280 48) 64)⟩⟩,⟨⟨⟨Z160,Z3612,Z160,Z160⟩,Z954,Z1765,(R Z2433 u112 112)⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1144 21),(R u101 Z1901 101),(R u120 Z2837 120)⟩,⟨⟨Z554,Z3970,Z554,Z554⟩,Z1358,Z2141,(R u121 Z3036 121)⟩,⟨⟨Z749,Z4076,Z749,Z749⟩,(R u94 Z1552 94),(R Z2270 u112 112),Z3345⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3458,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u48 Z790 48),Z4107,(R u48 Z790 48),(R u48 Z790 48)⟩,Z1588,Z2329⟩,⟨⟨Z190,Z3710,Z190,Z190⟩,Z1011,Z1813,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z492,Z3906,Z492,Z492⟩,(R Z1205 u56 56),(R u37 Z1960 37),(R u57 Z2917 57)⟩,⟨⟨Z600,Z4018,Z600,Z600⟩,Z1402,Z2195,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z820,Z4148,Z820,Z820⟩,Z1640,Z2372⟩,⟨⟨(R Z323 u5 5),Z3764,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1057 21),Z1843,Z2646⟩,⟨⟨Z515,Z3930,Z515,Z515⟩,Z1235,(R u48 Z2020 48),(R u121 Z2939 121)⟩,⟨⟨Z645,Z4037,Z645,Z645⟩,(R u21 Z1467 21),Z2225,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u114 Z924 114),(R Z1737 u50 50),Z2401⟩,⟨⟨Z402,Z3830,Z402,Z402⟩,(R u94 (R u85 Z1110 85) 94),(R u37 Z1873 37),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z538,Z3950,Z538,Z538⟩,(R Z1309 u30 30),(R u121 Z2093 121),(R u57 Z3002 57)⟩,⟨⟨(R u94 Z709 94),Z4059,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u94 Z1540 94),(R u48 Z2242 48),Z3318⟩⟩,⟨⟨⟨Z172,Z3620,Z172,Z172⟩,Z967,Z1773,(R u64 (R u48 Z2443 48) 64)⟩,⟨⟨Z462,Z3874,Z462,Z462⟩,(R u85 Z1159 85),(R u37 Z1908 37),(R u120 Z2841 120)⟩,⟨⟨Z558,Z3978,Z558,Z558⟩,Z1365,Z2147,(R u121 Z3040 121)⟩,⟨⟨Z771,Z4080,Z771,Z771⟩,Z1559,(R Z2275 u112 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3470,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u48 Z795 48),Z4113,(R u48 Z795 48),(R u48 Z795 48)⟩,Z1595,Z2336⟩,⟨⟨Z262,Z3716,Z262,Z262⟩,Z1016,Z1818,Z2607⟩,⟨⟨Z498,Z3917,Z498,Z498⟩,Z1216,(R u101 Z1985 101),(R u57 Z2922 57)⟩,⟨⟨(R Z612 u92 92),Z4022,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1406,Z2205,Z3155⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4156,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2377 u112 112)⟩,⟨⟨Z335,Z3774,Z335,Z335⟩,(R u85 Z1064 85),Z1851,Z2667⟩,⟨⟨Z520,Z3937,Z520,Z520⟩,(R u57 Z1248 57),(R u120 Z2043 120),(R u121 Z2943 121)⟩,⟨⟨Z657,Z4043,Z657,Z657⟩,(R u94 (R u85 Z1481 85) 94),(R u48 Z2229 48),Z3263⟩⟩,⟨⟨⟨Z139,Z3574,Z139,Z139⟩,(R u114 Z929 114),(R u114 Z1752 114),Z2425⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,(R u21 Z1130 21),(R u101 Z1889 101),(R u120 Z2795 120)⟩,⟨⟨Z543,Z3958,Z543,Z543⟩,(R Z1313 u30 30),(R u121 Z2106 121),(R u57 Z3012 57)⟩,⟨⟨Z724,Z4065,Z724,Z724⟩,(R u94 Z1544 94),Z2253,Z3323⟩⟩,⟨⟨⟨Z176,Z3651,Z176,Z176⟩,Z971,Z1785,(R u64 (R u48 Z2454 48) 64)⟩,⟨⟨Z471,Z3881,Z471,Z471⟩,(R u85 Z1169 85),(R u37 Z1915 37),Z2852⟩,⟨⟨Z566,Z3983,Z566,Z566⟩,(R Z1389 u92 92),(R Z2164 u122 122),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z776,Z4084,Z776,Z776⟩,Z1569,(R u37 Z2285 37),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z782,Z4098,Z782,Z782⟩,Z1580,(R u101 Z2304 101)⟩,⟨⟨Z182,Z3661,Z182,Z182⟩,Z982,Z1799,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z477,Z3896,Z477,Z477⟩,Z1187,(R u101 Z1936 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z589,Z3997,Z589,Z589⟩,Z1395,Z2170,Z3105⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,Z4122,Z806,Z806⟩,Z1600,(R u48 Z2345 48)⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,(R Z1038 u116 116),Z1825,Z2620⟩,⟨⟨Z503,Z3923,Z503,Z503⟩,(R u120 Z1223 120),(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨⟨(R Z617 u92 92),Z4029,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1411,Z2218,Z3211⟩⟩,⟨⟨⟨Z113,Z3546,Z113,Z113⟩,⟨Z894,Z4161,Z894,Z894⟩,(R u101 (R u65 Z1698 65) 101),(R u48 Z2386 48)⟩,⟨⟨(R Z352 u69 69),Z3792,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1079 21),Z1862,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z528,Z3943,Z528,Z528⟩,(R u121 Z1271 121),(R Z2059 u112 112),(R u57 Z2950 57)⟩,⟨⟨(R Z669 u69 69),Z4050,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u94 Z1530 94),(R u48 Z2234 48),(R u64 Z3271 64)⟩⟩,⟨⟨⟨Z156,Z3589,Z156,Z156⟩,Z944,(R u114 Z1757 114),(R Z2430 u112 112)⟩,⟨⟨(R u65 Z437 65),Z3863,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1141 21),(R u101 Z1895 101),Z2823⟩,⟨⟨Z548,Z3965,Z548,Z548⟩,Z1342,Z2138,(R u121 Z3027 121)⟩,⟨⟨Z744,Z4072,Z744,Z744⟩,(R u94 Z1549 94),Z2264,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z787 48),Z4102,(R u48 Z787 48),(R u48 Z787 48)⟩,Z1585,(R u101 Z2316 101)⟩,⟨⟨Z186,Z3694,Z186,Z186⟩,Z989,Z1809,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z486,Z3902,Z486,Z486⟩,Z1194,(R u101 Z1940 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z595,Z4013,Z595,Z595⟩,Z1399,Z2192,Z3129⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z814,Z4130,Z814,Z814⟩,(R Z1627 u30 30),Z2361⟩,⟨⟨Z305,Z3761,Z305,Z305⟩,(R u21 Z1044 21),Z1839,(R Z2643 u116 116)⟩,⟨⟨Z510,Z3927,Z510,Z510⟩,(R u120 Z1227 120),Z2009,(R u121 Z2936 121)⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,Z1415,Z2222,Z3251⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,(R u65 Z118 65),(R u65 Z118 65)⟩,Z921,Z1723,(R u48 Z2390 48)⟩,⟨⟨Z377,Z3821,Z377,Z377⟩,(R u94 (R u85 Z1107 85) 94),(R Z1868 u116 116),Z2753⟩,⟨⟨Z532,Z3947,Z532,Z532⟩,(R Z1282 u81 81),(R u57 Z2074 57),Z2999⟩,⟨⟨(R Z695 u30 30),Z4054,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u94 Z1537 94),Z2239,(R u64 (R u48 Z3283 48) 64)⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,Z956,Z1770,(R u64 (R u48 Z2438 48) 64)⟩,⟨⟨Z455,Z3871,Z455,Z455⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120)⟩,⟨⟨Z555,Z3971,Z555,Z555⟩,Z1362,Z2142,(R u121 Z3037 121)⟩,⟨⟨Z755,Z4077,Z755,Z755⟩,Z1553,(R Z2271 u112 112),Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3460,Z35,Z35⟩,⟨(R u48 Z792 48),Z4108,(R u48 Z792 48),(R u48 Z792 48)⟩,Z1589,(R u48 Z2330 48)⟩,⟨⟨Z191,Z3712,Z191,Z191⟩,Z1013,Z1814,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z495,Z3908,Z495,Z495⟩,(R Z1206 u56 56),(R u37 Z1969 37),(R u57 Z2918 57)⟩,⟨⟨Z602,Z4019,Z602,Z602⟩,Z1403,Z2201,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z87,Z3514,Z87,Z87⟩,⟨(R Z825 u112 112),Z4151,(R Z825 u112 112),(R Z825 u112 112)⟩,(R u94 Z1646 94),Z2373⟩,⟨⟨(R Z326 u5 5),Z3767,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),Z1844,Z2655⟩,⟨⟨Z516,Z3933,Z516,Z516⟩,(R u57 Z1239 57),(R u48 Z2022 48),(R u121 Z2940 121)⟩,⟨⟨Z648,Z4038,Z648,Z648⟩,(R Z1470 u30 30),Z2226,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3569,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u114 Z925 114),Z1749,Z2420⟩,⟨⟨Z403,Z3833,Z403,Z403⟩,(R u94 (R u85 Z1111 85) 94),(R u37 Z1876 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z539,Z3951,Z539,Z539⟩,(R Z1310 u30 30),(R u121 Z2096 121),(R u57 Z3003 57)⟩,⟨⟨(R u94 Z714 94),Z4062,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u94 Z1541 94),Z2243,Z3319⟩⟩,⟨⟨⟨Z173,Z3632,Z173,Z173⟩,Z968,Z1774,(R u64 (R u48 Z2445 48) 64)⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,(R u85 Z1166 85),(R u37 Z1909 37),(R u120 Z2842 120)⟩,⟨⟨Z560,Z3979,Z560,Z560⟩,Z1366,Z2154,(R u121 Z3041 121)⟩,⟨⟨Z772,Z4081,Z772,Z772⟩,Z1560,Z2276,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3471,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 Z796 48),Z4114,(R u48 Z796 48),(R u48 Z796 48)⟩,Z1596,(R u48 Z2340 48)⟩,⟨⟨(R Z270 u5 5),Z3718,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1018,Z1819,Z2615⟩,⟨⟨Z499,Z3918,Z499,Z499⟩,(R u120 Z1217 120),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,Z1407,Z2206,Z3158⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4157,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2379 u112 112)⟩,⟨⟨Z343,Z3784,Z343,Z343⟩,(R u85 Z1066 85),Z1853,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z521,Z3938,Z521,Z521⟩,(R u57 Z1251 57),(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨⟨Z660,Z4044,Z660,Z660⟩,(R u94 (R u85 Z1482 85) 94),(R u48 Z2230 48),(R u64 Z3265 64)⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,(R Z930 u81 81),Z1753,Z2426⟩,⟨⟨(R u1 Z408 1),Z3858,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1131 21),(R u101 Z1890 101),(R u114 Z2796 114)⟩,⟨⟨Z544,Z3959,Z544,Z544⟩,(R Z1314 u30 30),(R u121 Z2109 121),(R u57 Z3013 57)⟩,⟨⟨Z734,Z4066,Z734,Z734⟩,(R u94 Z1545 94),Z2257,Z3325⟩⟩,⟨⟨⟨Z177,Z3652,Z177,Z177⟩,Z972,Z1788,(R u64 (R u48 Z2455 48) 64)⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,(R u85 Z1170 85),(R u101 Z1932 101),Z2858⟩,⟨⟨Z567,Z3985,Z567,Z567⟩,(R Z1390 u92 92),(R Z2166 u122 122),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z777,Z4089,Z777,Z777⟩,Z1570,(R u37 Z2287 37),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z4099,Z783,Z783⟩,Z1582,(R u101 Z2307 101)⟩,⟨⟨Z183,Z3665,Z183,Z183⟩,(R Z983 u81 81),Z1800,(R u114 Z2574 114)⟩,⟨⟨Z478,Z3897,Z478,Z478⟩,Z1188,(R u101 Z1937 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z590,Z4003,Z590,Z590⟩,Z1396,Z2181,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z808,Z4123,Z808,Z808⟩,Z1605,Z2346⟩,⟨⟨(R Z297 u69 69),Z3758,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1039 u92 92) u116 116),Z1830,Z2639⟩,⟨⟨Z504,Z3924,Z504,Z504⟩,(R u120 Z1224 120),(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨⟨Z618,Z4031,Z618,Z618⟩,Z1412,Z2219,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z897,Z4165,Z897,Z897⟩,(R u101 (R u65 Z1703 65) 101),(R u48 Z2387 48)⟩,⟨⟨Z365,Z3810,Z365,Z365⟩,(R u21 Z1086 21),(R Z1865 u116 116),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z529,Z3944,Z529,Z529⟩,(R u121 Z1274 121),Z2064,(R u57 Z2952 57)⟩,⟨⟨Z671,Z4051,Z671,Z671⟩,(R u94 Z1532 94),(R u48 Z2235 48),(R u64 (R u48 Z3274 48) 64)⟩⟩,⟨⟨⟨Z158,Z3606,Z158,Z158⟩,Z945,(R u114 Z1758 114),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z440 65),Z3864,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1142 21),(R u101 Z1896 101),Z2824⟩,⟨⟨Z550,Z3966,Z550,Z550⟩,Z1352,Z2139,(R u121 Z3028 121)⟩,⟨⟨Z747,Z4073,Z747,Z747⟩,(R u94 Z1550 94),Z2265,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4103,Z788,Z788⟩,Z1586,(R u101 Z2317 101)⟩,⟨⟨Z187,Z3707,Z187,Z187⟩,Z990,Z1811,(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z488,Z3903,Z488,Z488⟩,Z1199,(R u101 Z1941 101),(R u57 Z2914 57)⟩,⟨⟨Z596,Z4015,Z596,Z596⟩,Z1400,Z2193,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z815,Z4131,Z815,Z815⟩,(R u94 Z1634 94),Z2362⟩,⟨⟨Z308,Z3762,Z308,Z308⟩,(R u21 Z1046 21),Z1840,(R Z2644 u116 116)⟩,⟨⟨Z512,Z3928,Z512,Z512⟩,(R u120 Z1228 120),Z2011,(R u121 Z2937 121)⟩,⟨⟨(R Z643 u5 5),Z4035,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1461 21),Z2223,Z3257⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u114 Z922 114),Z1727,(R u48 Z2392 48)⟩,⟨⟨Z378,Z3823,Z378,Z378⟩,(R u85 Z1108 85),(R Z1869 u116 116),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z533,Z3948,Z533,Z533⟩,Z1288,(R u57 Z2076 57),(R u57 Z3000 57)⟩,⟨⟨(R Z697 u30 30),Z4055,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u94 Z1538 94),(R u48 Z2240 48),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨⟨Z163,Z3614,Z163,Z163⟩,Z957,Z1771,(R u48 Z2439 48)⟩,⟨⟨Z459,Z3872,Z459,Z459⟩,(R u85 Z1157 85),Z1905,(R u120 Z2839 120)⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,Z1363,Z2143,(R u121 Z3038 121)⟩,⟨⟨Z757,Z4078,Z757,Z757⟩,Z1554,(R Z2272 u112 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3465,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u48 Z793 48),Z4111,(R u48 Z793 48),(R u48 Z793 48)⟩,Z1591,(R u48 Z2332 48)⟩,⟨⟨Z258,Z3713,Z258,Z258⟩,Z1014,Z1815,Z2594⟩,⟨⟨Z496,Z3915,Z496,Z496⟩,Z1213,(R u37 Z1971 37),(R u57 Z2919 57)⟩,⟨⟨Z604,Z4020,Z604,Z604⟩,Z1404,Z2203,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨(R Z826 u112 112),Z4152,(R Z826 u112 112),(R Z826 u112 112)⟩,(R (R Z1657 u92 92) u128 128),Z2374⟩,⟨⟨Z331,Z3769,Z331,Z331⟩,(R u85 Z1060 85),Z1845,Z2656⟩,⟨⟨Z518,Z3934,Z518,Z518⟩,(R u57 Z1242 57),(R u48 Z2029 48),(R u121 Z2941 121)⟩,⟨⟨Z650,Z4039,Z650,Z650⟩,(R u94 (R u85 Z1475 85) 94),Z2227,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u114 Z927 114),(R u114 Z1750 114),Z2421⟩,⟨⟨Z404,Z3835,Z404,Z404⟩,(R u85 Z1112 85),(R u37 Z1885 37),(R u120 Z2793 120)⟩,⟨⟨Z541,Z3954,Z541,Z541⟩,(R Z1311 u30 30),(R u121 Z2100 121),(R u57 Z3010 57)⟩,⟨⟨(R u94 Z716 94),Z4063,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u94 Z1542 94),Z2251,Z3321⟩⟩,⟨⟨⟨Z174,Z3641,Z174,Z174⟩,Z969,Z1775,(R u64 (R u48 Z2447 48) 64)⟩,⟨⟨Z469,Z3876,Z469,Z469⟩,(R u85 Z1167 85),(R u37 Z1910 37),Z2849⟩,⟨⟨Z564,Z3980,Z564,Z564⟩,Z1367,Z2156,Z3052⟩,⟨⟨Z773,Z4082,Z773,Z773⟩,Z1565,(R u37 Z2278 37),Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z798,Z4117,Z798,Z798⟩,Z1597,(R u48 Z2341 48)⟩,⟨⟨Z284,Z3721,Z284,Z284⟩,Z1027,Z1821,Z2616⟩,⟨⟨Z500,Z3919,Z500,Z500⟩,Z1219,(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨(R Z614 u92 92),Z4024,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1408,Z2213,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3522,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4158,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2382⟩,⟨⟨Z346,Z3786,Z346,Z346⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1855,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z522,Z3939,Z522,Z522⟩,Z1256,(R u120 Z2049 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z665 u69 69),Z4047,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1488 85),Z2231,(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨⟨Z149,Z3578,Z149,Z149⟩,Z936,(R u114 Z1754 114),Z2427⟩,⟨⟨(R u1 Z414 1),Z3859,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1132 21),(R u101 Z1891 101),(R u114 Z2797 114)⟩,⟨⟨Z545,Z3960,Z545,Z545⟩,(R u94 Z1331 94),Z2112,(R u57 Z3014 57)⟩,⟨⟨Z736,Z4067,Z736,Z736⟩,(R u94 Z1546 94),Z2258,Z3327⟩⟩,⟨⟨⟨Z179,Z3654,Z179,Z179⟩,Z979,Z1796,(R u48 Z2457 48)⟩,⟨⟨Z473,Z3885,Z473,Z473⟩,(R u85 Z1171 85),(R u101 Z1933 101),(R u120 Z2888 120)⟩,⟨⟨Z586,Z3987,Z586,Z586⟩,(R Z1391 u92 92),(R Z2167 u122 122),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z778,Z4090,Z778,Z778⟩,Z1571,(R u37 Z2291 37),Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 Z784 48),Z4100,(R u48 Z784 48),(R u48 Z784 48)⟩,Z1583,(R u101 Z2310 101)⟩,⟨⟨Z184,Z3668,Z184,Z184⟩,(R Z985 u81 81),Z1801,(R u114 Z2577 114)⟩,⟨⟨Z479,Z3900,Z479,Z479⟩,Z1190,(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z591,Z4006,Z591,Z591⟩,Z1397,Z2188,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z809,Z4126,Z809,Z809⟩,Z1606,Z2347⟩,⟨⟨(R Z298 u69 69),Z3759,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1040 u92 92) u116 116),Z1831,(R Z2641 u116 116)⟩,⟨⟨Z505,Z3925,Z505,Z505⟩,Z1225,(R u101 Z1999 101),(R u57 Z2929 57)⟩,⟨⟨Z619,Z4032,Z619,Z619⟩,Z1413,Z2220,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z906 u50 50),Z4166,(R Z906 u50 50),(R Z906 u50 50)⟩,(R u101 (R u65 Z1704 65) 101),(R u48 Z2388 48)⟩,⟨⟨Z366,Z3816,Z366,Z366⟩,(R u85 Z1103 85),Z1866,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z530,Z3945,Z530,Z530⟩,(R u121 Z1277 121),(R u57 Z2067 57),(R u57 Z2953 57)⟩,⟨⟨(R Z692 u30 30),Z4052,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u94 Z1533 94),(R u48 Z2236 48),(R u64 (R u48 Z3276 48) 64)⟩⟩,⟨⟨⟨Z159,Z3611,Z159,Z159⟩,Z946,Z1760,(R Z2432 u112 112)⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1143 21),(R u101 Z1898 101),(R Z2830 u56 56)⟩,⟨⟨Z551,Z3969,Z551,Z551⟩,Z1355,Z2140,(R u121 Z3029 121)⟩,⟨⟨Z748,Z4074,Z748,Z748⟩,(R u94 Z1551 94),Z2269,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z789,Z4104,Z789,Z789⟩,Z1587,Z2325⟩,⟨⟨Z188,Z3708,Z188,Z188⟩,Z995,Z1812,(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z489,Z3904,Z489,Z489⟩,(R Z1204 u56 56),Z1957,(R u57 Z2916 57)⟩,⟨⟨Z598,Z4017,Z598,Z598⟩,Z1401,Z2194,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3509,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z817,Z4132,Z817,Z817⟩,(R u94 Z1635 94),Z2365⟩,⟨⟨Z309,Z3763,Z309,Z309⟩,(R u21 Z1050 21),Z1842,(R Z2645 u116 116)⟩,⟨⟨Z513,Z3929,Z513,Z513⟩,Z1229,(R u48 Z2016 48),(R u121 Z2938 121)⟩,⟨⟨(R Z644 u5 5),Z4036,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1462 21),(R u48 Z2224 48),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,(R Z1735 u50 50),Z2399⟩,⟨⟨Z400,Z3825,Z400,Z400⟩,(R u85 Z1109 85),(R Z1870 u116 116),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z534,Z3949,Z534,Z534⟩,Z1296,(R u57 Z2080 57),(R u57 Z3001 57)⟩,⟨⟨(R u94 Z707 94),Z4058,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u94 Z1539 94),(R u48 Z2241 48),Z3317⟩⟩,⟨⟨⟨Z164,Z3615,Z164,Z164⟩,Z962,Z1772,(R u64 (R u48 Z2441 48) 64)⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,(R u85 Z1158 85),(R u37 Z1906 37),(R u120 Z2840 120)⟩,⟨⟨Z557,Z3975,Z557,Z557⟩,Z1364,Z2144,(R u121 Z3039 121)⟩,⟨⟨Z768,Z4079,Z768,Z768⟩,Z1558,(R Z2274 u112 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3467,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z794,Z4112,Z794,Z794⟩,Z1592,Z2335⟩,⟨⟨Z261,Z3715,Z261,Z261⟩,Z1015,Z1817,Z2604⟩,⟨⟨Z497,Z3916,Z497,Z497⟩,(R u120 Z1215 120),(R u37 Z1972 37),(R u57 Z2921 57)⟩,⟨⟨Z609,Z4021,Z609,Z609⟩,Z1405,Z2204,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z827 u112 112),Z4153,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1659,Z2375⟩,⟨⟨Z334,Z3773,Z334,Z334⟩,(R u85 Z1062 85),Z1849,Z2657⟩,⟨⟨Z519,Z3935,Z519,Z519⟩,(R u57 Z1245 57),(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨⟨Z651,Z4040,Z651,Z651⟩,(R u94 (R u85 Z1478 85) 94),(R u48 Z2228 48),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u114 Z928 114),Z1751,Z2424⟩,⟨⟨Z405,Z3840,Z405,Z405⟩,Z1129,(R u37 (R Z1888 u5 5) 37),(R u120 Z2794 120)⟩,⟨⟨Z542,Z3955,Z542,Z542⟩,Z1312,(R u121 Z2102 121),(R u57 Z3011 57)⟩,⟨⟨Z719,Z4064,Z719,Z719⟩,(R u94 Z1543 94),Z2252,Z3322⟩⟩,⟨⟨⟨Z175,Z3644,Z175,Z175⟩,Z970,Z1782,(R u64 (R u48 Z2451 48) 64)⟩,⟨⟨Z470,Z3880,Z470,Z470⟩,(R u85 Z1168 85),(R u37 Z1912 37),Z2850⟩,⟨⟨Z565,Z3981,Z565,Z565⟩,(R Z1388 u92 92),Z2158,Z3076⟩,⟨⟨Z775,Z4083,Z775,Z775⟩,Z1566,(R u37 Z2284 37),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z804,Z4119,Z804,Z804⟩,Z1598,(R u48 Z2342 48)⟩,⟨⟨Z286,Z3722,Z286,Z286⟩,(R Z1036 u92 92),Z1822,Z2618⟩,⟨⟨Z501,Z3920,Z501,Z501⟩,(R u120 Z1221 120),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨(R Z615 u92 92),Z4027,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1409,Z2214,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3524,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4159,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),(R u48 Z2383 48)⟩,⟨⟨(R Z348 u69 69),Z3789,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1076,Z1857,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z524,Z3940,Z524,Z524⟩,(R u121 Z1265 121),(R u120 Z2053 120),(R u57 Z2947 57)⟩,⟨⟨(R Z666 u69 69),Z4048,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u94 Z1527 94),Z2232,(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z150,Z3579,Z150,Z150⟩,Z941,(R u114 Z1755 114),Z2428⟩,⟨⟨(R u1 Z417 1),Z3861,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1133 21),(R u101 Z1892 101),(R u114 Z2798 114)⟩,⟨⟨Z546,Z3963,Z546,Z546⟩,(R (R Z1338 u92 92) u122 122),Z2117,(R u57 Z3015 57)⟩,⟨⟨Z737,Z4068,Z737,Z737⟩,(R u94 Z1547 94),Z2259,Z3328⟩⟩,⟨⟨⟨Z180,Z3656,Z180,Z180⟩,Z980,Z1797,Z2488⟩,⟨⟨Z474,Z3887,Z474,Z474⟩,Z1180,(R u101 Z1934 101),(R u120 Z2901 120)⟩,⟨⟨Z587,Z3993,Z587,Z587⟩,(R Z1392 u92 92),(R Z2168 u122 122),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z779,Z4092,Z779,Z779⟩,Z1572,(R u37 Z2294 37),Z3433⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
