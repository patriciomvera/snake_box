import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 98531217785703672605851654) (lf 1908905)) (node (node (lf 92919001325701) (lf 3539325) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 8707854109071898083468) (lf 2023651)) (node (node (lf 117108525670533) (lf 105563719991326) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 122609976533143) (lf 2072701)) (node (node (lf 33537051025429) (lf 13087801408) (lf 33537051025429) (lf 33537051025429)) (lf 9298010295745849426076) (lf 12913288357382577569822) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 40136939708425) (lf 1941613)) (node (node (lf 43433863536647) (lf 9664225296) (lf 43433863536647) (lf 43433863536647)) (lf 1450033) (lf 1712209) (lf 7852433461)) (node (node (lf 47832447000599) (lf 13422362659) (lf 47832447000599) (lf 47832447000599)) (lf 1107989974220161174) (lf 136903762043033) (lf 8523735103)) (node (node (lf 10551960982613777367054) (lf 15435874371) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115691405471) (lf 15906660549) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (lf 1044931881915941000) (lf 8560262142083443753096) (lf 13503584176538449985582)) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (lf 11879653521) (lf 5704933395) (lf 8523800679)) (node (node (lf 118209782145171) (lf 126455112319016) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026805) (lf 8255135771) (lf 3293443)) (node (node (lf 1581213) (lf 138551887888456) (lf 1581213) (lf 1581213)) (lf 565315) (lf 56631493189671) (lf 3277107))) (node (node (node (lf 22541666164743) (lf 3391859) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 1053962173398220994) (lf 958547)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 121510599237781) (lf 136905708437720)) (node (node (lf 10268893321) (lf 136351522422836) (lf 10268893321) (lf 10268893321)) (lf 106115557187741) (lf 14832804045) (lf 3522833)) (node (node (lf 11611218085) (lf 15772467302) (lf 11611218085) (lf 11611218085)) (lf 117111478853765) (lf 1908841) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3539273) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 127008023060679) (lf 16712016073)) (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 6375989319) (lf 2056403)) (node (node (lf 7822122132367603810436) (lf 116558836432926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437260579116744491030) (lf 9076770979996205891734) (lf 114852565098911132447113276)) (node (node (lf 51131384569877) (lf 126456722931776) (lf 51131384569877) (lf 51131384569877)) (lf 35738356211759) (lf 14967038111) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 12101532526851584983048) (lf 1941677)) (node (node (lf 26939175837705) (lf 117657408552976) (lf 26939175837705) (lf 26939175837705)) (lf 26941055115281) (lf 1712335) (lf 16712114357)) (node (node (lf 47832447049751) (lf 1925155) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 136903762026697) (lf 115457101795695841518534718)) (node (node (lf 10671595665) (lf 16643981379) (lf 10671595665) (lf 10671595665)) (lf 105015911309471) (lf 15637979301) (lf 3457321))) (node (node (node (lf 4765048839) (lf 3408231) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 745551) (lf 131407143362735)) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 14698586323) (lf 7986798647)) (node (node (lf 118209782145159) (lf 138549740404776) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860061) (lf 9224371956933029675162) (lf 3416479)) (node (node (lf 864778000343957648) (lf 14227955796) (lf 864778000343957648) (lf 864778000343957648)) (lf 1614019) (lf 108203214755541699262988326) (lf 3424565))) (node (node (node (lf 22541666164741) (lf 3408249) (lf 22541666164741) (lf 22541666164741)) (lf 12685025453) (lf 6241755205) (lf 1007715)) (node (node (lf 83417800140907063963435012) (lf 109961632350236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363716799950764785684) (lf 9003002018649834406036) (lf 2056315)) (node (node (lf 32437673631771) (lf 12214362166) (lf 32437673631771) (lf 32437673631771)) (lf 106115557138605) (lf 14832738461) (lf 3178773)) (node (node (lf 12148121765) (lf 16643981419) (lf 12148121765) (lf 12148121765)) (lf 13758931077) (lf 66527500509225) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 118211393151111) (lf 893035)) (node (node (lf 42333143965709) (lf 83572547584016) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 16040730831) (lf 1728691)) (node (node (lf 1237015) (lf 136350046027806) (lf 1237015) (lf 1237015)) (lf 11437512784544503480342) (lf 119311441764553) (lf 1139548161054703836)) (node (node (lf 10478164998020038557708) (lf 138551351017536) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 69823350956079) (lf 1827033) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3178845) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331929608) (lf 114912455614601) (lf 16980484301)) (node (node (lf 14026940553) (lf 138548129792016) (lf 14026940553) (lf 14026940553)) (lf 11879702697) (lf 1712333) (lf 2007253)) (node (node (lf 118207768879251) (lf 98967321215016) (lf 118207768879251) (lf 118207768879251)) (lf 8254873627) (lf 14564270233) (lf 8389599297)) (node (node (lf 1302681) (lf 1032259) (lf 1302681) (lf 1302681)) (lf 4362575921) (lf 1062977070576468132) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 1679555) (lf 130857723298000)) (node (node (lf 46730922074131) (lf 15771828248) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 8043744303020015894674) (lf 16712130743)) (node (node (lf 13745439023113) (lf 12080144436) (lf 13745439023113) (lf 13745439023113)) (lf 35738221912093) (lf 68725718556749) (lf 3383707)) (node (node (lf 811043) (lf 14228111444) (lf 811043) (lf 811043)) (lf 1613893) (lf 128108608413863) (lf 3359031))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (lf 15906218149) (lf 6241755149) (lf 679987)) (node (node (lf 117108525670547) (lf 10469859356) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 1761367) (lf 8523833435)) (node (node (lf 120409073885339) (lf 117659958689846) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472877) (lf 9298154428528259072156) (lf 3293463)) (node (node (lf 1368103) (lf 1032299) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 15638257865) (lf 3178821)))) (node (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (lf 127005875298439) (lf 8486466154191170060422) (lf 1941739)) (node (node (lf 918828892453732493) (lf 92368640737296) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040452263) (lf 16040845519) (lf 8121131093)) (node (node (lf 30238650343447) (lf 12080021539) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 16711885015) (lf 9335178535360133824700)) (node (node (lf 34636696870935) (lf 14227767363) (lf 34636696870935) (lf 34636696870935)) (lf 69823216672799) (lf 122060556402896) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 7969930299079227113608) (lf 69826438291535)) (node (node (lf 5570224147) (lf 10200834072) (lf 5570224147) (lf 5570224147)) (lf 11879686313) (lf 1712273) (lf 8523817079)) (node (node (lf 118207768879239) (lf 13087604776) (lf 118207768879239) (lf 118207768879239)) (lf 16845873339) (lf 6376104027) (lf 3195139)) (node (node (lf 12953297049) (lf 126457259802696) (lf 12953297049) (lf 12953297049)) (lf 12953575601) (lf 1892455) (lf 3457325))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (lf 128655344124076) (lf 1794255) (lf 130857454665904)) (node (node (lf 29139004497941) (lf 86871887822876) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 12544200348022960848916) (lf 2039929)) (node (node (lf 1261021641035644936) (lf 117659824472116) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570810909) (lf 14832853205) (lf 3211529)) (node (node (lf 10773096719422698307588) (lf 136353804124246) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 117111747322053) (lf 8781695141208057757862) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3342715) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488437388) (lf 14832738501) (lf 2007267)) (node (node (lf 99516071190661) (lf 10603487262) (lf 99516071190661) (lf 99516071190661)) (lf 1098981675319574676) (lf 12618104422856248672278) (lf 16980599003)) (node (node (lf 120409073868947) (lf 136351656640566) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971869) (lf 69825364418639) (lf 3490073)) (node (node (lf 30239321546759) (lf 16912466044) (lf 30239321546759) (lf 30239321546759)) (lf 56629748359175) (lf 15638257833) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 155653) (lf 155653)) (lf 88858040197222780681601030) (lf 118211393167559) (lf 16712016073)) (node (node (lf 110511187370117) (lf 3359103) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 1695823) (lf 2023635)) (node (node (lf 117110136348821) (lf 10603749406) (lf 117110136348821) (lf 117110136348821)) (lf 34638307680279) (lf 9076798002144061571270) (lf 8389615709)) (node (node (lf 51129237069845) (lf 109964048269376) (lf 51129237069845) (lf 51129237069845)) (lf 1564735) (lf 14967070935) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 57729259986953) (lf 1639370194860736556)) (node (node (lf 9961593105863934074886) (lf 13087408144) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416622121) (lf 1513254010252525584) (lf 16980582645)) (node (node (lf 47830836371475) (lf 14227767331) (lf 47830836371475) (lf 47830836371475)) (lf 1107986125593821334) (lf 14564368585) (lf 8523604031)) (node (node (lf 86441664369572064459407374) (lf 15436636262) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115691372719) (lf 15235326117) (lf 3326247))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 647245) (lf 16040911055)) (node (node (lf 12013723795) (lf 10201096216) (lf 12013723795) (lf 12013723795)) (lf 12953460881) (lf 6107619411) (lf 8523800663)) (node (node (lf 100615985488007) (lf 11275165736) (lf 100615985488007) (lf 100615985488007)) (lf 35738222026781) (lf 14967087323) (lf 3318163)) (node (node (lf 1253521) (lf 13422805064) (lf 1253521) (lf 1253521)) (lf 581699) (lf 61029808136231) (lf 3309875))) (node (node (node (lf 40133852209159) (lf 3506547) (lf 40133852209159) (lf 40133852209159)) (lf 3020201997) (lf 1679437) (lf 958515)) (node (node (lf 46731190509573) (lf 105563585773596) (lf 46731190509573) (lf 46731190509573)) (lf 33538661720085) (lf 119311307415701) (lf 1121531563521933528)) (node (node (lf 10268876937) (lf 138550545711156) (lf 10268876937) (lf 10268876937)) (lf 139101174472891) (lf 16980353237) (lf 3391763)) (node (node (lf 99517145063557) (lf 136354877866086) (lf 99517145063557) (lf 99517145063557)) (lf 13490495621) (lf 66527500755017) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 118210990497927) (lf 16712016041)) (node (node (lf 7379382255801213173892) (lf 3506559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468943) (lf 5302181903) (lf 2056371)) (node (node (lf 7822230220957885309074) (lf 117658348077086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11437512784544503578662) (lf 9076798002144061472918) (lf 139105067180253)) (node (node (lf 10478020865789331144716) (lf 12885778496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 35738356211743) (lf 14966972575) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (lf 57727112224777) (lf 12101532530700077023240) (lf 16980484301)) (node (node (lf 10035389073414974177288) (lf 9664552976) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 35737416572945) (lf 14027432137) (lf 2072821)) (node (node (lf 47832446984199) (lf 16643981347) (lf 47832446984199) (lf 47832446984199)) (lf 4094124083) (lf 119311307448473) (lf 8523849849)) (node (node (lf 12953313437) (lf 16644595832) (lf 12953313437) (lf 12953313437)) (lf 105015642808479) (lf 15906414757) (lf 3506473))) (node (node (node (lf 79187223900077411688054791) (lf 3457383) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 876603) (lf 876635) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 14295916691) (lf 7986667575)) (node (node (lf 6715326495144419672198) (lf 11275321384) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738221977645) (lf 1810525) (lf 3482023)) (node (node (lf 303139) (lf 15772319828) (lf 303139) (lf 303139)) (lf 1630403) (lf 108203214782563847118569510) (lf 3473717))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 15906250925) (lf 7315497029) (lf 1007667)) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (lf 11363716796102272647188) (lf 9002984002601856041108) (lf 8523849851)) (node (node (lf 50029859676187) (lf 13087719478) (lf 50029859676187) (lf 50029859676187)) (lf 106115557138589) (lf 16980353181) (lf 3211543)) (node (node (lf 11611185285) (lf 16644923512) (lf 11611185285) (lf 11611185285)) (lf 14295801989) (lf 1621353597059530792) (lf 3506497)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 127008023044231) (lf 909419)) (node (node (lf 9887797121270329483268) (lf 85771570872336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 14966972615) (lf 9224480056518695862450)) (node (node (lf 17044108140563) (lf 138549069316126) (lf 17044108140563) (lf 17044108140563)) (lf 93696104730988573316399126) (lf 136903762043093) (lf 1139548161054703804)) (node (node (lf 12684861589) (lf 12885934144) (lf 12684861589) (lf 12684861589)) (lf 69823350956063) (lf 1827025) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3195229) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331913224) (lf 119311039013061) (lf 16980484269)) (node (node (lf 1543675923) (lf 9664708624) (lf 1543675923) (lf 1543675923)) (lf 12953460911) (lf 1712329) (lf 2007221)) (node (node (lf 100615985504407) (lf 100066832859176) (lf 100615985504407) (lf 100615985504407)) (lf 12819341499) (lf 16711884953) (lf 211114689265728)) (node (node (lf 12953313425) (lf 1597566) (lf 12953313425) (lf 12953313425)) (lf 1441187619047702576) (lf 1099005867595432100) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 1794253) (lf 130857723297968)) (node (node (lf 46731190509587) (lf 136349643374616) (lf 46731190509587) (lf 46731190509587)) (lf 92484965266054652776169490) (lf 1744981) (lf 16577781975)) (node (node (lf 1261021641035644936) (lf 13087703092) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311901) (lf 51132995575837) (lf 3457287)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 46734412161093) (lf 131407143297191) (lf 3408183))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (lf 12684992653) (lf 14027432133) (lf 111830139851395718072385586)) (node (node (lf 117110136283283) (lf 136349911810076) (lf 117110136283283) (lf 117110136283283)) (lf 134702322458773) (lf 52232641372183) (lf 8523833403)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472861) (lf 1826911) (lf 3375385)) (node (node (lf 30239724216359) (lf 1925246) (lf 30239724216359) (lf 30239724216359)) (lf 56630151028807) (lf 15638257833) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (lf 819750800968704134) (lf 8486466157489704943750) (lf 1958123)) (node (node (lf 17043571204103) (lf 98965710602256) (lf 17043571204103) (lf 17043571204103)) (lf 12819226767) (lf 14966972559) (lf 8121131061)) (node (node (lf 47830836387863) (lf 12214255651) (lf 47830836387863) (lf 47830836387863)) (lf 135801968320663) (lf 14564384921) (lf 1139544861982818492)) (node (node (lf 34636696838159) (lf 14228676692) (lf 34636696838159) (lf 34636696838159)) (lf 69823216607263) (lf 1859683) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 69826438291503)) (node (node (lf 82814444134824463330082835) (lf 92369177608216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953460909) (lf 1728595) (lf 8121147495)) (node (node (lf 118209782161559) (lf 109962437656616) (lf 118209782161559) (lf 118209782161559)) (lf 16845889723) (lf 8255152219) (lf 3227907)) (node (node (lf 1286297) (lf 13422649416) (lf 1286297) (lf 1286297)) (lf 12953559217) (lf 57731273482279) (lf 3457327))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 1925327) (lf 129757943038128)) (node (node (lf 46731190542357) (lf 10469269532) (lf 46731190542357) (lf 46731190542357)) (lf 12550856883) (lf 12544308438262509879316) (lf 1693419988264583272)) (node (node (lf 153933305790472) (lf 126455917625396) (lf 153933305790472) (lf 153933305790472)) (lf 95509714830349899919687708) (lf 16980353243) (lf 3244301)) (node (node (lf 10773132750418740527108) (lf 138552827412566) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 13758963909) (lf 9076843046387410583718) (lf 3178813))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 15906480325) (lf 2007251)) (node (node (lf 117108257235077) (lf 92369580261406) (lf 117108257235077) (lf 117108257235077)) (lf 1098977826827436180) (lf 12618104419007622332438) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 138550679928886) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 52232641437727) (lf 3522841)) (node (lf 56628540153895) (lf 56630687948871) (lf 136904835915945) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3457353) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 127007486189767) (lf 16712016041)) (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (lf 3154436111) (lf 5436465223) (lf 2023603)) (node (node (lf 117110136283269) (lf 13087522846) (lf 117110136283269) (lf 117110136283269)) (lf 30239992635415) (lf 8191327264458147414166) (lf 8389615677)) (node (node (lf 51131384569883) (lf 116561118134336) (lf 51131384569883) (lf 51131384569883)) (lf 35738356244535) (lf 14967070879) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 57729259970569) (lf 2072813)) (node (node (lf 9961593105864873598982) (lf 109960827043856) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 26941189333009) (lf 14027448521) (lf 2040053)) (node (node (lf 47832446984211) (lf 14362001443) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220062870) (lf 16711885013) (lf 69827243532351)) (node (node (lf 8191210140077751713934) (lf 1925187) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691372703) (lf 15906709701) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 745549) (lf 16040911023)) (node (node (lf 14161207443) (lf 13087473688) (lf 14161207443) (lf 14161207443)) (lf 7084346957107568115856) (lf 5839151123) (lf 8523800631)) (node (node (lf 118208171532423) (lf 15771959336) (lf 118208171532423) (lf 118208171532423)) (lf 33539064504349) (lf 16846135515) (lf 3326211)) (node (node (lf 1581209) (lf 117661971955796) (lf 1581209) (lf 1581209)) (lf 680003) (lf 108203214782563847118798918) (lf 3375413))) (node (node (node (lf 40134925950983) (lf 3252619) (lf 40134925950983) (lf 40134925950983)) (lf 90673421238059478307602444) (lf 5436448837) (lf 974931)) (node (node (lf 46732801187861) (lf 10469531676) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 9003002018649834406084) (lf 136905708339416)) (node (node (lf 972861642219094152) (lf 12080627764) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100906021045) (lf 14832803997) (lf 3490067)) (node (node (lf 12148088997) (lf 138553901154406) (lf 12148088997) (lf 12148088997)) (lf 14295867589) (lf 66527500754985) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 127007083520135) (lf 15638012073)) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (lf 91277957943850287122137102) (lf 7449862223) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 126454441230366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437512784544503578646) (lf 9076798001593970114710) (lf 139105067049149)) (node (node (lf 10478164998020038606868) (lf 15772155968) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 69823350956087) (lf 1004422578034032798) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929636) (lf 12101532530700077006856) (lf 16980484269)) (node (node (lf 10035389090457605750796) (lf 15771762704) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11215908654132681342992) (lf 14027432137) (lf 16980549845)) (node (node (lf 84022336846697872777953286) (lf 16912449571) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8254890043) (lf 136903762026649) (lf 8523849793)) (node (node (lf 1302685) (lf 16912449603) (lf 1302685) (lf 1302685)) (lf 864796144299262110) (lf 1099008067021586628) (lf 3522857))) (node (node (node (lf 10134560903) (lf 3506535) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 16040960209)) (node (node (lf 15944596496403) (lf 126454038577176) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 14698602707) (lf 16712130791)) (node (node (lf 7895918115861830975622) (lf 100067638165556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738221977629) (lf 68725718605909) (lf 3514795)) (node (node (lf 319523) (lf 136353669906516) (lf 319523) (lf 319523)) (lf 1728707) (lf 131407277777095) (lf 3506485))) (node (node (node (lf 40134925950981) (lf 3473785) (lf 40134925950981) (lf 40134925950981)) (lf 12684992677) (lf 5167947789) (lf 811091)) (node (node (lf 117108257235091) (lf 117658213859356) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025196665124454420) (lf 9003002017000365523092) (lf 8389615707)) (node (node (lf 10404369013426366930962) (lf 109963377180726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139101174472885) (lf 139103053717661) (lf 3227927)) (node (node (lf 12148056197) (lf 16912449643) (lf 12148056197) (lf 12148056197)) (lf 7822338331541218279556) (lf 1908967) (lf 3522881)))) (node (node (node (node (lf 106662426886276) (lf 3342667) (lf 106662426886276) (lf 106662426886276)) (lf 100617059360903) (lf 7896134315035445444742) (lf 876643)) (node (node (lf 112711552966797) (lf 86871082516496) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 16040714439) (lf 2007157)) (node (node (lf 30238247673875) (lf 10604232734) (lf 30238247673875) (lf 30238247673875)) (lf 105015642841255) (lf 119311441764505) (lf 1139548161054572732)) (node (node (lf 12684861581) (lf 13422362691) (lf 12684861581) (lf 12684861581)) (lf 69823216705591) (lf 1810649) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 97318121808009) (lf 114912455598217) (lf 139104127393965)) (node (node (lf 3422724115) (lf 85772107743256) (lf 3422724115) (lf 3422724115)) (lf 11879702673) (lf 14027399313) (lf 16443416757)) (node (node (lf 118208171548823) (lf 105564391079976) (lf 118208171548823) (lf 118208171548823)) (lf 12685107379) (lf 136903761928345) (lf 3162371)) (node (node (lf 1302673) (lf 116561655005256) (lf 1302673) (lf 1302673)) (lf 106115691421873) (lf 1099008066618687652) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 1925325) (lf 1071986469257216176)) (node (node (lf 46732801122323) (lf 138548666662936) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 51132995510293) (lf 16577781943)) (node (node (lf 1261021641035644936) (lf 109963242962996) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33538661785629) (lf 68725718556701) (lf 3490055)) (node (node (lf 29140078370853) (lf 14362173526) (lf 29140078370853) (lf 29140078370853)) (lf 46734143692805) (lf 9076870068535266394310) (lf 3473719))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 14832771277) (lf 2023669)) (node (node (lf 99516339658901) (lf 138548935098396) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 12618104422856248672326) (lf 8255135803)) (node (node (lf 120407194820755) (lf 12214689846) (lf 120407194820755) (lf 120407194820755)) (lf 103915996946589) (lf 69825364451415) (lf 3408153)) (node (node (lf 25841275035655) (lf 138555109113976) (lf 25841275035655) (lf 25841275035655)) (lf 56630687899719) (lf 16712016103) (lf 3260741)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (lf 1035923583082487942) (lf 1646665) (lf 1925347)) (node (node (lf 25840603766799) (lf 100065222246416) (lf 25840603766799) (lf 25840603766799)) (lf 16040583343) (lf 16040714383) (lf 8389566549)) (node (node (lf 30238247673863) (lf 12885426211) (lf 30238247673863) (lf 30238247673863)) (lf 855784546461073558) (lf 136903762043081) (lf 8523833439)) (node (node (lf 10551960982613777399830) (lf 14362001475) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 96114251522628260181950494) (lf 13060772241828601151522) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3342687) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044928033423917192) (lf 8560262138234951729288) (lf 13503584176538450182222)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 5839167571) (lf 8121147479)) (node (node (lf 100615985488019) (lf 116559507521576) (lf 100615985488019) (lf 100615985488019)) (lf 9224227824150620029082) (lf 6376087635) (lf 3252619)) (node (node (lf 12953297041) (lf 15772221512) (lf 12953297041) (lf 12953297041)) (lf 106115624304816) (lf 57731273252903) (lf 3522863))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 1794243) (lf 974965)) (node (node (lf 29138736029701) (lf 92369446043676) (lf 29138736029701) (lf 29138736029701)) (lf 12282388627) (lf 12544308434414017740820) (lf 1121531563521933528)) (node (node (lf 153933305774088) (lf 12080472116) (lf 153933305774088) (lf 153933305774088)) (lf 95509714830349899919622172) (lf 139103053766869) (lf 3211535)) (node (node (lf 99517413531813) (lf 14362329174) (lf 99517413531813) (lf 99517413531813)) (lf 112713432342661) (lf 9076870068535266164902) (lf 3326269))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 13758931085) (lf 2007219)) (node (node (lf 117110136316053) (lf 98966650126366) (lf 117110136316053) (lf 117110136316053)) (lf 9002857884217955877012) (lf 12618104422856248573974) (lf 16846119099)) (node (node (lf 981886983952629915) (lf 12214845494) (lf 981886983952629915) (lf 981886983952629915)) (lf 7084401006900703232156) (lf 69825364418591) (lf 3244315)) (node (lf 56627600613383) (lf 47834057990151) (lf 2040041) (lf 3293511))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 113812943986823) (lf 15638012073)) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (lf 4228243471) (lf 6376005711) (lf 2056419)) (node (node (lf 6641530511650192507012) (lf 109961766567966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638307581975) (lf 9076798002144061571222) (lf 8389369917)) (node (node (lf 51129237020685) (lf 117660629778496) (lf 51129237020685) (lf 51129237020685)) (lf 35738356244511) (lf 14967038159) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (lf 57727112241161) (lf 12101424440460528091144) (lf 1941709)) (node (node (lf 783713206245908614) (lf 116557896908816) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416605737) (lf 14027448521) (lf 16712114389)) (node (node (lf 47830836371463) (lf 15435874339) (lf 47830836371463) (lf 47830836371463)) (lf 9076653868811560468630) (lf 14564368537) (lf 69826438225983)) (node (node (lf 10671595673) (lf 1597547) (lf 10671595673) (lf 10671595673)) (lf 106115691307167) (lf 15906709669) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (lf 876589) (lf 876621) (lf 16040714415)) (node (node (lf 14161240211) (lf 109961363914776) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 14430150867) (lf 7986798679)) (node (node (lf 118209782210711) (lf 136350717116456) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860085) (lf 14698569883) (lf 3350935)) (node (node (lf 1581201) (lf 126458065109076) (lf 1581201) (lf 1581201)) (lf 811075) (lf 108203214782563847118798886) (lf 3391797))) (node (node (node (lf 13745036271621) (lf 3375481) (lf 13745036271621) (lf 13745036271621)) (lf 11879686309) (lf 6241787981) (lf 974899)) (node (node (lf 46732801122309) (lf 13087506460) (lf 46732801122309) (lf 46732801122309)) (lf 11363716799950764785700) (lf 8117540287063797563540) (lf 136905574121688)) (node (node (lf 17044376608787) (lf 105565330604086) (lf 17044376608787) (lf 17044376608787)) (lf 139100906021021) (lf 16980353229) (lf 3522835)) (node (node (lf 11342749829) (lf 15436071014) (lf 11342749829) (lf 11342749829)) (lf 117111747289221) (lf 57731273269289) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 127008023109831) (lf 136904835670185)) (node (node (lf 24740957921293) (lf 3342721) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 14027448519) (lf 1859763)) (node (node (lf 7822230220957885309060) (lf 10604077086) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437512780695877238806) (lf 14564384981) (lf 139104127525053)) (node (node (lf 10478164998020038606860) (lf 136352327729216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 35738356146207) (lf 1827037) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (lf 10920940888539839889416) (lf 114912455614661) (lf 15906480301)) (node (node (lf 11879456905) (lf 136349106503696) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 114912724066449) (lf 16980549813)) (node (node (lf 100615582834835) (lf 1032227) (lf 100615582834835) (lf 100615582834835)) (lf 3959840795) (lf 16711885001) (lf 8523817025)) (node (node (lf 12953313433) (lf 16913031292) (lf 12953313433) (lf 12953313433)) (lf 1581121) (lf 1099008067021586596) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3539303) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 1695949) (lf 16040960177)) (node (node (lf 29138736029715) (lf 10201423896) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 14430134419) (lf 16712130775)) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (lf 68723839311925) (lf 51133398294557) (lf 3547567)) (node (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (lf 1859779) (lf 131407277777063) (lf 3522869))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 7315628109) (lf 811059)) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (lf 11363716799950764670996) (lf 9003002018649834291348) (lf 8389615675)) (node (node (lf 10404369013426501148690) (lf 116560447045686) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557073053) (lf 139103053652125) (lf 3277079)) (node (node (lf 810742502202318980) (lf 16913358972) (lf 810742502202318980) (lf 810742502202318980)) (lf 1630279) (lf 16712016103) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 8486430125394151096454) (lf 1007723)) (node (node (lf 774704907479523460) (lf 9663963152) (lf 774704907479523460) (lf 774704907479523460)) (lf 11745419407) (lf 13893165199) (lf 8389599349)) (node (node (lf 47830433718291) (lf 11274616867) (lf 47830433718291) (lf 47830433718291)) (lf 105015642841239) (lf 14564384969) (lf 1139548160517701820)) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (lf 69823216672815) (lf 1810641) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3342685) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 8560262142083443769540) (lf 1957999)) (node (node (lf 3422740499) (lf 86871619387416) (lf 3422740499) (lf 3422740499)) (lf 106114751766697) (lf 14027399313) (lf 2023543)) (node (node (lf 100615582834823) (lf 11274838056) (lf 100615582834823) (lf 100615582834823)) (lf 12685107355) (lf 1794139) (lf 3187075)) (node (node (lf 1581215) (lf 117661166649416) (lf 1581215) (lf 1581215)) (lf 12953575613) (lf 1099008067021340836) (lf 3326251))) (node (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 1695939) (lf 130857723101360)) (node (node (lf 15944596496389) (lf 10201579544) (lf 15944596496389) (lf 15944596496389)) (lf 12550840499) (lf 12544308438262509879364) (lf 16577650871)) (node (node (lf 153933305790484) (lf 116560312827956) (lf 153933305790484) (lf 153933305790484)) (lf 68723570810925) (lf 12839492372788972978204) (lf 3178761)) (node (node (lf 29139809902597) (lf 15772336214) (lf 29139809902597) (lf 29139809902597)) (lf 11953832472922519257092) (lf 9076870068535266394278) (lf 3506487))) (node (node (node (lf 79791760533807327459983364) (lf 3309947) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218125) (lf 15906513101) (lf 2056437)) (node (node (lf 117108525703317) (lf 10470015004) (lf 117108525703317) (lf 117108525703317)) (lf 1098981675319574692) (lf 12617996332616565440534) (lf 114248139091603012690067514)) (node (node (lf 120409073901723) (lf 15772074038) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 52232909938719) (lf 3473689)) (node (node (lf 56628003282983) (lf 16644030584) (lf 56628003282983) (lf 56628003282983)) (lf 47833655336967) (lf 15638257865) (lf 3293509)))) (node (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (lf 1035927981531652230) (lf 44535120453701) (lf 2056427)) (node (node (lf 43432789811215) (lf 105562780467216) (lf 43432789811215) (lf 43432789811215)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 8389566517)) (node (node (lf 47830433718279) (lf 1597475) (lf 47830433718279) (lf 47830433718279)) (lf 1107989974220161190) (lf 119311441666201) (lf 8523735135)) (node (node (lf 10551960982613777399822) (lf 14362894422) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 106115691405495) (lf 1892579) (lf 3260711))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957384) (lf 8560262142083443769480) (lf 13503516619794991923246)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 12953460905) (lf 6107603027) (lf 8121147447)) (node (node (lf 118208171532435) (lf 117659019165736) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 8255168603) (lf 3260675)) (node (node (lf 1286289) (lf 136352864600136) (lf 1286289) (lf 1286289)) (lf 1597507) (lf 61029808365607) (lf 3178801))) (node (node (node (lf 13745036271623) (lf 3359091) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 1925339) (lf 958563)) (node (node (lf 46730922074117) (lf 98966515908636) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 12544308438262509764628) (lf 136905708437736)) (node (node (lf 10268893333) (lf 15772057652) (lf 10268893333) (lf 10268893333)) (lf 106115557187765) (lf 139103053766813) (lf 3326223)) (node (node (lf 95119098552453) (lf 15435915366) (lf 95119098552453) (lf 95119098552453)) (lf 14295834821) (lf 9076870067985174806694) (lf 3211583))) (node (node (node (lf 110510650499205) (lf 3441021) (lf 110510650499205) (lf 110510650499205)) (lf 4228259887) (lf 15906480269) (lf 2056439)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (lf 1098981675319459988) (lf 103367511432038389123694614) (lf 1135045110511911098)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 9298023808194401632412) (lf 69825364353055) (lf 3277083)) (node (lf 56628540203047) (lf 56630687883271) (lf 1908937) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc9237bc6170ded 0xbfa18ec31d0d0a 0xc8217ac2f50cfa 0x12f427c42ff85aa) (w 0x13f433284f6864b 0x1dcc3a8882509ef 0x19dc38b44fd82b6 0x38417447178e36)) (q (w 0x209238dc2c90d42 0x200640089fb910a 0x1f5c2e4866f061d 0x20b43a5874d1096) (w 0x179c0fd84f71056 0x1f423a5c6cb07ea 0x27fe3b989fd910a 0x28061648157061a))) (q (q (w 0x21f443d4a0381c2 0x16c433c85b690f7 0xe5c0f9830a8b63 0x1e343d981d9049a) (w 0x1cd439d87370e7a 0x175a2dbc6c5000e 0x55a502c6850d1e 0x18943884a078242)) (q (w 0x282e35686f91413 0x13e4506c9fb0ee5 0x2846038815b141f 0x284e333867109f1) (w 0x139e277867b09cd 0x1ab4388868909d1 0x2856164830c89df 0x12f426d4a178252)))) (q (q (q (w 0x220e44288829433 0x1b2c50dc12909f5 0x1a0c2854a1d897a 0x161c20185058a0a) (w 0x4141f084ea8a17 0x288606c82e8943f 0x288e3388661069a 0x258a3cfc8590f3d)) (q (w 0x18944e74a258c4a 0x28a61b68712944f 0x28ae35486af13e9 0x244a516c67f0e21) (w 0x28c64c88a2f836e 0xe861d083a704b1 0x26fa1d3c1e50479 0x231a519c5330a62))) (q (q (w 0x28d651988d30a5e 0x13a23c0c87d0f01 0x221440c4a3781fa 0x6dc4c74825904a) (w 0x1f9251dc9111473 0x18244e14a3d90fa 0x1b92520c6e7147f 0x1662372c6e70cea)) (q (w 0x209426e46e78966 0x1a64522c4f51487 0x217c3394a47897a 0x183c372485f8ea2) (w 0x292e0d889109493 0x24023e4c86b0f91 0x293e0e28a4d8362 0x2946425885d1055))))) (q (q (q (q (w 0x206a529c9fd0f89 0x18144c74a5590fa 0x180c4694a57926a 0x181c4c14a59918e) (w 0x18942d64a5b926a 0x297e30385ac94bb 0x1f1a530c4090bb5 0xb9451ec3b3147a)) (q (w 0x1504198816e94c7 0x150636b83208663 0x29963a487c705d5 0x2072533c6a30dc1) (w 0x1624283481d90d6 0xf661ec84e494d3 0x270a535c5311305 0x1ad451b4a6d8a62))) (q (q (w 0x29c6205850494df 0x238a523c6bd148d 0x4b20d3c1af034e 0x27f43f14a738ed6) (w 0x1f9c3e482ee94eb 0x1f9e53183b30cc6 0x962531c6090dc9 0xa1418542b7856e)) (q (w 0xb241754285850e 0xbbc33182e4850f 0xbbe36789dc85cb 0x29de35486a312c5) (w 0x1dc253cc6250e2d 0x1d343c147438e86 0x1a8c35689cc8e9b 0x1e0e0f282408ee3)))) (q (q (q (w 0x11343da883b1025 0x1b3c3704a7b849a 0x29fe107832294fb 0xbe2540c6d10dc1) (w 0x2a160798a8385b2 0x1abc543c36d0e29 0x136433084de9513 0x9343a387b689b3)) (q (w 0x1ede33d850889bf 0x2a2e3e3887d10d1 0xc72546c4c709d1 0x1b0c4fb4a8f841e) (w 0x2a4e37d82589523 0x13a23b6c8650ed9 0x96254ac56d0d5a 0x21f43e34a9784ce))) (q (q (w 0x26ae4d580149533 0x15bc54dc62b0e2d 0x2a7e41f87cc953b 0x13741758aa19042) (w 0x2a9635082c91547 0xbe2553c2dd0029 0x82418e4aa986f2 0x208641f88209557)) (q (w 0x21a2556c1c5129d 0x160c5384aaf94aa 0x2ace2c485049563 0x1942423c885108d) (w 0x1a441914ab58c4a 0x159c2cc4ab78d06 0x2aee31286529573 0x93255ec67109b9)))))) (q (q (q (q (q (w 0x125432547b58f6a 0x10345538322957f 0x1c42553c2110daa 0x15ac45a4ac18cfa) (w 0x18b415c865a9587 0x2b1e33f8714958b 0x1f1c18687490fa5 0x1afc34d82870592)) (q (w 0x241648280148e93 0x2aa2564c6d70645 0x52554c2d50d5e 0x8fa565c137025e) (w 0x25f2566c60d057e 0x21fa565c9b31596 0xf7c27547c98f92 0x2b461c6830a959f))) (q (q (w 0x16ca569c6a50dc5 0x1bf43494ad587be 0x2b6633882e895af 0x20a256dc5290db9) (w 0x2242414c88910d6 0x219439d486b80e6 0x2b7600387b31113 0x96256fc3d10b59)) (q (w 0x203a570c36506ee 0x222622680071112 0x1b7a571c2c905cd 0x21f44014ae58d4e) (w 0x18c42d6481b9036 0x2ba6164830a95cf 0xdec12c4aeb8d8a 0x1d1c3a24aed86ce)))) (q (q (q (w 0x1d1e16c80c88e8b 0xea4577c26d04b1 0xb5417f82fb05f2 0x2bce16d869295e3) (w 0x20b256fcadf09ad 0x2bde3eb8af5907e 0x2be639b87f107ad 0x2a0a57dc44d1016)) (q (w 0xb6c12c40ef81de 0x2bae1c68aea9507 0x1b7a57ec1d30b65 0x1a942e88aff8d9a) (w 0x2c0e35186de9603 0x13d2582c6270b59 0x1942583c4bd0d96 0x1b7a584c65904d6))) (q (q (w 0x2bdc27b4b0b8d4a 0x285e3658a16961b 0x201a587caf7061d 0x1d3c3bd4807907e) (w 0x237a588c15d0ef7 0x1aa436f4b1381b6 0x207640e887e962b 0x1cee39e873b000d)) (q (w 0xef239ec6a50b59 0x136a43fc295051e 0x2b5a58bc2eb0ce2 0x21543114ad7899a) (w 0x2c66226880b0e6e 0x2a0e10b8a830641 0x1eb258dc2d505ed 0x1d3c3ec47ad8e9e))))) (q (q (q (q (w 0x2c7610682588fb3 0x1f3a58fc0e1050d 0x2b74126474f8e9e 0x2b760f48b1a8f9f) (w 0xc2a3d9c7b30499 0x203c2264b218cde 0x2c8e1af8258901f 0x1dd2592c6250b5d)) (q (w 0x23a23e3c7c710fa 0x9b417c4b2781b6 0x1a8407082ea9653 0x2b463628ad09657) (w 0x1b1408c83991405 0x201642e8804965b 0x3845894b2f8eee 0x2cc640d84dc9627))) (q (q (w 0x2262599c2c705f9 0x16ba59ac07500e2 0x4641884b378c66 0x29543ba4b398d8a) (w 0x57459ec4dd1677 0x1cdc39a8006967f 0x2ce61cc8b388e6f 0x1ddc3d4c85d0f51)) (q (w 0x1c57c87349683 0x281c50684fa8e6b 0x2be625e86cb0242 0x55a5a1cb0f09f5) (w 0x136a5a2c4db1676 0x73c5954b479676 0xb6c19e4b498396 0x1b2c1c583109697)))) (q (q (q (w 0xc443338308969b 0xc4608d88fe8613 0xc3a5a7c7c705d5 0xfac2d94b518592) (w 0x2d5633884fa96a7 0xc3a5abc0dd02b9 0xba23a8c7510fa2 0x197454fc779153e)) (q (w 0x2d6e1f584e696b3 0x13925aec3df0881 0x22143d24b5f87be 0x15b427447d18fa2) (w 0x2d0e3658b4296c3 0x13ea5b1c4c70a0d 0x2bdc27d4b658222 0xc4e365831316cf))) (q (q (w 0xbea591c3691645 0x294c1744b6983da 0x2db629786e496d7 0x6925b7c4c709d5) (w 0x5ce1d4813d02e6 0x2dc61cc81290625 0x8c25b9cb4102b9 0x14bc5314b7580ea)) (q (w 0x1714334872896ef 0x2dee2fe86de96f3 0x17f458a4b7d8da2 0x15f427b4b7f8da2) (w 0x1a945be4b8187ea 0x2e1606d88e09707 0x36c5c3c5551431 0x1c4c2d382f69713))))))) (q (q (q (q (q (q (w 0x1b94370867f0d0a 0x146453e4b8b8d52 0x1a2c13382f694fb 0x5525c6c26b0e26) (w 0x155426d4b8f941a 0x5a40b58a7a9723 0x2e560f482589727 0x20a619288290e51)) (q (w 0x2e5e35385250dc1 0x1b345ccc5f50dbd 0x93c12883ac9737 0x17bc2cf85da84a3) (w 0x240a64b9d8d9a 0x206c216414d8016 0x2e7e3548a7c9037 0x140a5d0c5870a05))) (q (q (w 0x14225d1c4cd0b06 0x2e9636b8141099e 0x196a5d3c1411355 0x14222e7c6570b9e) (w 0x136a5d4c50d0b22 0x22925d5c325104a 0x2e22452c07500de 0x27bc5914b898d3a)) (q (w 0xdbc12c4bad86da 0x2d1c0aa436186c2 0x15c02c832286df 0x2f401b89aa968f) (w 0x2ebe16a82f91636 0x2ec631c863b14f5 0x11025d9c66d0b91 0x1a943704bb58966)))) (q (q (q (w 0x10a25dcc52f176f 0x167c2eb48019002 0x2d1c14a821c9777 0x4ec28483230642) (w 0x286441284fa977b 0x209625e86c707ea 0x14cc5dfc5fd0dc9 0x20fc42685c89783)) (q (w 0x13ec189882d0cde 0x2074384482d8d8e 0x212e42e884a903b 0x59c04d809d0f9d) (w 0x2760ce81a102d2 0x23325e1c5a909d5 0x15f44894bc59782 0xc8a5e3c9db13f2))) (q (q (w 0x2f2609d85090ba2 0xbe25e5c5ef0dc9 0x152c06587150d16 0x2e625e6c4d709ba) (w 0x1a945cd4bcf8d52 0x2f4e10b831e97a3 0x235a5d9cbb309f5 0x27ec4334bd58e56)) (q (w 0x12cc2ff865897af 0x2f6e39588d497b3 0x2d8a5eec5950a0d 0xb417a4bdf8a1e) (w 0x2f417f4be18056 0x2f6c46b4be38daa 0x2abe55784da97cb 0x26e25f3c72b13e5))))) (q (q (q (q (w 0x273a5f4c5e90bca 0x1c4a5f5c6970d32 0x12f44e94bed8c4a 0x1cac4e74bef938e) (w 0x2fce2f6865297e3 0x2fd64bd872b12f9 0x176a54bc291152d 0x3f42754bf780a2)) (q (w 0x19e434782f697f3 0x19e434782fa97f7 0x1d163a2800697fb 0x6340c8808f1725) (w 0x2ffe10c8322811f 0x20b25b4c6b316d1 0xccc1d64c0187ea 0x300e396898e875b))) (q (q (w 0x672602c72d13ed 0xa6418f4c078306 0xbfc14a83229813 0x1bec12c829585aa) (w 0x1b545e94c0b8cfe 0x303636a82fe97a7 0xeb617f82950759 0xbea607c72b1321)) (q (w 0x2cc42144b299652 0x304607c8b689663 0xc723f6c7ef0fd9 0x2bc41d64c13851e) (w 0xeb616a82f9052a 0x10fa578cc0313ed 0x2e1a601c4b30bee 0x158c2744b878d2e)))) (q (q (q (w 0xdc41b18258982b 0x30663958962982f 0x2e4635080e51721 0x306e12782550701) (w 0x2eaa60ec59f0ba9 0xacc60b4bab897a 0x30861fa84f4983f 0x2eda611c3a50639)) (q (w 0x1e2a5dbc5330da2 0x1a9453e478b8fde 0x2a4635e8a90984b 0xbea601c40d1805) (w 0x139c27786910b56 0x3f42938563146e 0x309e34385b4946f 0x187c37f4c298e22))) (q (q (w 0x192e30d864a8dff 0x105a20dc3cb0835 0xf2c20a44178796 0x13461e684d0882b) (w 0x142a1f6c3c907d9 0xf2c20c450b8a2e 0x2afe30d8abe8833 0x188a615c6d11629)) (q (w 0x73410146238c22 0x81e0e682068407 0xb4a102c1cd0409 0xf041eb42d3839e) (w 0x10061e1840087af 0x18f2320c6130c81 0x184c31f463d8c26 0x167630a859c8c7f)))))) (q (q (q (q (q (w 0x76a0ecc1cb03b1 0x1a6c14341db8396 0x2c7e3508b1e850f 0x2cda56ac6b115a9) (w 0x1ac45a94b378d56 0x2fe635a8bf896a7 0x2d325c0c11b1701 0x1aac6144b4d8252)) (q (w 0x2e361bb8b8c9853 0x2a9a541c6d51505 0x1b4c5e44aa78796 0x2de63608b789793) (w 0x2f325d8c6131761 0x72c2db4bcd8d5e 0x1d063a080068b6f 0x1a39cc739000d))) (q (q (w 0x1d5402540078e7e 0x12e3a9804a8e7f 0x2ea3a9c7630175 0x1d9c05d47558eca) (w 0x1d8e3d7824c8177 0x992126c7b10499 0x1eec14642658f72 0xa363de828c8ecb)) (q (w 0xb4a3b3c7c105a5 0x202c22642d38f86 0x1ec6406844c8f5f 0x11323dcc8110899) (w 0x205422647bb9026 0x1ef6422859c889b 0x16723e0c8430b39 0x2184339459d9082)))) (q (q (q (w 0x19ce43186728f87 0x1bda405c8790ded 0x22143c346f790ee 0x1d4e43e87528f0f) (w 0x12a3e1c87d0f85 0x2174132404b90ba 0x1d9642e876484cb 0x1e223bcc83f0ef1)) (q (w 0x20fc39f4789907e 0x1d5641f87548e7f 0x1d823c2c7ef0f09 0x1fbc05d47618fde) (w 0xa363f7828c8177 0x1d8a3ccc8730f31 0x21cc3d7476390e6 0x1676439859c8f5f))) (q (q (w 0x20ca3c7c8750f1d 0x21d439c47ef90ea 0x93643a824c8e73 0x1e423d8c8750f61) (w 0x21943ce479190ca 0x1fce43287f28f3b 0x1fd23c9c8590f25 0x216400347f590b2)) (q (w 0x1ee642c87b8800f 0x1ff23fbc83b0fed 0x20ec3a047fd9076 0x1eee41d87ba8e83) (w 0x1e5a3afc7e10ebd 0x1f843d147978fc2 0x1f763f087dc8f47 0x5222bc4570029))))) (q (q (q (q (w 0xf2400a43cd879a 0x1f8648f80148793 0x52406c9a70029 0xf2c00a43bf877e) (w 0xf3e1e780148797 0x52228c4510029 0x24e400a445d88ba 0x204e4cb80149023)) (q (w 0x5240ac99b0029 0x26bc00a48339302 0x20fe4d980149077 0x52420c99f0029) (w 0x268c00a484392d6 0x21664628014908b 0x5242ec9530029 0x239c00a48619146))) (q (q (w 0x4e0098460802b 0x1182006c00d08c1 0x7443de40118022 0x1ef60e887c088c3) (w 0x2e322cec1d10b39 0x2a0c18e47c18d5e 0x219636b8bbc90c7 0x21ce09b812f1065)) (q (w 0x1f3a43ac07b1805 0xba40eb82cd0596 0x17fc5ae487785ca 0x26aa43ec4b310f3) (w 0x27ac00680110026 0x12cc1f18440910b 0x4bc1e448a38bfe 0x4bc4d548c5826e)))) (q (q (q (w 0x4a418648e7826e 0x1b542ed491f8716 0xc324a9c2111273 0xae41be496b8fb2) (w 0x1c5c388865b0df6 0x260630086ab0c4a 0x16bc16b862906fd 0x1acc5fe82f505f6)) (q (w 0x285a1bfc60103ca 0x2a2c17449978732 0x79416c82fa9337 0x12cc306843e933f) (w 0x25541fa895a9347 0x13141fb873a934f 0x1eea4d7c4f909ee 0x25f24d9c57b0aee))) (q (q (w 0xbea541c3930716 0x1abc16a8b5d83c6 0x1cc439789f8971b 0x300e35e8324977b) (w 0x25b2616c4a90b31 0x285a617c9070716 0x2dae1c582c916d6 0x2222618c03705ed)) (q (w 0x1362619c4c1097e 0x30de0ae8c359676 0x2a6452a8abd05d1 0x1c541358a92957b) (w 0x144c370426b8e2e 0x1f3a549c6cf0d4e 0x1cea0fec1f703fa 0x1a242844c39822a)))))))) (q (q (q (q (q (q (q (w 0x30f606b815c9877 0x45461fc2d10619 0x51c1d28320822b 0x25e448886d705aa) (w 0x310e3d4886c9883 0x311652a80cb09b9 0x311e4be83a51229 0x44e068811302ad)) (q (w 0x136c33886650619 0x1dd43b98a5513fa 0x1c52624c11902ae 0x6a44714c4b8df6) (w 0x7ec2e441a9913e 0x440098832989b 0x7e41874c4f801a 0x34008883e98a3))) (q (q (w 0x47461c4c5393e6 0x6f40d588949873 0x315608c830c837b 0x287a538c14514e1) (w 0x5245d34a1f8d6a 0x315e0e9822e974f 0xab615687630f7d 0x1efe16783950615)) (q (w 0x2cca62cc2d505f1 0xa645704b3383a6 0x19bc2e44c5b8c36 0x5240a0883a98bb) (w 0x9fc13e830898bf 0x7340e5822e98c3 0x319602385c898c7 0x572633c36d05f9)))) (q (q (q (w 0x23d2634c06901be 0x3162635c36d06d6 0x3192636c6af06da 0x199436d4c65808a) (w 0x31c63bd887098df 0x31d636d8c7382b6 0x2c6a63bc075045d 0x1c5263cc6af06da)) (q (w 0x10242ea4c7b8d16 0x31fe25b843a98fb 0x10aa640c3430315 0xec1e44c8380ea) (w 0x321e03a815c990b 0x136a644c023045d 0xbfa05cc0d10172 0x41441d4c8b8dae))) (q (q (w 0x5745a08232991b 0x3246403886e991f 0x313a649c147064d 0xb0c4594c4f931a) (w 0x325e00983ca992b 0x1ed264cc62d04f1 0x175a64dc2a3054e 0x210264ec645042e)) (q (w 0x275c009800d0022 0x32861d183bc993f 0x328e36b8ba70a0d 0x10b2652c4bf09ad) (w 0x3162653c777100a 0x32a635a836b0206 0x2ce2655c1fb045d 0x962656c15b13fe))))) (q (q (q (q (w 0x1bec2ed85d50532 0x1c5c38a862d0d0e 0x32b608c8cac995f 0x2212658c3830779) (w 0x1c4a659c4a7095a 0x19142ee4cb58df6 0x32e63168712996f 0x8c265dc25915c2)) (q (w 0x446424cbd83ea 0x33063ec884e997f 0x330e0ad89ff0611 0x314e4f9801318a5) (w 0x31225a0cb4102b5 0xacc12c4cc581b6 0x102c64b4cc78576 0x1b246264c978806))) (q (q (w 0x332e07983ca9993 0x176c2ea82990435 0x10fc0178436999b 0x334607984ea999f) (w 0xc22618cc3105f1 0x10e2669c5050222 0x1fe03f83dd095e 0x14121eec5450dfd)) (q (w 0xf32257c40b0292 0x1dec42746ff899e 0x335e08c890a99ab 0x1b241c481ff0615) (w 0x336e104831e99b3 0x175a66ec6991755 0x105a580c5d51602 0x1b822e6c5cd092a)))) (q (q (q (w 0x298a66fc6cf0a42 0x1a9c27545298a52 0x338e2c7871499c3 0x1be4672c6ab1411) (w 0x2ffe36a8bfe99cf 0x29a2674c5330dc9 0x2fda534c51b026a 0x189c32d4bf7809e)) (q (w 0x33b609d850699d7 0x872677c6330e2d 0x33c602c82990ba6 0xf32679c5f50dc5) (w 0x180c5694cf580f6 0x141c249841699ef 0x33ee0948c0299f3 0x250649d85e31281))) (q (q (w 0x16ca67ecbfd0b65 0x13b267fc6750d02 0x1a8c5bd4d018992 0x18a40f485ae9a07) (w 0x341e09483249a0b 0x1a4438c85ab09d9 0x1c6617a82f90d16 0x3022684c59f0b5d)) (q (w 0x4145b44c09853a 0x343626385089a17 0x139a687c6c70649 0x15410e4d1187be) (w 0x17bc2cf8b009a27 0x47c3a24d158d9a 0x203c22689af022e 0x18945168b7a9a2f)))))) (q (q (q (q (q (w 0x1e444074d198d4a 0x347652885c89a37 0x2eaa68fc4c709c9 0x14743714d218d86) (w 0x3fc5b4451d8c06 0x2d7e2918b5e81ff 0x2a32691c5231a21 0x14945df4d258a1e)) (q (w 0x34a61cf8a969a4f 0x34ae18e828f0439 0x1c5a694cd291635 0x12cc32d4d2d8ac6) (w 0x2dee3528b7a9a5f 0x16621bac37515b9 0x136a698c587094a 0x13ea29ec5390a7a))) (q (q (w 0x1c44504d338242 0x128425c84271a6b 0x56a213c3c10786 0x219a69ac1bf1a6a) (w 0x167c3494d3793fa 0x139401c84e89a73 0x34f630186dc9a77 0x239261acc3502ad)) (q (w 0x17ec20b4d3f8376 0x1dec0ab4d418c1e 0xbe416c8c849a87 0x3640ab4d4585ea) (w 0x3526302823c9a8f 0x1b2c1e283c31a65 0x35360e288c29a97 0x29ba6a7caa105d1)))) (q (q (q (w 0x7044724d518a4e 0x26c26a9c4dd01b6 0x1b6a6aac9ad0e56 0x240a6abc9fb10ce) (w 0x12cc4ca4d598232 0xf141e18a1a9ab7 0x357620285d49437 0x26c26afc1e505e9)) (q (w 0x1b4c63e4d618e5e 0x358e6b0897e98fb 0x3596009800d077d 0x158c4cc4d678952) (w 0x35a634b8699135a 0xba25f6c6ab17d9 0x1acc4cf4d6b81ca 0x35b60e28d62933f))) (q (q (w 0xf041e185e90851 0x35c613881ee9adf 0x18946b9c3730e2d 0xf1c1e18c4c9aeb) (w 0x359e2588d66989b 0x30c2666c40f1999 0x1cc44bf4d778d66 0x109e2138d5a9af3)) (q (w 0x30524b5c96b105d 0x1ab45044d5b8d5a 0x31144344d7b8ac6 0x35f62fe86dc988b) (w 0x1ba442f86c51361 0x1b926bfc3c7078a 0x28340ab4d818c0a 0x141c24985089b07))))) (q (q (q (q (w 0x217c3e282e89b0b 0x2a6e2b38a9a9b0f 0x13aa6c4c2c918a9 0x31326c5c4e908f2) (w 0x337a626c6c90bce 0x1aa417c4d8d8d4a 0x359e4d28d669b1f 0x36226c8c8050851)) (q (w 0x15842734d898732 0x140c02b85069b27 0x104620885049b2b 0x1a8c6cbc6cf0dbd) (w 0x366e3678b0a9b33 0x14226cec6a314f9 0x38426e4d9f80aa 0x36861e083c50d42))) (q (q (w 0x1b7c34281e505f5 0x1a7426e80cb0c16 0x24dc35483c1078a 0x2544415884b189a) (w 0x352c4138a551b42 0x14cc46185251332 0x56a6d1c52f132a 0x1a7c1744da580e2)) (q (w 0x1ac45674da78592 0x36a62f08436959f 0x3de35680f716c1 0x1b6a5b0c4a70881) (w 0xdb46af4dab8bd2 0x36c5218d4a9b5b 0x35d26a5c3c1078a 0x1a246ca4d758ad6)))) (q (q (q (w 0xb243e14daf8cfe 0x29c62c48a709b63 0x35ba6d9c2c905d1 0x32462f486db1922) (w 0x36d625583db0871 0x36de47281c11ac5 0x26744cc86991a96 0x352e4b485170a46)) (q (w 0x34d60d68d591a69 0x26641e083c51aa5 0x189415f865a9aa7 0x17842f489371ab3) (w 0x21a46dcc4270db6 0x265440f8a55100a 0x20144338db89b77 0x2674699882b13f6))) (q (q (w 0xf0c6dd8d530a1e 0x26544b486bf078a 0x35546b0897f1a96 0x36e61b68a789a97) (w 0x1a6c6b489ad12a2 0x35844bf8d4b0d2e 0x352c6b688c29a97 0x8f402c89a29a97)) (q (w 0x3f40b183bf07da 0x18941bf80eb01f2 0x7942d785b308f6 0xdfe0e281bb0d66) (w 0x19421dfc1c51af1 0x18945708d2f0526 0x12cc1df89ad14f2 0x1cc64843bf934a))))))) (q (q (q (q (q (q (w 0x1afc34c83bf132a 0x24dc4b481c31142 0x17a40398800877f 0xf7c4ce89951436) (w 0x3f46a884e7098e 0xdfc49b83bf1332 0x6c40e189031142 0x25a435f83c10786)) (q (w 0x32c277437f9a96 0x26b43bd862502ba 0x324421486971012 0xf041e185e900ea) (w 0x132c02883cc89df 0x2d7c56a802d086e 0x2654259887d07be 0x2cf40ab44ef89de))) (q (q (w 0x2cfa400c3c1078a 0x239445080db00de 0xf041e281ad036a 0x200406d8db69013) (w 0x1a6440489030232 0x13be35f84ef1332 0x36c47281c11af1 0x1a5c4b481191002)) (q (w 0x286e0db8d789013 0x22a404c8091206 0x71c1208239009e 0x2d4c398897f057e) (w 0x26b4404899915aa 0x24dc0f285af0c4a 0x352c1bf88c309de 0x359a1bfc6b312d2)))) (q (q (q (w 0x3f468844ef8022 0x16843888d549013 0x2cf6359837f0d0e 0x2cf42208087077d) (w 0x352c53789990966 0x1b6a59ec37f0d1a 0xefc0f282fb188a 0x1a6459e89950bc6)) (q (w 0xf041e28a6f1332 0x1acc6a589690d7e 0x167c4d0868d0d1e 0x36c47243bf86fe) (w 0x1dec52a8d3509ba 0x178c36d887110d2 0x1a6435f83c1078a 0x29546a98d6294df))) (q (q (w 0x2cf634c84d310d2 0x240a59fc0cb05f5 0x20044ce81190b12 0x24dc0f28b3f15f2) (w 0x2cf436d85e50b32 0x1a6453789950966 0x268434786bf0786 0xefc461837f0b3e)) (q (w 0x29be4b48d4b0d66 0x240c43881191a85 0x26b434b8a1b0db6 0x32c2d085e30e22) (w 0x2d7c27484e5132a 0xefc4618a6f1332 0x1a1c346859f1342 0x352c4b486bf06fe))))) (q (q (q (q (w 0x70c450437f8d66 0x35bc03a80731186 0x31344268807132a 0x18044d08995126e) (w 0x25a41bf85ed0bfe 0xb6426780c886ff 0x421dfc13101d6 0x13a22d0c50b1562)) (q (w 0x21f44ca4a1b8996 0x26640ad805d00e2 0x352c4388b3d0ef6 0x1c4c37d8cc6932b) (w 0x26b4312836d0cb6 0x1b6c2f089b10e56 0x240c4508119132a 0x7140db81c71186))) (q (q (w 0x165c3598d6112fe 0x35a44b486bf134a 0x446b2437f86fe 0x26563128cb49143) (w 0x13be25489a509dd 0x1042450c9a51141 0x20c45144118272 0x102c6da85a094df)) (q (w 0x1b6a2d0c07b0272 0x132c5674ab18d32 0x2cfe2cf85b2967b 0x3840728d3f1185) (w 0x20646bf8bec988b 0xf041e28c4509ba 0x26644a8869b0592 0x1372626c96906fe)))) (q (q (q (w 0xf041e28c919a9e 0x313419f8c45196b 0x254434d89690592 0x3532622c99906fe) (w 0x1c1442f4c4d81c2 0x313426e8cb51032 0x31144d6873112fe 0x1afc1e383c1078a)) (q (w 0x254434d89690592 0x26b2622c99906fe 0x31144d8872b1416 0x166424c8658989b) (w 0x1c5c23d84ef1142 0xba436d833f0bc2 0x35fc66387c510ce 0x13940658a090df6))) (q (q (w 0xb2435f89a5182a 0x2dc265ac6ad0d36 0xedc481829f03e2 0x191c2cc858b0936) (w 0x305c27788a10566 0x1c4438a899d0c56 0x1ab465a8689098e 0x1cac39789ad12fe)) (q (w 0xb241e289a50786 0x25446a58c4d1362 0xdfe622896906fe 0x31141bf85631aa9) (w 0x126e6ca83ca86ff 0x10da277c405086d 0x1a2438848a187be 0x11cc23b8c4589ca)))))) (q (q (q (q (q (w 0x181436e4c4d8d5a 0x34461c6830c996b 0x34d61bf8bbf1351 0x2682569c60515a5) (w 0x1aa44d68da31736 0x209c52a8da112a2 0x1b2c1e183c51a66 0x230c4b48519133a)) (q (w 0x34d429289990a66 0x2cda4d0c37f1352 0x1c4c12c868704ce 0x196c1498ae1132a) (w 0x109c31285fd0ca2 0x25444d086a9134a 0x20ac52a88051b42 0x230c3658d33104e))) (q (q (w 0x1494299899d1332 0xdfc4d48d350a32 0xdfe4b483c50786 0xb9a213c6cf0a39) (w 0x1824581451d869e 0x25a61bc8a7892a3 0x194a4ccc33f17d9 0x22824d0c65b0922)) (q (w 0x228620184a70bfe 0x357a4d2c6470ca5 0x202269ac36b01ea 0x145454648098a56) (w 0xf7c68f4a8d81fa 0x34fe26685069a3f 0x16b26a1c56109c9 0x19ec34685b31ae2)))) (q (q (q (w 0x35360768b3c9a97 0x1b6a6a9cd5709f5 0xf0c6a94d5590d2 0x29726a9c6bd078a) (w 0x2df41bf4a5d8d56 0x355e6b689a90d4a 0x13926b0c6910641 0xc8a6b1c5630d5a)) (q (w 0x1ad417d4d658422 0x1b5c5b14d6781fa 0x14d43688cf696c7 0x35a635982fa99ef) (w 0x3ac17d4d6d85aa 0x34ba6b7c6b303ca 0x7ba6bcc6290572 0x7946b64d7f84de))) (q (q (w 0x368e0708a069b43 0x18945f68c1f0ca5 0x36d6509830e983f 0x4400680131029) (w 0x104c37f4db79396 0x1bfe36985050a0e 0xc3c1c280b30f9d 0xbda3e7c30b19b2)) (q (w 0xada6ddc1e505ae 0xac432942b7855e 0x36f638b8aed0c8a 0x106a6dfc6d5063d) (w 0x10dc220849500a2 0x2bce36a8af29b83 0x1c4453c86fb15dd 0xa6401d83ed08f2))))) (q (q (q (q (w 0x18942ea85ad0b5e 0x14bc572859f173a 0x17d436686a30dba 0x2bbe01d81ee8beb) (w 0x1a1c2d7873d04da 0x2e763128a790e22 0x8f26e1c37911c5 0x2b841788241051e)) (q (w 0x371e2cf89529b8b 0x1976331865d0619 0x372606a80e70e89 0x34008801310b1) (w 0x3cc3a34dcb91a2 0x12ac0084dcd8996 0x1a6c36d4dcf894a 0x1b2c509830c9ba3))) (q (q (w 0x374e4fd89fd0242 0x1c4413a833304b1 0xa411b4dd58e2a 0xac11b40298066) (w 0x1ac468f4dd7806e 0x371e2f98dc69a3f 0x7621ecc56107b1 0x1d043c8812b18a2)) (q (w 0x13ea628c7b50f66 0x1f644fd830f0092 0x3766095887110ce 0x248c57a84bd1a65) (w 0x14cc29287d71172 0x24bc4938ad107ea 0x1b2c0e781cd0d9a 0x72c0e7851c9bb7)))) (q (q (q (w 0x1f5c57a83248a3b 0x1b2c50b81291bbb 0x378630289169bbf 0x1b6a28ec69f0a39) (w 0x1f826f1c15718e2 0xb5409b812f1822 0x379e30286de9bcb 0x24826f4c6d10d52)) (q (w 0xf442d84deb8c06 0x1b1c1fa85c89bdb 0x21926f7c1d1039a 0x16a45fc48659792) (w 0x73463b4bc99ace 0x4145ae4bf98396 0x52453f4b5d8d6a 0x31de395892a94ff))) (q (q (w 0x1cc448e4d6796fe 0x359e6b3892e9be3 0x31e26f9c0db1bc5 0x359c4968df583ca) (w 0x248c2d38d2c9bef 0x71445c4df98d32 0x734117806f1bf7 0x37f60e388970396)) (q (w 0x37f43d4886d0db5 0x1ae46fb89171bf2 0x24ac1b68c79125e 0x359c49685e116fe) (w 0x37e6397892e9bef 0x38065bf8dff9256 0x24726fbcdf7123a 0x3e45c64e038e5e))))))))) (q (q (q (q (q (q (q (q (w 0x4dc09787e09c0b 0x3ac07c87e09c0f 0x1abc396892c9c13 0xccc497891d05ee) (w 0x572705c2d5073e 0x37c44964c7198e2 0xbdc1bb8b231be3 0x79470582590d66)) (q (w 0xb5417f82951252 0x8f2705cb7f1256 0x2472706c1e30056 0xbc46948e0f9bf2) (w 0x13411e823f05e6 0x24a418c8e0d0fc2 0x2f46fb8b7f1256 0x1894398892c85e7))) (q (q (w 0x2c8c6bb4d298b62 0x78c01c8d29123a 0xc7c02a82090fc2 0x24a470580bd05e6) (w 0x37dc5bf892b05aa 0x1f8402683a685e7 0x37dc05e831b1c1a 0xe8c555431b85e6)) (q (w 0x79417b8b23074f 0xbcc33a82d51252 0x2dfc4958e030636 0x24b2179cda1125e) (w 0x24ac4978c6d0e56 0x24ac4978e0316fe 0xe8c701431b96fe 0x35de1d18e0e9a53)))) (q (q (q (w 0xc7a5ddc2171775 0x30245dd4d779aee 0x380e6fb82d50daa 0x248c705c6991bc5) (w 0x32c10a87e1020a 0x380c49385e50d76 0x245c18d80bd0222 0x22e45bf892b05e6)) (q (w 0xb546bb82951bca 0x171a6bbcb7f1256 0x27ec42384f90e3e 0x378c0ab86610ee6) (w 0x44435d81d1039a 0x249c2f2831b0196 0x24bc17989171c06 0x24ac6bb86d7124a))) (q (q (w 0x34a418e471f96fe 0x24bc5bf892b0e3e 0x1741f7805a8e3f 0x1eb4423822f0b92) (w 0xc7443888670536 0x248c70387e11562 0x22e407e80eb01f2 0x7440e581cd0e3e)) (q (w 0x249c2f286bb0636 0x245c5bf892b1c06 0x31fc44b405b85e6 0x1bc49083d107de) (w 0x2fe426e85c900ba 0x1eb452a8847045e 0x2ac4438886910ce 0x72c0e68699097a))))) (q (q (q (q (w 0xa6e2f286bb03a2 0x248c08280f30fc1 0x85470488b90536 0x35dc36b892500b6) (w 0xc6c0658e03124e 0x245c6fb8b7f1256 0x2e542d7405b85e6 0x24a45708625132a)) (q (w 0x167c359805b1bee 0x2dfc49585e5124e 0x24ba14dc2f3122e 0x1c7e496831b8e56) (w 0xa6e5bf892b0536 0x24a45918ae11be1 0x16e02d8b7f1256 0x1cc45cac1c51239))) (q (q (w 0x1de4037815c97f3 0x37f40e387ab112e 0x32c497872f123a 0xa6c16a86af05f2) (w 0xbcc48b88b900b6 0x24b40e28b7f1256 0x16e700891d1ace 0x24bc3978cdf1255)) (q (w 0xa6e0e2891d0d5e 0xbce35785631519 0x249c0f286251a11 0x225e2f086af0bc6) (w 0x24ba546c1c51c1d 0x212c2e34b7f95a2 0x37bc6f54c7f8faa 0x2b4448e4d298bc2)))) (q (q (q (w 0x213c3ec8b8b06da 0x1b3449789271a52 0x73c0e68a670dca 0x16c48d829b124a) (w 0x4a40d888f894cf 0x359e69b830e9a53 0x35de0e781cd0db6 0x248c34c8de59a52)) (q (w 0x1abc2f08a37946e 0x246c14d89250d96 0x37ae533892b00b6 0x249436586af146d) (w 0x24ac02d891b0536 0x21c6e2429b94ce 0x16bc4908bfd17f6 0x1abc4948625112e))) (q (q (w 0x37ac533892b03ca 0x2b846a24a378536 0x194470485ad0c8a 0x12cc2cf88750c4a) (w 0x17a42f28921124e 0x37ac14d8a37122e 0x299c49586af1252 0x4400987e08537)) (q (w 0x1f645bf47e1801a 0x379251bcab110e2 0x16c48d86bf0bd2 0x73451b4a678d32) (w 0x225c5ca86bf039e 0x16c48d8a67122e 0x14c449085331256 0x146c49285271246)))))) (q (q (q (q (q (w 0x17a448b429b8536 0x6dc47c4897912e 0x246c35f8d770232 0x18946964a3780b6) (w 0x28dc34c892314cf 0x24741b6829b1172 0xacc6974a379bf2 0x1bec2d781e904b2)) (q (w 0x24a431287130d0e 0x37e448e836d0d5e 0x28dc44b89210bc2 0x1b942ca8a86912f) (w 0x24ac3578b150cfe 0x376c4904a37912e 0x1b9436f89250a5e 0x19fc5f64a8794fa))) (q (q (w 0x28dc543891c96ff 0x16c48d85e1146f 0x2a1e44b892b0d5e 0x1abc02d8a371235) (w 0x24aa51bc8971256 0x180e51b88970c06 0x1b2c5cac121061d 0x1e944fe8a7d124a)) (q (w 0x180c4908075045e 0x246c0e581cf039a 0xa6c45c86af00b6 0x378454388971256) (w 0xa6e44b892b146e 0x2c5434081e51649 0x2cda301c6af0c0a 0x1444567489783d2)))) (q (q (q (w 0xdb45f64a37898e 0x249c35b8bce950f 0x2f3e02d891b0d92 0x24ba6bbc47b07d9) (w 0x209c6994dc58e5a 0x1bac34e84bd0f86 0x22e4292892f1246 0x7440e78ce90dca)) (q (w 0xa6c496805b1236 0x2ddc49083f5179e 0x24943548b9b124e 0x1d46fd405b973e) (w 0x245c42787ad18c6 0x16c2f0860b1bde 0x2ddc5cd8921124e 0x16e5cf89250d52))) (q (q (w 0x24b402d8dc51239 0x12f43e1405b8536 0x213e0e881cf0d3a 0x1c7a48bc20d196d) (w 0x16e02d892b0536 0xa6e359835f1b75 0x105228fc51f0b41 0x24722d0c5d7092a)) (q (w 0xd6446d871f8372 0x2a640e5851d05ce 0x73c02d89190d3e 0x318e3688b96979f) (w 0x147602d851d1231 0x254a65bc523159d 0x70448e45a18b42 0xbac06c88db0a3a))))) (q (q (q (q (w 0x72c0e78a990d3e 0x16c48c8bcf1172 0x2f3e29286e48a3b 0x9026e2c70505cd) (w 0xf7c6e04ddb83ce 0x37bc5cd89269bc3 0x147442485291242 0x248c18d892b0d4e)) (q (w 0x73c0e68b948a53 0x246c3688ae4972b 0x14743e98923172a 0x14a42f0831b1256) (w 0x22e429686e48a3b 0x24ac29485e10a3a 0xc3a18dc9230636 0x7360e781cd1a52))) (q (q (w 0x213a28ec6051615 0x7343e98a991b8a 0x246434f81cb039e 0xc7a0e6c31b00b6) (w 0x6ec46d452985b6 0x34a63028ce8909f 0x73448d86d11615 0x24ac2fe8bf91256)) (q (w 0x1b4437141cd97f2 0x2c7c5298b948dc7 0x2e5602d89190396 0x136a5fcc6d10dbd) (w 0x1f3442f88210e06 0x22e40708b490f8a 0x1a7c18d84bd039a 0x16c48c81d1039e)))) (q (q (q (w 0x1ba4672892c839b 0x38418dc4db0a96 0x7440e7885f039a 0x12f402d89190d42) (w 0x26664cc82e69b8b 0x16c48c86a10635 0xc6c072884e8637 0x7440e7885f039a)) (q (w 0x12f402d89190d42 0x1c7a18dcdc51172 0x22e407288db1bf2 0xc6c3e28b4905d6) (w 0x246435081cb039e 0x266218dc92b00b6 0x246435081cb039e 0x1d3c42f86e900b6))) (q (q (w 0x73c18d88231032 0x12f40e6892d03a2 0x74602d89190d42 0x1c5218dc6d11bcd) (w 0x2f040e8471f8ad6 0x246a427cb951172 0x24b4351884f16fa 0x248a0e6c1d1039a)) (q (w 0x7362fe81cd179e 0x24aa0e8ca650f4d 0x213e45c81cd151a 0x24aa48dc6f10f85) (w 0x29e24ccc1cd0e5e 0x2d3c6a34a65867e 0x46c0e088db01b2 0x72c0e781b711f2))))))) (q (q (q (q (q (q (w 0x213c02d89190d36 0x266448e81cd1256 0x213e36a8bba839b 0x24aa0e6c1cd125d) (w 0x23e60e686bd0d4a 0x249c35e85ef1255 0x23e436f81cd0d8e 0x73435e892b0d6e)) (q (w 0x23e655084da839b 0x17f40e68d9b1249 0x1f8649487e09333 0x194c32d84910c95) (w 0x2d3e02e822e8923 0x37fa5bec6b9125d 0x2e560e2891d1332 0x1f825ddc03b07d9))) (q (q (w 0x194c32d864708e6 0x16b401d81ef0562 0x1be41bd8aed0b5e 0x18946728a790d0e) (w 0x15ac355805b1252 0x18ac258865a9b8b 0x18b432382589bcb 0x1f84254865b0cb2)) (q (w 0x1cbc48e8cc71bca 0x1bec4cc892b1252 0x37ae6728de78df2 0x17421284411241) (w 0xbac3e6877902ba 0x73c4cc892b0d36 0x12a40e5805b1232 0x190c60f4def87a2)))) (q (q (q (w 0x145c49085e3124e 0x248c3f084d91bde 0x152c2b385630ab6 0x3744397891d1bd6) (w 0x249449486b91bce 0x21a43e68821039a 0x236c06c82eb1532 0x1a6c5ca88b91b8a)) (q (w 0x24640e789991256 0x1f8649781cb00b6 0x131c356850f1829 0x2d24065892311b7) (w 0x24940e581cf05d6 0x2664495869b039a 0x35520e5c05b1232 0x24ac34d81cb1532))) (q (q (w 0x178402d89191332 0x26644958b7d0fc2 0x72e1b98a9c80b7 0x24b402d8a8d1171) (w 0x31da02dc9991256 0x16e497805b1332 0x1ef20e6cd571185 0xf1c23041cf878e)) (q (w 0xf1e1e3859c88c3 0x347a2cec51714e1 0x14ac6a647bd8a22 0x21f6291887c8fc3) (w 0x2c0243ac53110e9 0x1af455848b98d9a 0xdd635983749187 0x313248cc6b116bd))))) (q (q (q (q (w 0x1aac4ca491d88ea 0x248e2988a6e9243 0x2282492c6d714fd 0x1acc6dd48a18a22) (w 0x245e2fc8916924f 0x247a2aec55d1415 0x1b2c699491f8d96 0x24ae28b8d309253)) (q (w 0x3372496c6a11579 0x20040e6492f8d7a 0x26563528b9c9003 0x32ea4ccc6cb1bb1) (w 0x1b2c6da4a0b8d5e 0x29c62fc8dbc94df 0x42e085800b021d 0x43e2ec86810bb9))) (q (q (w 0x26522ecc2d91add 0x1f44d545dd8bfa 0x77463c4995928e 0x25a62b5896894ff) (w 0x40c1bc856d0e31 0x1c660098cbe8adb 0x231a4a0cbe91281 0x21a2435c8a510d6)) (q (w 0x3742546cdd1125a 0x217a4cdc69b1336 0x16c39a4abd88c2 0x2c0655082e48e6b) (w 0x1c4c2a5833f09b6 0x15ac4714b498e22 0x2df63058b0296bf 0x2f2223dc47b0e2d)))) (q (q (q (w 0x14b437086830d0a 0x27f44fd8a6e8dc3 0x2e56079899e94df 0xfd40ac8a0d1251) (w 0x360a5cec12100ea 0x2f2609088e301b6 0x152c02e83d1186d 0x12cc2cc843f086e)) (q (w 0x24a468783ef0ae6 0x2e744c1852f1792 0x24d44b488e301b6 0x259c09084bd0c06) (w 0x349c4c285fd1856 0xfbc2fa4bc99182 0x5643b989fb1252 0x1b74297898300ea))) (q (q (w 0x4845e489890d9a 0x259c351898d097a 0x238c693898501b6 0x180c49a88c112d2) (w 0x261a2fac5fd1856 0x17d62fe85f51b32 0x16bc301c4791775 0x2f263128d190b5a)) (q (w 0x1b94340852d0a6a 0x1a8c2fe85f50dbe 0x131408b84fa8beb 0xc9260ac6c707ea) (w 0x2092506c157141a 0x2c842e34c1f8242 0x3136140827f1643 0x31de35e86c713c5)))))) (q (q (q (q (q (w 0x56265dc3f50b89 0xddc38b4cbf8242 0x45c27c4cdd8c5a 0x1e4107823c9a3f) (w 0x4e4098883e9a67 0x3c004810c9a9b 0x45c1fd8888821b 0x222602d8d0f09ea)) (q (w 0x343e3d888390b01 0x355636383f509f5 0x135a665c1051995 0x1cd46abc44d0a9a) (w 0xc3a6b7c05b0e8a 0x3a26c1c12505a2 0x3a602d87370ed2 0x230a3b4c25d03b5))) (q (q (w 0x36666018bd797ae 0x36d635c86bf12f9 0x36ee35e86bf12e1 0x36ec4bc86cb13b1) (w 0x19f433a8d649b77 0x3400988609b7b 0x3a2430c8ad0022 0x371609081250256)) (q (w 0x14126ecc50f1ac5 0x2e8a6f3c04d00a2 0xc226f5c6d30812 0x13e26f7c3990252) (w 0x10026f8c11b0aee 0x1a3427647ff8ffe 0x46c0ad46798cf2 0x27602d809c9bef)))) (q (q (q (w 0x23a5c9c05b1725 0x16c5d8408f80b6 0x21de02d88769763 0x1cda0fec05b03f9) (w 0x16c003473780b6 0x1ce602d8738800f 0x1d12619c05b1865 0x16c39d474580b6)) (q (w 0x1d0602d87408e77 0x137a3dac05b0f69 0x16c3d944df80b6 0x1d8e02d87628f67) (w 0x26ba126c05b0499 0x16c53d49af80b6 0x326e02d8c9a94f7 0x30e2156c05b0559))) (q (q (w 0x16c68b4c3980b6 0x1f3e02d87ce9a2f 0x31426e4c05b1b91 0x128432d405b80b6) (w 0x17cc2eb4c518542 0x11326fcc59f0422 0x107c2e44dfb9b92 0xc8c1048258883f)) (q (w 0x37f633f868b0df6 0x37fe13882670ca9 0x1e523abc7370ead 0xc6a700c1d90e82) (w 0x2fe44be4e038d4a 0x3826351831a9c0f 0x2832707c6cd13cd 0x1132708c6cb0242))))) (q (q (q (q (w 0x19bc2e34e138e8a 0x1f64423830f1c2b 0x194a70bc87110ce 0x5042834e198c02) (w 0x196a70dc4cf0dae 0x387e2598e1d8c4a 0x11ea710c72b11aa 0x1afc36d447b88f2)) (q (w 0x8fc01682389c47 0x2b063458ac09c4b 0x241c4e18b2d1369 0x279a713c96d12aa) (w 0x266c714c6b90d76 0x38b606c88ea9c57 0x4ec5b14e2f81c2 0x1bfc20b850496c7))) (q (q (w 0x15e41f884f49c63 0x37242304e338d72 0x29ca71ac3f507ee 0x46c5064a738e72) (w 0x93c12a837c9c6f 0x84c20985da84ab 0x2cc0744e398da6 0x26613b80989c77)) (q (w 0x9de350834d1ad5 0x34c71ec3d31c25 0x1a5c5c384d701c6 0x38fe1fb83f1097a) (w 0x10e26b2c6d51ac9 0x39061f084e70056 0x390e35a810509d9 0xb2436581210619)))) (q (q (q (w 0x15f408d84f89c8b 0x186c68a4e478d86 0x1d3c52a8b169a2b 0x2512724c87110d2) (w 0x12cc3284e4b857e 0x16ba726c6190c36 0x1154727c5ad1776 0x392a728c61d0c32)) (q (w 0x1b546fc4e538bd2 0x395602884149bf3 0x1c4a72bc13b0645 0x396630c861f0d5e) (w 0x310e36d8c430461 0x392a72dc1fb15d1 0x4641844e4b8bca 0x7ec6614e5d83f6))) (q (q (w 0x10cc2928e509cbf 0x17f432886e50e7a 0x187430c861b0d4a 0x1eac403842c8867) (w 0xa844de80730466 0x117c22d82c310c2 0x74c2d683d108aa 0x1944250861d0b5e)) (q (w 0x2514726861b0c32 0x27bc514895e8f57 0x186430f86970d36 0x4ec0ad8dca8c3f) (w 0x10a408883f5193e 0x16d44bb83d1063a 0x8c40e981f103f6 0x1dec3d688070466)))))))) (q (q (q (q (q (q (q (w 0x115436d887110de 0x187430c845f08b6 0x26f430f80730d76 0xee415087ab0bfe) (w 0x116c1618861128a 0x27ac725845508be 0x2bbc2d747ab8866 0x28a6070815892ef)) (q (w 0x1eac3558be713dd 0x135a3d5c43313d6 0x7ec1184be794aa 0xc7c68983209c97) (w 0x39863bc8d469a27 0xafc3d54e638f9a 0x27bc5d68e588f57 0x1a5430f425784ae))) (q (q (w 0x7c41f7810e8c3f 0x27be0908a6e8d2b 0x1ffa6f6c1d31bd9 0xe41f647ff8e8a) (w 0xc3c33889289cb3 0x187e30f86da9ccb 0x17847298e4d1379 0x22e2733c6bd0c3e)) (q (w 0x399c45cc9eb0bde 0x1eac4f0861d0c36 0x394c63e89bc9ccf 0x187435c861f0bc2) (w 0x116c22f8e67193e 0x1eac4f089f308aa 0x187430d88b90c36 0x10aa30fc7ab13c2)))) (q (q (q (w 0x394c03982310d2a 0x194472684a1137a 0xafc43089450bda 0xa8468a89eb0586) (w 0x117c22d84550c36 0x1eb43d589e10c32 0x187c437880710e2 0x16bc57785ac88ab)) (q (w 0x263439789f288b7 0x131c6ec445f88aa 0x1ab42638d3a8c3f 0x2adc28346958ac6) (w 0x22e639789ea8f57 0x117c4f586a51ca1 0x117c4f585250a5e 0x117e22f89eb0dca))) (q (q (w 0x251616582cd03f9 0x2eca3abc75700ed 0x117a55bc3ff0256 0x3174185445f8bfa) (w 0x327e3ec88471767 0x11544c6845f1171 0x1d4119445593e6 0x3456397898c88bf)) (q (w 0x105a6cfc0591b3d 0x74c11c4dd980b2 0x39464fd8d549c9b 0x24b2729c1d305c9) (w 0x186c5f94e6781c2 0x38625f9c4550c32 0x386622a86190c36 0x95a61ccc390f65))))) (q (q (q (q (w 0x10cc4f589f30e56 0x39a601b81ee84af 0x143c26385b509d6 0x187430c82530d62) (w 0x187619f82e884a7 0x94c4e580e102b9 0xfd41e889d71c32 0x1dec403842b085a)) (q (w 0x257c6e8887110de 0x26f4456807104ae 0x2fcc4f084b30972 0x194c32b85e10942) (w 0x1ae422a86190c36 0x27ac468898d13e6 0x1d8c42a42538866 0x11560fe85c884af))) (q (q (w 0x22e2250c5790899 0x94e12989f30866 0x10b230cc0e11519 0x7e439d461b80ea) (w 0x47c3a248558f66 0x15c20a48ad822e 0x10c0208e649173 0x1243a240418242)) (q (w 0x10cc68a89ea91a3 0x257e2b58d728867 0x2d6a129c1c504a5 0x94c21941018202) (w 0x10ce04389a284a7 0x171a129c25313e5 0x4ac39d498d8cd2 0x18408f81589347)))) (q (q (q (w 0x272e0248230937b 0x38ea4ebc4010086 0x1af46cc84f5008e 0x230c43389fb097a) (w 0x46c6f149e1839a 0x135a4f9c6bd13d7 0x14e46524a8d8e6a 0x2d6e3fc844d07ae)) (q (w 0x185c125876710bd 0x1fe41eb8d568497 0x2fce29d885e8ecf 0x32963dc88350aad) (w 0x22b429e88370aad 0x219c4fd84fb09ea 0x136c26e84690782 0x34564348a55097a))) (q (q (w 0x155a6abc4b30875 0x1844e54d738892 0x272e456874509f6 0x370a125c6150495) (w 0x6ac47a4dc386da 0x25f270cc9911226 0x264c62389e7181a 0x8cc13e82069ccb)) (q (w 0xdc0844e6b845e 0x2402736cc6d18f2 0x1eba737c8e3035a 0x155c68a88310912) (w 0x136c26e84690a7a 0x34564348a55097a 0x3992738c5791325 0x15e42bd84fb0222)))))) (q (q (q (q (q (w 0x1241174e658912 0x47c03084fb1ce7 0x76c12282d29ceb 0x14ec735885f1cef) (w 0xfc468b879b0f2a 0x1ce43a0846100ea 0x45c09088ad0e6a 0x27ec27a83c3023e)) (q (w 0x17fc70e4d1788d2 0x39e64b488f69c3b 0xf0c1fa8c690e69 0x1c1258d169cf7) (w 0xf0c08f81170242 0x39ea68bc9fb09ea 0x31a468b4e7b88d2 0x1a6426d84dd1cf6))) (q (q (w 0x21c43d6877b05be 0x1af427a886914aa 0x230c43389fb097a 0x345e6cc811f022e) (w 0x81a73dc54b14f1 0x1da40ed82310486 0xe741d94e7d9cd6 0x76c122824304c2)) (q (w 0x1cc44fc439d8ed2 0x1cbc740ce791cff 0x46c68b80db1cde 0xdb473d4e839b32) (w 0x25ec61189129d0b 0x3a1e3d18e6a9847 0x3a266368d7511c1 0x6f2745c1d305e9)))) (q (q (q (w 0x8cc13e80a50156 0x23dc1b58e8b045e 0x135c232846d0e56 0x3a2470c8d6f0aa2) (w 0x92c73e83f507f6 0x1c3ae879b0f2a 0x37c0a887390e82 0xebc68b80cb01b6)) (q (w 0x47c08d83c31d06 0x366427a8121022e 0xb7c25e86bd0d32 0x295443887610f5a) (w 0x230c43389fb10d2 0x320c243844c8157 0x22b400387350496 0x13cc08b81210782))) (q (q (w 0xb7c35e8c691a2f 0x14f4437880710ce 0x21c43bd89bd0156 0x1a6426d84dd08d2) (w 0x230c4348a55097a 0x35be35e86991bc6 0x15e4741c7311325 0x21a452a8b5b0aae)) (q (w 0x1cdc418874501b6 0x12f443380070496 0x37c06886990d7a 0x14e416f8121023e) (w 0x21bc40384d50852 0x3a2627981511186 0x3a2e2c0872f1cdd 0x2ac29c8e890886))))) (q (q (q (q (w 0x1ce441c811b01b6 0x47c6b780df01a2 0x8cc15584a29d13 0x15d46418e6f073a) (w 0x46c68b87350892 0x1e5440b87df09e6 0x48408f87390e82 0x46c745439d85be)) (q (w 0x111408f87391072 0x3a2426b839d0886 0x219c25e86bd0d32 0x295443887ad0fda) (w 0x230c437880710d2 0x34406f80db0156 0x23da0a8cd6f02a2 0x11342bc839d8382))) (q (q (w 0x15d41ce44a38a72 0x12f425184d71a2e 0x2382251c11f05be 0x386463688ff0356) (w 0x160439587df875e 0x54425184450886 0x1c3a288390496 0x12f435e86990e72)) (q (w 0x21a452a886705be 0x2ac461886f100e 0x34406f80db0196 0x35bc08d811f0242) (w 0x23940d6890282a3 0x35bc06d811b02a2 0x1d143b48e7482a3 0x39d2251c7971396)))) (q (q (q (w 0x92c3c9800703b6 0x39f23c9c9fb048e 0x1ce43a0879b0f2a 0x1d41fa83f7102f) (w 0x23962c0844516b6 0x240e6b780db1cdd 0x29543c9872f11c9 0x20f427d848910d2)) (q (w 0x34434c8d530946 0x1eb443389fb01be 0x1af425e88c310e2 0x8cc0e98d6891cb) (w 0x217c16382cf1936 0xfd41fb84610e82 0x111429f8b5b00ea 0x239439785810896))) (q (q (w 0x13ec24480cb1206 0x354c251883d0156 0x35bc06f80d102a2 0x21c43d6886713f6) (w 0x21a452a86bd05be 0x112e34c84bd1186 0x7ec7258769045d 0x14fe3a087ff0f2a)) (q (w 0x227a472cc731185 0x238c472806f037e 0x240e73c89f891cb 0x15f447280db1d01) (w 0x5446b780db0896 0x15443ef444b8156 0x27ec2518793089a 0x1e4e29c84bd05be))))))) (q (q (q (q (q (q (w 0x239641b872b0aad 0x1eb44cc8b331ce9 0x272e43389fb10e2 0xc2418787271c29) (w 0x272e4e587ff03f6 0x23942a88c6b0d66 0x160442387d90f26 0x20f427d84890a72)) (q (w 0x27ec34c8d530946 0x230c43887ad10ce 0x1e4e35e84bd05be 0x1e4c30d846711c9) (w 0x201c26a85390b02 0x122406d80cb10de 0x354c251883d09f6 0x27ec06f80d10d32))) (q (q (w 0x230c43887ad10ce 0x186e35e84bd05be 0x31ac35989cb0fbd 0xf5c22285810e56) (w 0x13ec24488470fb2 0x354c251883d0ff2 0x21c43d6886713f6 0x295426b86bd05be)) (q (w 0x1a6425e88c310d2 0x128c03a815a8947 0x36c065877b0c36 0x230c43880df01a2) (w 0x8bc3b482308947 0x128c2be839c8c37 0x35bc0a8844b01b6 0x108439a40ab8156)))) (q (q (q (w 0x112e0ae8151803e 0x366427a8117023e 0x21c43bd89370d7a 0x1374234886713f6) (w 0x295425e869909b6 0x128e05588c310d2 0x122400f842115f5 0x252a3c9c4fb02b2)) (q (w 0x57400f88ad0942 0x1af4251853d0f26 0x21c43bd8943126e 0x1374234886713f6) (w 0x295425e869909b6 0x128605588c310d2 0x11a4192853d0f25 0x128e25e84db09ba))) (q (q (w 0x24d43efc72f1295 0x36c46e81c10156 0x30a2055c0ab0942 0x1dec22544a18c4a) (w 0x366408f811710e2 0x27ec35e84f50786 0x136c26e846910ce 0x21a452a84bd0d32)) (q (w 0x1cbc4b2444b9186 0x2396070894f107b 0x257a4e5c0ab0896 0x2d6e4b18b33944a) (w 0x2c4c5ad872b12c9 0x2ac4e5844b01c2 0x257468b87928897 0x1e4e1e089bd13f6))))) (q (q (q (q (w 0x185c30a82cd10bd 0x13ec0ac84a302a2 0x45c64387349397 0x1e4c4e583c1137a) (w 0xf0429e89bd13f6 0x12f426d84dd08d2 0x21c43bd86bd0d32 0x201c433886914aa)) (q (w 0x112c05588c310de 0x26f651287108f27 0x23963c980ab11c9 0x2c4a4e5c1b711f9) (w 0x2ac3c988e50382 0x230c438877b18d2 0x1cd41f8844c8f27 0xf0c08f8117115a))) (q (q (w 0x22b400f8b5691cb 0x252c2bc844d115b 0x21c43bd86bd0946 0x250c49b886713f6) (w 0x12f426d84dd08d2 0x24c4070844b0a7a 0x230c4348a550f26 0x23ea055c6990156)) (q (w 0x48c526444b836e 0x2d6e259843696af 0x6c448a4c698bee 0x345e03d883a98e7) (w 0x33ec6a9c1b7116d 0x1e343ce8e7c9ad3 0x235a6b7c7af101e 0x49473e4e158e5e)))) (q (q (q (w 0x11343cb87a30e8a 0x152c6dc8bda8f2f 0x385446088d7117a 0x230c4348a5509b6) (w 0x1cd270ac4bd0d32 0x3d45544b5796ae 0x217c182861a81eb 0x1d0423087951c33)) (q (w 0x3d44b381250e8a 0x12f429d854f11c6 0x10841fa8797129e 0x11a44c88b5707e2) (w 0x1e8c73e4797808e 0xf1e1e384610f1a 0x73434c872f0f2d 0x13d443887ad1b32))) (q (q (w 0x1af4461886713f6 0x19fc6724797897a 0x7c416a832316af 0x3a0667d8a4c9ceb) (w 0x253c4c88e7512ce 0x9c117872f0222 0x21c43d68797003e 0x230c43389fb0a96)) (q (w 0x23623cbc72b1b32 0x48c6394e898362 0x11a40e680470e6a 0x217c29d8d6e9d17) (w 0xf1e40b80b7078e 0x11843ca853b1c31 0x4943a28741089a 0xfc421083f5078e)))))) (q (q (q (q (q (w 0x11a40e684bd1d16 0x153c48143c7808e 0x2e4c1c3819e902f 0x1d7c2ab812d0146) (w 0x113453d88310eda 0x28e0e687af101e 0x8bc2e08e8708c1 0xe1c0b4819e8b83)) (q (w 0x9343a18557025a 0x39ac3cd87a10fde 0x205c051848b07f6 0xaac117827d008e) (w 0x31a2051c233054e 0x7ec4f389c314da 0x8bc4c989650146 0xc1ea801f004e))) (q (q (w 0x1eb46cc8699078e 0x11a41e888710f16 0x219c4fd84f507de 0x1e5c25e86bd1186) (w 0x1cd4013822e8147 0x5460a883f503f6 0x9361ea83f11c25 0x13743cb8e830145)) (q (w 0x1a644348a5509b6 0x2ac70a84bd1186 0x27e433f8a888147 0x25944be82d50646) (w 0x1d0e0dd88f6878f 0x28a3afc1c111bd 0x28e0558e15038a 0x262a3b6c72f13e1)))) (q (q (q (w 0x233c3b68797838a 0x259a051c0ab0146 0x1fbe4c888e301ea 0x205e1fd81f714f5) (w 0x3d647b80f512f9 0x302a3f7c7ef1181 0x8642ed4c0b84a6 0xe7c1d182589adf)) (q (w 0x2fb270ac2530642 0x1abc58d81e91816 0x153c2a98e129c33 0x6c6444e8781c6) (w 0x6c01182329913 0x1b541fd89888047 0x259c3f783ad1d0e 0x1c044c580cb039a))) (q (q (w 0x44474082530d5e 0x13d402380a30166 0x1af4461886713f6 0x2ac4608d99097a) (w 0x235a3f7c72f181e 0x1da07acbbd01ea 0x81c64d8231015a 0xfec0cf838f070e)) (q (w 0x3a1c242848b07e2 0x1c3ac879b0496 0x60c53987390e82 0x1a6407a80e3030e) (w 0x1e2c3d680b3039a 0x13d402388710ec2 0x1af4461886713f6 0x224203bcd99097a))))) (q (q (q (q (w 0x244a07ac8b5037e 0x185442f41838362 0x6ec74441878c2e 0x8c15580f5033f) (w 0x33ec43887ad13c2 0x230c43389fb00ee 0x6c40e18894840f 0x3a1c1fd8460870f)) (q (w 0xc0c37b818710be 0x62425e83b3070a 0x1d043a285550a9e 0x62602380b301c6) (w 0x33ec181cc7311ad 0xe3e461886713f6 0x1da0c1c18311a9 0x2ac3f78993071e))) (q (q (w 0x1acc62c40778146 0x32c3958c6b12f6 0x28c21c7c2df0146 0x36e41c78cfb0e56) (w 0xb7c03b83af0a96 0xe3e461886713f6 0x3a14242c1c511a9 0x2ac03b838f0aaa)) (q (w 0x1cbc460438f85be 0x59473a8b4e8917 0x74c4c483f514d6 0xb541d682fb0daa) (w 0x1bde12986af12ce 0x594608807b1065 0xfd43a3898314d6 0x1b541b2898902fa)))) (q (q (q (w 0xeb42ad82f90d06 0x1cbc4b386f705aa 0x11c0888a73032e 0x73435e89fb09ea) (w 0x1bde12986af02fe 0x1124378863f0e51 0x122c74086f68e8f 0x1af427a80471c76)) (q (w 0x295426b8025039a 0x21c43d6838f10d2 0x28c0658d990166 0x1a6425e80ab05be) (w 0x1cbc461886713f6 0x1bde3978c0e871f 0x71445f438f871e 0xa943d9475998da))) (q (q (w 0xe3c6b487588fdf 0x2ac16f80a30196 0x714461886713f6 0x7145ed4891871e) (w 0x2ac1c7889114d7 0x7541a582e4871f 0x122e055848a9123 0x2d3e1c7872f129d)) (q (w 0x303e0ea825f05c9 0x189473581d31851 0xf444c1842107ea 0x35a420e83d69ad3) (w 0x152c43887ad0e5e 0x1a6426d84dd08d2 0x1d143fc886914aa 0x13d402387390f36)))))))))) (q (q (q (w 0x1af4461886713f6 0x262a6b4cd99097a 0x7346b44e758e5e 0xb3453282e89ad3) (w 0x152c438874f1ad2 0x295425e869909b6 0x1d1a6b4c8c310d2 0x16dc1268249072a)) (q (w 0x75442d873502a2 0xb2409282870e8a 0x21c43a787ad0fb2 0x27ec27a80471106) (w 0x11a46cc86bd10ce 0x12f434c84db09ba 0x35a4461886914aa 0xb923a3ce75039a))) (q (w 0x1d1c441c1d714ca 0x1d3c34c84db0a96 0x12f44348a5510e2 0x189432b47479186) (w 0x39d60dd88e29ad3 0x1d1c3978e8181ca 0xe8f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,10920940892388331790341),(20,792726454290980997),(32,846844682976043686593323671559),(37,128450951049373550557331463),(45,28317910111547137614676465219986985602716404957188),(59,261366934986429800000023557140816377315369),(63,7969916788280344584325),(71,3166850113202627131669033295454382120826470417),(76,1067465272343003277),(78,389300641935207681905832873525591345864708),(81,3407744426338527382975780057587732),(85,6198651001501764984857),(92,102762974726246477106176019),(93,130869245464505973024653331),(116,163423802254450952530827460612),(119,1098981675319402643),(122,83564762955792),(123,9335025395928627650713),(127,99517748977797),(128,990910679572783237),(133,954862087519273109),(134,954862087519248519),(135,1071984270166769830),(137,1261054626988498963),(138,11437512784544503373843),(166,963857191877664901),(168,3300651863962746538902743577775959869596254214),(185,8191196642473344655502),(193,138546786844696),(195,15237542093418975084594),(196,20741505822305075077088492419000116440577144980500298816741397),(207,10267901980),(211,87421442588700),(212,864778543924740112),(222,106113408417808),(229,139101979811997),(230,548888),(231,27112816739),(232,10957888426480662511636),(236,1315075283132653572),(237,1315079681447600132),(254,2150190453584585897409895756611588),(257,10846928735012546469894),(258,10847144907794660253702),(259,135451790409460073692309975292412759661329917585588245),(293,8377625554007159994497039079997458),(294,144294679154210597108698960016868626284550),(296,105565935476894),(297,235),(298,864795044384989340),(299,1643872141999194156),(306,128452353101016640017170444),(309,76473561155696537263022254),(315,11363577191111095369757),(322,11437512780695877312527),(323,11363739315200122454036),(326,130870278536229392593764366),(330,1107986125795221654),(333,106115422920873),(342,32038895664264827462058000),(347,1053948428160475305),(361,14905230450026009223186),(370,1387141674136010772),(375,136905774579798),(377,1139528917520392345),(378,103366241058964),(383,1107989974220185750),(385,8455962648),(388,1396149973036613654),(392,6715326459403781218327),(393,215426352397781691466688806934),(397,136905573720233),(398,104465886920854),(402,12618104422856248696854),(408,1270082716897075218),(432,1053948428361777309),(439,287229897544375161693055123464),(442,100617462063261),(447,1491011),(451,10267901968),(455,3671532124502011587763176729124905),(462,12953042972),(464,1053948428495978655),(467,869295345141883030),(470,609140252437344605872013361300),(479,968373436022988947),(483,544751954081358368506525433908),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(491,1459208065542299652),(492,9002984002601856114889),(494,138555311235258),(502,954875284611965060),(512,12027736546106405347334),(520,8191327264457945718919),(522,963883583378350214),(523,1035941177416278150),(524,1035945575462789254),(525,1035945575865442438),(527,7261394823392441142174833466449958),(531,136905573982409),(537,972888033719558297),(549,106114146697246),(550,15053020595190753755202),(552,112709740839044),(554,32702415023542671729326757736682564768141433520132),(555,113809252466820),(557,73753182904654541010337960),(558,120406322233476),(559,89464347903039054343864345),(560,27381252195),(573,139101979844796),(578,138551418126360),(581,475419755578392062074414620757),(584,1062977070844739758),(589,609133602681357536394053042308),(592,139102986469540),(593,3813890259493122497552333321376572436830666772),(599,8191327264457543311495),(616,981902380739747986),(620,1531274456545656852),(623,1842030525603495980),(627,990910679573102740),(631,70126220906302428560302276),(635,1540282755446259734),(638,3468379737509561810952),(642,999917878962077846),(645,118211393167510),(654,16712122537),(655,1053960523794817159),(660,1107989974488637606),(670,12544308439912179998740),(671,27038940035552090550680900675133361399526603145220),(672,968378385771675798),(686,16980336853),(694,1139544860438995101),(718,118210990170247),(720,40878466961410820634091620507504132230),(728,129757942939812),(731,3456788386828252150479121184780894575161032708),(736,6003850764132599520923026511167494),(742,1076488417469587590),(743,1062976519612530855),(748,99517144965267),(750,1139547609687818408),(762,1139547607808778304),(769,995412079304810661),(780,299617156656046268773577433113),(781,732948758678933967724783665156),(782,11364045593509888409620),(783,139102651064516),(785,200118431744044),(798,1648386740300070990),(799,1648378493358686254),(800,1648386740299874350),(805,131407076245678),(814,1396180210076278806),(825,129359564235807841105625138),(828,1022438075987951764),(842,1139529467410686085),(880,9187577555123835412633),(881,1121530463204868279),(882,16712007896),(883,122060556402889),(891,138551351042169),(895,8523395679932774531204),(907,139104060407996),(908,8634058124478226407589),(909,11363577188362450542617),(911,1139548161054310557),(922,22972247214609227875139588),(923,1751936540138848260),(924,1769950938648330244),(925,1787965337157812228),(926,1121526065158439108),(927,129659876868988179732037639),(928,1823994134176776196),(929,10268688412),(930,1842008532686258180),(931,2821305629895980693163313111369429299176480792),(932,36572293687334791498874900),(933,31133308234815862091358230),(934,3514653),(935,3547445),(936,15237542059880044871702),(937,126033542186047456325828627),(938,129660319644891343849947155),(939,178283313818643190094904737796),(940,9334921795540850491416),(943,106114952101916),(944,3547409),(945,1751958533056086060),(946,128452426897000134244352014),(947,4549814825290800053305911852762315944169586692),(948,1315079681783144452),(950,8121049153),(952,139104663568468),(956,3514649),(957,3547417),(960,3416349),(961,1044934631164813448),(962,3547421),(963,3383583),(964,3514655),(965,3547423),(967,3219749),(968,3252517),(969,50779349004302458756079641),(971,10268532800),(972,3186983),(974,3252519),(975,3285287),(977,3350823),(980,3481897),(981,74357129233564150579642518),(982,3547433),(983,14352044320389790793794),(984,14499618272979467206722),(985,1783483730447679532),(986,1819512527466643500),(987,9076901584935490994326),(988,14794766178158820032578),(989,14942340130748496445506),(990,120960709206217),(991,11437553347727743967270),(992,139100369068205),(993,126035018231867610875183154),(995,2531609),(996,3121461),(999,28317910111549796070685366212282779530186689921028),(1000,2548009),(1004,3547447),(1006,3350845),(1007,92367097438248),(1008,117111478493331),(1011,19647332235247981995261972),(1014,3547457),(1015,119687567112827634096349201),(1017,3252549),(1018,3285317),(1019,3318085),(1022,3318087),(1023,252563344724350999821138575364),(1024,522464290515632148),(1026,3481929),(1027,3514697),(1028,990909029500231833),(1029,15053110685878018850874),(1030,80273342496875),(1031,14610298737421724516418),(1032,756685010740740136),(1033,900800198816596040),(1034,954843394345042004),(1035,144296839210555928168030771995941166981159),(1037,12581147876616525348872),(1038,103065538357668497993728060),(1040,3514709),(1042,287233222348656069942127542292),(1044,2576168112700718162342352488218646),(1046,2109625640725028670359478737354774),(1049,864771401797632064),(1053,1134987379439861884),(1054,98964167204916),(1055,80273342496894),(1056,963850593599782998),(1057,819735405523927094),(1058,1035908187637710950),(1059,3383655),(1061,3481959),(1063,1071984270166646959),(1066,17613609726801645310645872814238875652),(1068,684627416702812184),(1070,810728206269186100),(1071,124826092412252981700476978),(1072,981897982155816976),(1073,8634116662475879710870),(1074,576945348234292206312541716633),(1077,900803498021822473),(1081,7084373967159050666048),(1082,127007083143303),(1083,419247152002633912475140212974033521770502),(1084,972894631460675720),(1085,3416445),(1086,14295834760),(1087,106115489980583),(1089,93096623153648801316765701),(1090,1117012568181407864),(1092,255925562459845447475708817036282975138932281755877380),(1096,11363487112520941248532),(1099,1139538264241643693),(1104,118211795869897),(1105,118760745795717),(1106,900799093062967305),(1110,1012719580152858342396904284183),(1116,963883583378350231),(1121,1693419987324821589),(1122,887309742174822532),(1128,15089756444154457636868),(1133,139102651064468),(1138,2150158273491089234898787252756484),(1139,9150409303414520447096),(1148,11400610305692517679124),(1153,99514259046428),(1154,711649014467035166),(1163,1108012515215138985),(1164,120960574963913),(1165,1032480380512733986576573022258),(1166,1139529467276435661),(1167,11437373174605322534943),(1168,16980082875),(1169,13490135173),(1170,968374537145360519),(1171,103366643851433),(1172,12617964804669589348377),(1173,120960709157065),(1174,15384967400829514850324),(1175,36573474445607390108893204),(1180,8560329705973257527462),(1184,1035937876733272169),(1186,2150190453584401461496005454520324),(1192,139104933036233),(1193,8560329705973257527465),(1199,139104060186781),(1204,16980025501),(1205,12654997893409333985302),(1211,604186074354930009303074308264),(1216,76472675594872015193186460),(1222,108203399286036679835312166),(1226,74960817064825511073480744),(1227,11437553330685045284895),(1228,13909236889828251287559),(1229,36574359943351278141587476),(1231,99517144924307),(1232,129757943029936),(1233,119989097627488584571437060),(1234,1062977069301235887),(1235,8486403092793753395252),(1237,1116972980930379896),(1239,8052963399303364416785811996065796),(1241,122407650373614628820762655),(1246,76473782561661417514041396),(1253,106114952101918),(1259,6612798422729536300421297610293289),(1264,20106683039604657009802977272479784964),(1269,299617157098853705378940788756),(1271,15237433991081509568537),(1273,36574286156389825233756180),(1277,3383639),(1278,3383607),(1279,2547993),(1280,35665599322623818879647764),(1281,35666447904377508301316118),(1282,1071984270166614182),(1283,1261055728110739476),(1284,139105000128732),(1285,9335178529859219923118),(1286,35666780058377316552851476),(1287,10367601645863683375126),(1288,292182262238213492790557589521),(1289,1540282755446104086),(1290,11437512784544503603222),(1291,11437373172956055117855),(1292,12544308438262644121620),(1293,9003002018649833898131),(1294,12617964806318856790047),(1295,7969952822025367494789),(1296,93091568025196665124397081),(1297,11363568183911840456729),(1298,130304208502836),(1299,130306355986516),(1300,10330559516384411435016),(1301,134702322122872),(1302,1139546511787262172),(1303,138551418126366),(1304,138546787123230),(1305,119307280253000),(1306,119305065267224),(1307,118211795820692),(1308,136350113136704),(1309,136347495432222),(1310,1391648023146627120),(1311,136904835055688),(1312,1121530462130389064),(1313,12654988898856275050516),(1314,2393611563732978195513216317554708),(1315,36573474423088291454156820),(1316,136903694819497),(1317,136349710483486),(1318,105563384447006),(1319,10268180510),(1320,2941271),(1321,2548021),(1322,3416405),(1323,1049444274347180072),(1324,1049422284114690072),(1325,1049444271125954600),(1326,139103792021700),(1327,9003074081740625051817),(1328,74357498236005668642955430),(1329,16711876809),(1330,16980344893),(1331,16980287676),(1332,1108003719927292057),(1333,1135013217493262360),(1334,119307280302152),(1335,15237433991081509568534),(1336,76473266007797407371567261),(1337,163424406791147737239764647940),(1338,2629943),(1339,136905640345652),(1340,16980345020),(1341,262470492037476332793191841836),(1342,16712106199),(1343,9334921796642577686697),(1344,136905573990583),(1345,100059920719903),(1346,1098995419684708499),(1347,139104999710901),(1348,1139548159443738805),(1349,3088693),(1350,462803294684607349718762296454018997731332),(1351,855784545856962695),(1352,16643973207),(1353,16711868629),(1354,9335025395928627650708),(1355,1053947328648847525),(1356,3416373),(1357,16980222140),(1358,139101979771037),(1359,10367592619970448998420),(1360,2793781),(1361,287227781813447336650000859156),(1362,25692699239113973116993556),(1363,69822882570179408582328452),(1364,1139511323186667668),(1365,855784546259771542),(1366,98966314680372),(1367,13909367499717016698900),(1368,1693419988264484949),(1369,972895730300870806),(1370,139104194724048),(1371,7261949424761318277198633268199431),(1372,1139532766012637389),(1373,139104194724016),(1374,1022661787384861841762177138738),(1375,131407076188334),(1376,139104060407987),(1377,1139532211960381464),(1378,1139538263033618601),(1379,1139546511787131068),(1380,968374537145335958),(1381,689133764974985270),(1382,905329639316308104),(1383,972894631594893460),(1384,11437553318590417354790),(1385,136905708208297),(1386,1044959372659728548),(1387,74357940935341591244529842),(1388,11363716812595618291732),(1389,9187586568371679437001),(1390,1098981675453817005),(1391,6896623451315922874106832384335954),(1392,1139539361270243502),(1393,11363716799950899028004),(1394,136905708339413),(1395,9335151507164628623556),(1396,11437512784544503603238),(1397,11437553318590417379366),(1398,1139539361270186141),(1399,887308094182588581),(1400,136352327770232),(1401,75566866777478066511241399),(1402,3514711),(1403,2810167),(1404,3210116313280386637844),(1405,262470492037476336092465086468),(1406,1099005867595431973),(1407,136905574121703),(1408,1535760461839237140),(1409,139104933036264),(1410,1099005867595505860),(1411,12617996332616766767159),(1412,130857454665901),(1413,16712122600),(1414,1400671166997774358),(1415,12654997889560707645462),(1416,238045945298952),(1417,810733700538114069),(1418,136905708339381),(1419,841892318282227916376992153620),(1420,32947139699609123953328172),(1421,1098981675453816996),(1422,8634116660276118233255),(1423,11363577185613537116185),(1424,7261870196599025378302320429162534),(1425,1053948428361834670),(1426,1139544861714432164),(1427,7379400237759766667285),(1428,1098977826827509908),(1429,11363577184513824161817),(1430,4685855830930679390233),(1431,2695449),(1432,2353017031244464389915278764572680),(1433,9334921794991699230772),(1434,756683907134595081),(1435,1139538264241578148),(1436,11437553313091718209561),(1437,2793753),(1438,972894630990479507),(1439,1099005867930976420),(1440,163279154626568),(1441,26297162157928486757777430),(1442,35062243352584858605109268),(1443,1107994922022486151),(1444,42041906573284947472839198518743957524),(1445,9224227824150620070042),(1446,11437373174605322436639),(1447,31904879658124738252198678472876785705),(1448,11437512780696078565398),(1449,1044959372659425413),(1450,12618104419006816870422),(1451,16980566236),(1452,10367606130769331109908),(1453,1044953874296258756),(1454,959366238378991749),(1455,1139532214645030940),(1456,8560262141533687939208),(1457,8191327264458348617881),(1458,12618253054838091432006),(1459,11474406286437630132246),(1460,99517748904069),(1461,287228385649131817761157406740),(1462,16712007881),(1463,9002984003701568995476),(1464,314463067140644518311135330335),(1465,163279154610184),(1466,89464347903039054343880729),(1467,2040009),(1468,7748766872050519959116362566647870),(1469,2040054),(1470,139104933036201),(1471,16980566204),(1472,103367843513964111937658905),(1473,2039991),(1474,6715317451105014849557),(1475,102763306898245296610058260),(1476,12544348967910376710169),(1477,1139547609419448501),(1478,9334876759545986842757),(1479,1544748417559986184),(1480,12544348966810663952413),(1481,2150128559605231334346751075393563),(1482,117110136447123),(1483,16712122581),(1484,136905708437735),(1485,16712106215),(1486,255041945254959775914255392788),(1487,16711868597),(1488,9076770979996205965510),(1489,1108005919353659590),(1490,972895730301067411),(1491,9150553435095270719608),(1492,1108003719927611542),(1493,292188911588520833979833827348),(1494,869298644079460476),(1495,614092010897345138692159750264),(1496,314470321470415540720478142508),(1497,7261870196598804012851694345314342),(1498,1044953874296242312),(1499,16711606425),(1500,16712122569),(1501,954875284611965093),(1502,16912425025),(1503,2040024),(1504,2039961),(1505,73753072152125359902728340),(1506,136904633532440),(1507,1135024764445753439),(1508,76473745668179870252433608),(1509,16711999704),(1510,841875698208940199251429441604),(1511,16712007893),(1512,2040039),(1513,1040435979809603759),(1514,83571273310232),(1515,1544801199621595221),(1516,15973556400),(1517,1134990677504892952),(1518,9076798004892840640662),(1519,1108007568553975958),(1520,103366240837765),(1521,8523251546600475107475),(1522,138548666638360),(1523,15385107025613780828228),(1524,1035937873579024425),(1525,138552693170293),(1526,16980590780),(1527,1035945576267300947),(1528,1135023662853726292),(1529,1022574140041488767624826994738),(1530,138550679904310),(1531,9076843046387410083975),(1532,136905574121655),(1533,124807187701924),(1534,124806717800596),(1535,1040432131183132807),(1536,2109625640725028683870277619466262),(1537,12618117933655130808342),(1538,136347831435329),(1539,708130115659372098959154790421),(1540,1108016912255041711),(1541,9335183005420965167254),(1542,1040435979809628310),(1543,11363433067126389547028),(1544,99517748945029),(1545,855784546394038422),(1546,12618036865012607426579),(1547,1139539361538744494),(1548,1135006070667681844),(1549,1135011022027219100),(1550,1108016365787996358),(1551,2353014557480190524965911041089556),(1552,103367511472574634396368969),(1553,76169447826614099730939934),(1554,2040023),(1555,1130537662727880868),(1556,1139540462862368932),(1557,136904768413877),(1558,122060556402895),(1559,7379517371482253041727),(1560,1098981675319574661),(1561,262468981064678267941168398340),(1562,3394583752915957235732),(1563,3394583752915957219336),(1564,2150098843603716468584700197396484),(1565,9261373529272213880982),(1566,1261023840260128773),(1567,11437512784544503349267),(1568,74961333785352945877303326),(1569,299617157098853683939135242248),(1570,76473561164703738397106372),(1571,869299739899117598),(1572,287229897544285106193786150932),(1573,1139544860908814523),(1574,7261870196598804012843447135625254),(1575,981897982156210240),(1576,129757941997617),(1577,119860593524862),(1578,93696104730988573316341785),(1579,10921215642751927107592),(1580,1098981675453816980),(1581,1139542110049312935),(1582,108203214755541697383784486),(1583,9298127387684947132540),(1584,1396146124343336982),(1585,16711852215),(1586,108203214755541699262603271),(1587,76473560971027511392895124),(1588,1040450274668888260),(1589,869298644079050780),(1590,1139516820879220884),(1591,1693419988130267219),(1592,207259619721224),(1593,10268688414),(1594,36574359997418661046566920),(1595,136354877857879),(1596,1139516820879220900),(1597,1139544860908814515),(1598,8781695141208057897161),(1599,93998336402091954316001318),(1600,85836131535096576324304908),(1601,99135754491495030974652441),(1602,108312969494662),(1603,1261048030589820948),(1604,10920940888539839766533),(1605,968378385771700374),(1606,76170185763930494244798588),(1607,31433842382078812268691464),(1608,287227781813447340498492997652),(1609,74356870862035935812698271),(1610,106114751381520),(1611,70730204196258027646017668),(1612,9334899274795613192332),(1613,14905446628855839596585),(1614,9076843046387410460847),(1615,8783305932520772082984367411355686),(1616,869298094457880751),(1617,614085362838499057492575682680),(1618,307041169708493860410606764060),(1619,10367538587771379154952),(1620,959372835784401053),(1621,89464348038150891455676424),(1622,4685720713594532995080),(1623,5132058769976310142034902580248764),(1624,106115489988671),(1625,1117012568382709880),(1626,1121531563521802409),(1627,117112082866324),(1628,1139548161054310573),(1629,886400735498763035597200875593),(1630,89464347790448513903558663),(1631,10330568524683177787400),(1632,2941239),(1633,2287643984011888607240),(1634,287229897544285106193786183705),(1635,128655813984433),(1636,108202698242201285109932073),(1637,959376134184804486),(1638,4990047236500344320192460119933062),(1639,8560262142083443769477),(1640,73752444949314404689027219),(1641,767589927709886204974876516390),(1642,2941209),(1643,7895918079571503816727),(1644,11437445232199360462895),(1645,9076653868811560542377),(1646,139102986346669),(1647,136905573982361),(1648,9187451443338951557268),(1649,1139548161054597308),(1650,16980590812),(1651,16980345051),(1652,16712007833),(1653,127557309145264),(1654,74357129233564152391721113),(1655,139102986404013),(1656,131404995559591),(1657,1121531563521925336),(1658,7785431306752970793092),(1659,136902688039065),(1660,4990042280206309504225034221305990),(1661,103367622112502831582208031),(1662,9003056050848098713748),(1663,135805256892580),(1664,9003002020299101733012),(1665,16980582646),(1666,1099005867595309229),(1667,103367511432038389324898335),(1668,1099008067021627556),(1669,117110136520837),(1670,9076770979996407218326),(1671,311992929939422357805041467422),(1672,93696437024588977114857494),(1673,74357424264358147099312296),(1674,34438015136444262051601588012094350313549832814596),(1675,76169742915970285777748092),(1676,16980582620),(1677,10810269458237556883522),(1678,103669742931986839857840166),(1679,103367511432038389123325971),(1680,314471832295657678928018063380),(1681,120960574890132),(1682,1098999269787607188),(1683,2040021),(1684,16711491737),(1685,69520245214845237038596230),(1686,139104060350652),(1687,129757942980784),(1688,990910679707410633),(1689,8560113501852780404871),(1690,869294245227503769),(1691,3088695),(1692,9224480056519031406770),(1693,9003002018649834406021),(1694,1121531563521802441),(1695,9076798003793396162710),(1696,9187528000683587739782),(1697,9002984002601856114884),(1698,9002898420463094104198),(1699,1261037034668236822),(1700,1121489227089215624),(1701,8560239617486827618436),(1702,968358042658701438),(1703,12581201908815595192340),(1704,990909030104211609),(1705,106113072873496),(1706,12618036865013211799574),(1707,1044945627757707400),(1708,1139538263033782441),(1709,1139529467276443796),(1710,74357719601440902302261449),(1711,103366241099924),(1712,1108001519562055830),(1713,1139529467276443844),(1714,1040432131183288470),(1715,13909376486572957155350),(1716,139104194527408),(1717,93091568137790504300855325),(1718,100617461989524),(1719,74357498236005667501957255),(1720,1067452079008948356),(1721,12839492372788234780700),(1722,16980123805),(1723,1067469673342738564),(1724,127556839121065),(1725,16980590805),(1726,136905708437720),(1727,810740302977540228),(1728,16711876777),(1729,11437512798288398827539),(1730,9076770979996205965462),(1731,2474746160557239841457292339200020),(1732,93696437024583479422345241),(1733,9002984002601856114836),(1734,16711868569),(1735,1121499673456427156),(1736,15680200877151237996552),(1737,972894631259308180),(1738,9076798002144061571207),(1739,136905574121687),(1740,4464580491881843695638),(1741,16712007895),(1742,16980582615),(1743,9076770979996205637767),(1744,100617462030484),(1745,10330568541177865740313),(1746,1261048029516054545),(1747,11363757332347545362452),(1748,7969930299079227113577),(1749,13872496543863465910313),(1750,1139516820744904852),(1751,1130525566757953671),(1752,1032478869355459468289500438581),(1753,11363716799950899027988),(1754,12214804599),(1755,981901280825409620),(1756,139102986444981),(1757,136353804632183),(1758,1103508914581086358),(1759,1040435979809603750),(1760,591805464962424588981524570308),(1761,1139514621720789020),(1762,215421516141055859897210675204),(1763,127006882062505),(1764,15089819494550180372486),(1765,981897982155882520),(1766,959366236768223379),(1767,1053962173599522951),(1768,1693419988264484917),(1769,15237433991081979469849),(1770,76473782561669116780339374),(1771,792726454291046533),(1772,1035941177416278183),(1773,1044931881915711621),(1774,11474406290286256496662),(1775,28412966877252667945951263),(1776,591805464962424588981860171977),(1777,36574359997418661046566932),(1778,139103791849648),(1779,999917878961578119),(1780,136901480063145),(1781,1040451924943102153),(1782,129757941899301),(1783,11437553330685045162015),(1784,103367511418527590241263641),(1785,299617157098853704279294943254),(1786,1139516820879220905),(1787,1261055726500126728),(1788,130857387352233),(1789,2150158272886700134584118252052486),(1790,76473819410093227157823638),(1791,1071984268623061157),(1792,19948899517284195091136516),(1793,16711606441),(1794,9334876759545986883717),(1795,1121530463204130870),(1796,139104932520105),(1797,36574359943365020157657108),(1798,8560104494653659848837),(1799,136905774579814),(1800,3468379745757912309780),(1801,262470492037476332790507159556),(1802,9076667379610442629270),(1803,933442456991607486040481513494),(1804,1139514072100151446),(1805,999917878961954963),(1806,139102181204144),(1807,139103791816880),(1808,70125113921483229197443096),(1809,1693419988130267191),(1810,1044931881915957381),(1811,64080447956958928911794201),(1812,15436030071),(1813,69517699208314365409640468),(1814,7822122094977765023765),(1815,954848886466486293),(1816,549710667369995835210221011076),(1817,103367843595028905834700873),(1818,245138425051357206955090681877),(1819,35666780058377316955529236),(1820,8560329705974398263431),(1821,163423802254450953630540414980),(1822,17614096571487847391846150224063021060),(1823,3791296845040390002765814717956572204096831517),(1824,66498890031625530464845957),(1825,8117526774614708363397),(1826,11437373172956055117849),(1827,12618144951404268347417),(1828,113945538557681798851362836),(1829,89464348038150891925479432),(1830,1044931881915957285),(1831,73753182904654543158083784),(1832,15237474523479968129046),(1833,1387199398966370324),(1834,963883583378350217),(1835,9076766458802244731033),(1836,954875284611965077),(1837,93696104915640006664953897),(1838,93695551328666361425813529),(1839,31132127499062362404732936),(1840,1932073379146440726),(1841,1391641423861981206),(1842,56828168228128094904007636457290727478),(1843,15384967400829514850329),(1844,810742502202318997),(1845,6004321182859828938078344638955526),(1846,626461740068109465145184551058),(1847,105557411479580),(1848,864743361096572992),(1849,89464347894028006462652423),(1850,105563384447004),(1851,1000343805319901705229530447876),(1852,139100368650268),(1853,16980082781),(1854,402943177485957363023024755741180993519620),(1855,138546921807937),(1856,7084238821780995088405),(1857,105561573007481),(1858,139101174407261),(1859,2150165700526935801809428260470790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3a744ce3510bd 0x122e055848b0e8e 0x12cc3a3c5ff086d 0x2ab445e4b4f8a62) (w 0xebc1c780ab1d17 0x153c45a438f8916 0xf5c53c824d06e6 0x11c0e687450ff2)) (q (w 0x1af443389fb09ea 0x11a42a588cf1b32 0x12f434c84db09ba 0x1fe6461886914aa) (w 0x1fe2746c1231aa5 0x21c43a78e8d1106 0x1a6426d854b1b32 0x230c4348a55097a))) (q (q (w 0x3946ba88b48ff3 0x39aa3fcc0ab0ff2 0x1d5a441c42107ea 0x16da6bac233015a) (w 0x1fe2746c2c903aa 0xe3e1c7848b038a 0xd72245c74508c1 0x29ac37b435d8a9e)) (q (w 0x22fa1c7c0ab071e 0x39aa3fcc8bd18da 0x8bc3d988170f3a 0x27e41e884a08f3b) (w 0x74c39a824d0a9a 0x1cd2250c4690a96 0x1ce43cd84a11106 0x11a443887ad039a)))) (q (q (q (w 0x21a452a84db09ba 0x27ec27a80470d32 0x12f435e88c310ce 0x29e40c144a19b32) (w 0x48c174833f0e0e 0xd7240bc54b059a 0xec43b1879d0fb6 0xb2c3838c0f04fa)) (q (w 0xbac172822f0466 0x73425081d7003e 0x13d440b804708d2 0x137435e886713f6) (w 0x12f44348a5509b6 0x230c43887ad0e9e 0xd764f886991b32 0x1ebc3fa83f107ad))) (q (q (w 0x11a42ab8831106a 0x2ac1ae80a28943 0x1d0c46b435d871e 0x1c0c399479d81ca) (w 0x223c25e8e3510be 0xfec0e747db85c2 0x1544381876710be 0x7144c94703897a)) (q (w 0x1cca3fac8d70ecf 0x153440747038e06 0xaa43f7454d8aa2 0x18942ff85b08553) (w 0x217c37687328fdf 0xfc471a83d3101e 0x8ba170c2e1097a 0x1ecc154827d0eae))))) (q (q (q (q (w 0x1e7213ec1cd0e76 0x205e1ae838f0156 0x1de1c7807712c9 0x98c1d98199031d) (w 0x6660ed876906a2 0xecc1a8834303f9 0x8b43ab80ad0336 0x63a056c1cd0466)) (q (w 0x2b41d88c9b02d2 0x110c232846d0ffe 0x92c0cc88830e6a 0x1d04003879b0f2a) (w 0x9471d8a730e72 0x73434c807709ae 0x2cc1d788170156 0x1e143d687ed06ba))) (q (q (w 0x21a452a88710ec2 0x219c4fd84f5008e 0x366425e86bd1186 0x23045a78982815b) (w 0x1d14447873282d3 0x1bbc1a487088333 0xe3c05587f48337 0x110c6b940ad815a)) (q (w 0x7f413e822c8497 0x73c5f94343839a 0x136c26e8469049a 0x1af425e82c9030e) (w 0x10b21a4c3f50d32 0xe142338ae90446 0x217c29d880b0aae 0x20dc16484bd1c6a)))) (q (q (q (w 0x7cc3d9435d89aa 0xec41a58341045a 0xa3240bc2c905ce 0x326c1c481f3050a) (w 0xf4c12686f500b6 0xd7471a84d710be 0xfc41fa863d0692 0x201c4348a550fb2)) (q (w 0x12f4433818710de 0x216c3a086990d7a 0x21c43a782770e8a 0xa360ea82c91186) (w 0x136c26e84690e69 0x18f60fd87ce86bb 0x1ffc221824b1519 0x754146835d0c7a))) (q (q (w 0x1f643988277102e 0x2954438874f0f5a 0x219c164818710d2 0x1a6435e84bd1186) (w 0x92e3a288370e76 0x3a2429d832d1015 0x7342a687db05ce 0x61c438874f0156)) (q (w 0x12f446188670592 0xa361f886990d7a 0x7cc12f832d0f65 0x8bc11982e710be) (w 0x135c21082e1039e 0x1eb41fa8349051a 0x21a452a88710e9e 0x230c43382c9030e)))))) (q (q (q (q (q (w 0x1cec34c86bd097a 0x92c3a2888f0e82 0xd72146c0ab039a 0x61c38142e18d32) (w 0x1a6435e88670592 0x92c3a2888f0e82 0x230c4348a55051a 0xcb625e80ab039a)) (q (w 0x16a1a4c1cd0331 0x19a437785c70512 0x7ec72d83490e12 0x1cd4221846b0ffe) (w 0x754171832d09ae 0x61c423887b0fb2 0x1a6435e88670592 0x295414682e10496))) (q (q (w 0x4ac461887110d2 0x12f405581cd024a 0x217c1a181ce80b7 0x664382834706ae) (w 0x7343a082c9030e 0x92c146805b05ce 0x4ac09280ab039a 0xb24438874f0f5a)) (q (w 0x1af425e88c310ce 0x75c143405b8d32 0x7346ba419981ce 0x1d3c0cc805a8497) (w 0x1cca02dc8c310e2 0x108411883070766 0x91c1308e8709ae 0x12f434c81db0ed2)))) (q (q (q (w 0x295443887ad0fda 0x1d1444788c310d2 0x4943a083f10f2a 0x61c74341998256) (w 0x8b4210830509ae 0xcc442f42478466 0x8bc0498305031e 0x1dc26b842107a6)) (q (w 0x4a41d783b10556 0x1cec3be875b0f0a 0x91c1fa8741039e 0x28c4f083f10332) (w 0x27ec27a838f00b6 0x21c43d6886914aa 0x230c43381250256 0x2ac0e680ad1b32))) (q (q (w 0x1ccc34c86bd097a 0x4ac1c78745111e 0x7340568d99024a 0xa9c39942898156) (w 0x1a640cc82470512 0x21a452a88710f5a 0xe3c02d80a313c2 0x7340958745111e)) (q (w 0xfc46cc81250156 0x230c43389fb09ea 0x66625e86bd015a 0x61c42f86ed1c7d) (w 0x135c210861b060a 0x1a640e781990aaa 0x21a452a88710f5a 0xe3c02d80a313c2))))) (q (q (q (q (w 0x73409287410f2a 0xfd46cc812b0156 0x230c43389fb09ea 0x66625e86bd015a) (w 0x1cd426b81890e65 0x8b40fd87ff0886 0x1d1444784bd03b6 0x4ac09287410f2a)) (q (w 0x11140b7818e848f 0x1a640c484d70e6a 0x4a443384bd0d7a 0x295443887850fda) (w 0x1cec3be88c310d2 0x1ccc0e6812b024a 0x1d14447826104c6 0x91c12281250256))) (q (q (w 0x12f44fd84f513c2 0x1fb43d6886914aa 0x3664461886710e2 0x62634c86bd039a) (w 0x73c224880b10bd 0x8b40fd83050ffe 0x1a6412382450312 0x295443887ad0fda)) (q (w 0x219c4fd84f510d2 0x278425e86bd1186 0x73409287410e8a 0x1cca0c4cd990256) (w 0xebc03b42458556 0x219c4fd84f500b6 0x366425e86bd1186 0x235a03bc38f015a)))) (q (q (q (w 0x1dc3fa4247838a 0x14fc221873509ae 0x1a640c482450eae 0x21a452a88710f5a) (w 0x27ec27a805b0146 0x12f435e88c310ce 0x4943a2888f071e 0x366409580ab039a)) (q (w 0x263203bc199015a 0x98412187090c82 0x1d5c154822d03b6 0x1ffc29f819b03f6) (w 0x1cd4221844708d6 0x1a6403b855509ae 0x21ec52a88710f5a 0x28c4f0884710d2))) (q (q (w 0x219c4fd84f500b6 0xe3c25e86bd1186 0x1e543a2885b0e76 0x2ac0e681250e82) (w 0x6640568d990256 0x6060c083b280ef 0x81c07a81b111f9 0x4a405587f50556)) (q (w 0x21c43d6802301c6 0x28c03b802509ae 0x219c4fd84f500b6 0x29541c78d990d7a) (w 0x12f405688c310d2 0x1fbc4c140238d32 0x2594636897c80b7 0x235c0dc88f680ef))))))) (q (q (q (q (q (q (w 0x1de03b89f88147 0xcfc056ce531851 0x27e407ac62514f2 0x136c26e854b07a2) (w 0x21c43a784bd0d32 0x626461886914aa 0x9320ccc56b11e1 0x6220cdc3d307ee)) (q (w 0x39ca0c4c0ab0f3a 0xfc11741b98086 0x6e60dc84fb008a 0x76e45a81ad116d) (w 0x1cbc0c44207833e 0x3d424289908313 0x136c26e854b07a2 0x28c4c94243897a))) (q (q (w 0x90e12180e5048b 0x152c1e880f51461 0x22d2126c4db09ba 0xa3646082898382) (w 0x934103c0e5040d 0x62425e82430afa 0x1d3c01180ab0d32 0x230c4348a5510e2)) (q (w 0x90e0198d7e8313 0xb92126c0650855 0x1d12170c1d506aa 0x49439b42e3859a) (w 0x155c250883109f6 0x7ec3ff432d88d2 0xe1c4604343861e 0xe1e35585b28693)))) (q (q (q (w 0xc340fd87251579 0x13cc1a1438f861e 0x1cac39882448687 0x230c4348a551722) (w 0x1cac3fa4245897a 0x622223c731088b 0x13ea0c4c0ab048a 0x1dbc244857b025a)) (q (w 0x12f46e48007089a 0x35606a80e7039a 0x9161fb80650851 0x172a224c1c51199) (w 0x108473e446b83f6 0x2dc29dc4fb1aaa 0xf1a29fc3d70e8a 0x18f64c988d71596))) (q (q (w 0x1ee441a818b0aad 0xb4c197832b039a 0x1fc429f80030042 0x1ebc22687950f42) (w 0x27ec0e686bd0f76 0x14f443887850f5a 0x295426d84dd08d2 0x12f434c88c310d2)) (q (w 0x7c3cf8e6a85a7 0x4b4539876f004e 0x15ec27d85c5016e 0x1af41698489091a) (w 0x211c4fd866f039a 0x295426e88710f5a 0x1a6425e88c310d2 0xb4e3ca8e76816f))))) (q (q (q (q (w 0xf5c24484870499 0x6e416987f70f76 0x11a405b80050002 0x201c26d84dd0a7a) (w 0x21a443787ad14aa 0x1af434c88c310e2 0x2ac4fd81cd097a 0x243a05bc1890046)) (q (w 0x1c442be8c0b0266 0x29e431289f106ee 0x136c2a5824d8d5e 0x12f434c886914aa) (w 0x230c46789ed12ea 0x62401180ab12ba 0x2dc43388c285a7 0x48c3aa40b785a6))) (q (q (w 0x2e4c64042d382ce 0x8cc0fb82a71936 0x7c0108e6b045e 0x16041698745004e) (w 0x113465287a11072 0x8623487bb0f62 0x33746728c0b12f9 0x25944fc811103ef)) (q (w 0x1af4010848909f6 0x2d92010c54b039a 0x30a40e98c0b1106 0xf443128cdd19ca) (w 0x2ac39780208657 0x1e143d6886f0312 0x219c0c389fb10e2 0x8c29e86bd016e)))) (q (q (q (w 0x21a452a84db09ba 0x8625e86991186 0x186c1eb87f70f29 0x13ec01f80450856) (w 0xfe0008489090e 0x19430d804509f5 0x1eec57d879507ee 0x18f201fc001007e)) (q (w 0x9c00f822f03e2 0x16041698745002e 0x19fc1904045839a 0x1c441d281331582) (w 0x289447e894f0d56 0x259a197c8bd129a 0x2bec197832b1b72 0x1142be87bb0f42))) (q (q (w 0x113465287b11072 0x61c4038469007e 0x1af40e6886713f6 0x137429e84db0a96) (w 0x1eb434c886914aa 0x12f4461886f10e2 0x217c3748a888657 0xfbc2e08169065e)) (q (w 0xf5400f812d09f6 0xf441958003004e 0x20e4022857d0ed6 0xfc2268ca50f62) (w 0x27ec0c3880708d2 0x152c35e81cd10ce 0x295426e853d09b6 0x21c43d6869910d2)))))) (q (q (q (q (q (w 0x28c425e88c310de 0x329441c80450afa 0x842a587b1089a 0x14f426d8469007e) (w 0x201c4348a5509ba 0x1a6405b818710de 0x21c43d6886713f6 0x73401181891186)) (q (w 0x11635e84bd0156 0x39c42e581f1078d 0x13ec4b281111cca 0x114244848d0af2) (w 0x152c234803f0042 0x201c26d84dd0a7a 0x29544fd8847030e 0x21a4433886f0f5a))) (q (q (w 0x1af434c88c310e2 0x8c05581cd097a 0x275a010c0b70312 0x49c3b484fb07fe) (w 0x38c74381b9048a 0x32943ca87fb01a6 0x135425e87bb0f62 0x233c1268974808b)) (q (w 0x7344818553008a 0x1eb42bd85390a96 0x21bc403886713f6 0x1af4461887112ca) (w 0x245409981f6808b 0x259402288d712fa 0xfc70940458a96 0x1b9a05bc5770af6)))) (q (q (q (w 0x235c096c9c314da 0x240c06980b707a6 0x27c401281cd097a 0x1e8429d41338ae6) (w 0xfc57d80b30f2a 0x15ec01280b71366 0x125432841698aee 0x17fc2598b4f18a6)) (q (w 0x235c4e1855b0c4a 0x4cc0b4846307a6 0x27e40e684bd13e2 0x1eb435e896507a2) (w 0x201c43389fb10e2 0x27e402284d710de 0x12f4461886914aa 0x16b2022c3030d32))) (q (q (w 0x34c74341338d0e 0x7de397804482d3 0x1d64126ca4d1181 0x15f40fb80cb1d16) (w 0x1142be8183008a 0x840c480230156 0x2dc16882d28043 0x1c9442f4045900e)) (q (w 0x22f441e8aac816f 0xf540a8840083ef 0x1ec402287fb0006 0x13ec4f8803f194a) (w 0x1af4094857d0af6 0x219c4fd88710f5a 0x11a429e886f100e 0x12f434c84db09ba))))) (q (q (q (q (w 0x116461886914aa 0x18940a8c5ed0b59 0x11ac35789e70b3e 0x30fa169c489091a) (w 0xb4c687432b824a 0xcaa169c1cd13e2 0x282205bc2d1016e 0xc1427d42d18d5e)) (q (w 0xf5400f822f0802 0x2dc42f8745004e 0x15e44fd84bd039e 0x9c00f822e865f) (w 0xb421d2cd830e8a 0xe940fd832f0dd2 0x1eec3d8844d0ff6 0x27ec0e684bd007e))) (q (q (w 0x6c4487403f8af2 0xb4c01f82d1919e 0x1eb43ec86bd03ee 0x201c433884710e2) (w 0xf442a5853d10de 0x1a6426d84dd08d2 0x230c4348a55097a 0x1140c181cd008a)) (q (w 0x66c3ff403f839a 0x6c2164045804a 0x135c0b489028037 0x7ec4b289f1008a) (w 0xe2c5a6832b03f2 0x21c43ec81cd0d32 0x4a427d886914aa 0x1af4461886713f6)))) (q (q (q (w 0x15f401f87f5097a 0x186a0c1c5770af6 0xb4e0fc81f78086 0x4ac0fc81f709f5) (w 0xc0a0fbc78f0e72 0xf4c20043038156 0x840c18302865f 0x2ac181c0230312)) (q (w 0x167c0a843c78e5e 0x256c51286ab02a3 0x96612982588857 0x218a1d0c2530741) (w 0x94c576446384a6 0x14ee1298b22890f 0x2a5a1b0c25306c1 0x94c60b453f84a6))) (q (q (w 0x17061298ae08b03 0x321d6c2530759 0x94c135400d84a6 0x46129801084d7) (w 0x32ba009c2530025 0x94c505463d84a6 0x1ba61298cc68dcf 0x147a376c253192d)) (q (w 0x94c6ea451f84a6 0xade12982b68ddf 0x373a37ac25314e1 0x94c38c470384a6) (w 0x1cce1298b1c8e33 0xab2129c2531bf9 0x1e4463082a904ba 0x6e416989d7059e)))))))) (q (q (q (q (q (q (q (w 0x1fec022819b1332 0x1eb43ec84bd03ee 0x9443389fb10e2 0x1ff419787ba808b) (w 0x11400280b7039e 0x219c0e684bd05a2 0x15e42ba88710fb2 0xfc0c187f509e6)) (q (w 0x11634c86bd1186 0x8843c987010605 0x6e233801a855b 0x3a1c181cdc314f1) (w 0x2cc0958e8b05a2 0x27ec0e686bd09f6 0xfc1e3818310ce 0xab42bc87930312))) (q (q (w 0x295426b854b0046 0x1c0401088c310d2 0xcbe34c84bd0442 0x5a4652801b01d1) (w 0xc0a00dc1cd048a 0x9743d9430381c6 0x275c167879118c2 0x1fec4cc81b905a6)) (q (w 0x6c18181f70ffe 0x1eb43ec81cd0d7a 0x201c43389fb10e2 0xab42bc857510de) (w 0x21a452a84d70a96 0x13cc34c84bd1186 0x60c1e382d1065e 0x6243808021007e)))) (q (q (q (w 0x6e11087930046 0x10b4112822304c9 0x137c3fe835b0802 0x11c423784670fba) (w 0xe3c0f98395039e 0x360c19580b7194a 0x6c00280d3016a 0x219c0e686bd05a2)) (q (w 0x201c43887d910da 0xfc1e3818310de 0x15e42ba87930312 0x21a452a84d7055a) (w 0x12f438080211186 0x8c19784f30d32 0x1e4c0c48e8b0442 0x161108701078e))) (q (q (w 0x1d5c11287bf0551 0x63a00dc1cd0e76 0x1bcc198827d04be 0x6c30d830510be) (w 0x1e34003877f0ed2 0x92a05ac1cd0e6e 0xc2c0f98223014a 0x1eb43ec885f0e4a)) (q (w 0x319c02d40a58ec2 0xb1c182822d03a6 0x9840c740b78d5e 0x1bcc19882330b6e) (w 0x2d405b885f014a 0x113423283d308da 0x1eb43ec869905a2 0x13541e880cb0f0a))))) (q (q (q (q (w 0x2cc003877f0e8a 0x118421581cd004a 0x37140fb87450eba 0x11427d80b30256) (w 0x12f400283d1004a 0x21c43d681cd0d7a 0xfc461886713f6 0x1e4c0c480210306)) (q (w 0x15e42ba8701078e 0x161108023055a 0xd0c185872708d5 0x16c1b682fd058e) (w 0xf4c00d822d03a6 0x60c35782d1089a 0x15e42ba80cb078e 0x186c1d283d1055a))) (q (q (w 0x211c55b87370f1a 0x360c0e6886713f6 0x140fd86bd0fb2 0x8c0c4803f004a) (w 0x230c43887ad0f26 0x3a2c11087010042 0x1c041e387930312 0xb440b440078442)) (q (w 0x1c26b8c8901d2 0x140fd8d83156e 0xfc0c182ad0af2 0x8c35e8699097a) (w 0x1f643c981cd0312 0x21a452a88710f5a 0x230c433884713f6 0x1611087010042)))) (q (q (q (w 0x264c003c1c51aa5 0x28c439582210f26 0x15f43fa4005800a 0x1411087930046) (w 0x295443488c2800b 0x8e006885c8043 0x1ed2012c1430639 0x1cc4002403f8712)) (q (w 0x161108005078e 0x34022c0131075 0x16e25584a50e06 0x29625584a518a5) (w 0x3400980111089 0x1405588ba8167 0x6cc0d588928157 0x1c46040b58352))) (q (q (w 0x2ee0b380ba816f 0x3a60708aaf1ba1 0x59e34c894f1182 0x1a644b280e911ad) (w 0x62616489988307 0x18345da418f9b92 0x1acc67e41a9810e 0x23620dcc1e50c02)) (q (w 0x25f20e7c1c1036e 0x4401141f79b42 0xf440dc40238026 0x92e0db8914844b) (w 0x97600680131021 0x97e4a680e1117d 0x99645b80e111f9 0x13ea0c7c4bd031d)))))) (q (q (q (q (q (w 0x37dc3a280438086 0x1af425e80d10236 0xcac46884fa84fb 0x11341c58129169a) (w 0x181c67e42a99a1e 0xb462f98b3e855b 0x11600680110089 0x1702169c5310865)) (q (w 0x18942d8430384f6 0x13ea195c601060b 0xde46af432f87ee 0x6a629881a88663) (w 0x252a1a1c20b0479 0x135c06583d10372 0x230c4348a5509b6 0x6e60028699097a))) (q (q (w 0x2c4c45a80e51179 0xe26095832e86b7 0x34ba1d2c0e50e85 0xe9426d43c78c1a) (w 0x2594461886914aa 0x1a6425e81b90306 0x79458d41838d7a 0x10ae35783790373)) (q (w 0x10b625e8bd71251 0x44c06f80410e89 0x4a435e8a0702b6 0x219c3ec877b13f6) (w 0x378a020c8c310e2 0x79416841138242 0x1cc441942d18d66 0x21c298816488cb)))) (q (q (q (w 0x11340208d0e82cb 0x12240c185390aa2 0xfbc1694041885a 0x5a41ea84dc885b) (w 0xe2429c86990552 0x5a62a984bd0d7a 0x343c4f980df04f9 0x60c29c8699089a)) (q (w 0x343c08d84a284fb 0x2a3a154c5510a72 0xae412c4389826e 0x183411d84678562) (w 0x1a6409084a288df 0x46c6a344718d7a 0x23fc0db89668de7 0x1c9600f815c8e07))) (q (q (w 0x70446047279a2a 0x1d560db88fe8e87 0xcba3abc1c51ce9 0xf54171432f824e) (w 0xcbc06a84dd05d2 0x113435e8699097a 0x1cd206ac1cd0af6 0x63c17442e3804e)) (q (w 0x14e42bd844d0e0e 0x1d3c180837f0592 0x154434c8e2310e2 0x6e635981b8831f) (w 0x60c2aa88f706d6 0x144a5897d12ca 0xeac1d48258865f 0x7c418e83750753))))) (q (q (q (q (w 0x4446b289e70b96 0x12342bd84fb122a 0x3a0a1bac2d50912 0x172c4f3432f865e) (w 0x44418e81f10422 0x12342bd84fb188e 0x27ec42382a90912 0x21a4433877b14aa)) (q (w 0x12f40708dd110e2 0x26c40c186bd0d32 0x144a5897d065e 0xcbe6e389e68553) (w 0x60c2aa82a90145 0x69c48a40a39d06 0x264c69a8965031e 0x155447b80051296))) (q (q (w 0x28c02088d70306 0x39b2020c7311362 0x2a2412981c1017a 0x134c4b2807714fe) (w 0x25f44c989f90a96 0x3844f9824a8147 0x60c34c89930146 0x235c02080051296)) (q (w 0x329423484dc8147 0x5fc55483750196 0x14e435e8699097a 0x26c4002894b0306) (w 0x6e20c7c04113f2 0x1e6c2e582030606 0x7c6b2873913ce 0x1234088811f022e)))) (q (q (q (w 0x13746f1815d0912 0x23dc2a980db04fa 0x1a6425e82d5031e 0x27e4002894b0d7a) (w 0x21c43bd897d0082 0x211c4fd886914aa 0x26c446b88c310ce 0x1af4393418f8306)) (q (w 0x26c4438877b0082 0x295425e80e109ba 0x69e34c88c310d2 0xecc13180a90125) (w 0xc9c0b783830316 0x1b54108875b0efa 0x171400f89e70e76 0x19bc165815d05ca))) (q (q (w 0x69c13b834d058e 0x13ec088811f022e 0x11a413e8489091a 0x259407089f309ba) (w 0x29544fd8847031e 0x1fb43bd874f0f0a 0x230c438886910ce 0x1a6425e88d70146)) (q (w 0x252c0c185390d7a 0x24e4be89b1000a 0x152c66e825319c9 0x144a58e051596) (w 0x24c02089f912fa 0x35409640a38306 0x245447b8553069a 0x152c2b981b10376))))))) (q (q (q (q (q (q (w 0x21c43a7814f0a72 0x219c4fd886914aa 0x1d9c05189651186 0x2592049c1830126) (w 0x11c406d80e11cf2 0x219c3bd8a5513f6 0x235c461887110d2 0x24c02089f91362)) (q (w 0x270c1f784328083 0x27ec0b484fb14da 0x21a443387d914aa 0x15ec09488c310e2) (w 0x6ec4c9891511ee 0x1af425e81c50362 0x26c4002894b0306 0xcaa020c0410126))) (q (q (w 0x3a2049c3d103ca 0x4846cc40a38d32 0x356013835c8153 0x52074c22509ad) (w 0x5600680130022 0x22fa096c26d0e2d 0x46c3aa4169970a 0x62e0e289668307)) (q (w 0x8da0c7c1c51269 0x1704178820b0562 0x80e0f282ac834f 0x896259860d0cb1) (w 0xbaa05dc2cd0175 0xa3213ec4dd01aa 0x22d2146c0e101ca 0xb746b242a9835a)))) (q (q (q (w 0x1d5a156c8331312 0xb4c4c1430381ca 0x10ce2a684d686eb 0x97206ac0d505c9) (w 0xe7c12c425d8022 0x172e1de8ca10a73 0x92a393c0db170d 0x10446b8d990236)) (q (w 0x92e4c981c51326 0xcbe1f783f5065d 0x245439381ad11ed 0x230c4348a550236) (w 0x2222393c0411b32 0x2aa447b4739803e 0x5723acc0cb01b6 0x10ac47b854f0e72))) (q (q (w 0x1d6426e84db08d2 0x35944f3872713f2 0x1a6425e896505aa 0x26c4002894b0d7a) (w 0x47c08880a912fa 0x21c43bd80411b32 0x219c4fd886914aa 0x1c941ae442b9186)) (q (w 0x2a44be84dd065e 0x45c07080051296 0x1af44d884f50d32 0x219c4fd842b097a) (w 0x21c43bd886914aa 0x235c6cc811f1186 0xb546b2435d8082 0x24540d8835c8857))))) (q (q (q (q (w 0x1c960208d990252 0x144a580cb03ee 0x2b2c7028bbc83ef 0x1c9e4be80051296) (w 0x1af425e842d09e9 0xd74002894b1386 0xf440d4442d8082 0x10b44138a5509ba)) (q (w 0x252c34c84bd1386 0x10b61ae81f7000a 0xf440f2832b1779 0x279c21683f5148e) (w 0x1c944be87270856 0x144a5804103ee 0x1bd20fbc35d0496 0xe941ae442d8c4a))) (q (q (w 0x252a1d2c1f712ca 0xfbc1ae800505a6 0x230c43389fb09ea 0x270c02084bd0d7a) (w 0x74c1c389f886bb 0x17cc2cf82870e62 0xfd419789e712fa 0xe9426e83d106ba)) (q (w 0x1d3c52a89fb09ea 0x230c438886910ce 0x252c12581f712ca 0x1af434c84bd0082) (w 0xa0c1024041800a 0x140c780aa83ef 0x23043fc88d4840b 0xcbe6358d5e8497)))) (q (q (q (w 0x259c4c88aa911c5 0xe1e1088dbe86bb 0x1a1d2c72b0081 0xcbe065832f01b6) (w 0x264406d833111c5 0xcbe065832f1182 0x11c2089c1130ea9 0x219c3bd8a5513f6)) (q (w 0x1c96461887110d2 0xafc3068dc10449 0x28c46fa81128e4f 0x44e35e8699000e) (w 0x8142be83a5065e 0x4f441947398082 0xeac18e81430eb3 0x2e3462c85c10412))) (q (q (w 0x6e44b3475b8d5e 0x1d764bf88c10e4a 0x2f408482b11bad 0x170410483ab063a) (w 0x1d6c26981ad0eba 0x25fc460872512ce 0x1c96020857d1202 0x2642012c20f0049)) (q (w 0x81419787390e4a 0xcbe1d280410afa 0x253a392c1c106b5 0x1042be832f1396) (w 0x23d463688e0865f 0x32c12580db0382 0x2a46d688d48497 0xcbc06583a50496)))))) (q (q (q (q (q (w 0x44c102424b840a 0x2afa089c24b074a 0x22fa39cc2090422 0x25ea3aec8d51bea) (w 0x18343c147619b72 0x22c402e80711382 0x1da615f81c702aa 0x1bec12c82b71941)) (q (w 0x1da41b68a7f1512 0x20bc2a5877b0ec2 0x1d7408d83251a42 0x10435e86990226) (w 0xcbc12583a5040a 0x4a473d8d208227 0x2a446a836d000e 0x1a6412583a50226))) (q (q (w 0xd72089c32f0082 0x2a406580db0e56 0x20cc05e82528497 0x1abc16a8c310e2a) (w 0xc746eb875886bb 0xd742e082090562 0x152c66e83a9004a 0xd763ad86991a42)) (q (w 0x82405f833d04b1 0x94c012831d1066 0x2c6c61881dd0752 0x963ad86af05aa) (w 0xddc2e083a91555 0xd740888025017f 0xd766d08966804b 0xac40aa805d046d)))) (q (q (q (w 0x6e42e082f10412 0xc94417877b06ba 0x264401289010236 0x2a44b3824b074a) (w 0x10435e81131182 0x253a012c32f040a 0x1ce46ab41138e4a 0x25543068225159a)) (q (w 0x137402e807107a2 0x1dec52a82bf02aa 0x46c192882f104e 0x71c44d81b711fa) (w 0x22f4054894d0226 0x12f41978025129e 0x9610286bd0d32 0xa6c30382b70481))) (q (q (w 0x714012411383ca 0x1042be8a4c8497 0x14e2197c0250496 0x152c07445398746) (w 0x33ec4138a550e2a 0x259c34581b11202 0x1a6425e8c5905f2 0x301c26e47258d5e)) (q (w 0x1e2c52a839901d2 0x3684417882712ce 0x1af434c84bd064a 0x4a41ae40e98126) (w 0x370c0d8890101d2 0x2622074c0410e4a 0x260c4b383f50856 0xfbc4fd82d319f6))))) (q (q (q (q (w 0x24c5e68a471032 0x293c0d38699097a 0x3e40b1815f1066 0x264407480cb01d6) (w 0xcbc0128205074a 0x180411f40938496 0x940498aac81d3 0x24e1ea8e3c804b)) (q (w 0x3e606880df0e89 0x8da0afc3c115f5 0x246a0b1c5c10522 0x1cbc01241a788c2) (w 0x71448040258082 0x92e0db8988840b 0x1042be872f149d 0xd6c0d68264865f))) (q (q (w 0x21a46e8435d85be 0xd74215c4dd14aa 0x9435e8699097a 0x1c9619780410afa) (w 0x359434785f912a5 0xfbc1fa824b0e73 0x1d66072819e8497 0x1023adc1b71181)) (q (w 0x22b4251475d8e5e 0x135401286bd0d32 0x15e42ba8469089a 0x21c43bd83c10082) (w 0x219c4fd886914aa 0x2dc01286bd1ba2 0x1c94020857d0eba 0x1cbc3ad40b7865e)))) (q (q (q (w 0x28c020857d116e 0x12f435e8025016e 0xc0c01240b7865e 0x1bba181c0410e5e) (w 0x94c36a8dbd122e 0x1cbc37b898904a2 0x1bbe3978756865f 0x1cbc19783890559)) (q (w 0x203c39d8017038a 0x48c37785530a9e 0x92c1f883f5040a 0x1cbc0a781cd0a96) (w 0x5e023811107de 0x300c00b81c506e9 0x291c40c83ef13f6 0x12f4397830309ba))) (q (q (w 0x5e05b80410d32 0x104023c72f0315 0x1d0c1ad4017802e 0x231c3068e208317) (w 0x10aa102c8cd07ea 0x1a6425e872f051a 0x5c01280410d7a 0x18943558132802f)) (q (w 0x1bdc125cce50c02 0x1041e881c5055b 0x572197c0170a96 0x296c215cd5700ba) (w 0xfbc1e888c11306 0x1c9625e86bd09ea 0x231c15f860d1c3d 0x1834215474391aa))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c08d81b7120e 0x13d41f783d10e4a 0x73a215c4bd0d7a 0x1c961448d990236) (w 0x13d23a1c24b11a9 0x219c6cc89fb11ca 0x1c942a787431ba2 0x1af425e83d5055a)) (q (w 0x11a41e8854b004a 0x27ec21542ad8082 0x374443888670ef6 0x135401280050d7a) (w 0xcbc39782ad1b32 0x5c1d280b70082 0xf442a5824a802f 0xcbe39c8988855b))) (q (q (w 0x8426d80e50ddd 0x9400b80410d32 0x1ce41024021897a 0x4444fd84f507de) (w 0xa3426d892f1032 0x843978167057e 0x2dc16f80410d32 0x1af401280170146)) (q (w 0x11c45f4021897a 0x12f400b80a30042 0x5e01280410d7a 0x5c055872f031d) (w 0x69a00bc041000a 0x861ea80930e8a 0xb8a023c19f0315 0x28e26e82eb08d2)))) (q (q (q (w 0xd72023c0e5008d 0xfd401084dd0606 0x62416486bd1c66 0x2954180837f097a) (w 0x21c43ec899710d2 0x219c4fd8b070082 0x366409286991c46 0x8600b8025016e)) (q (w 0x28c023c2df008d 0xc041bf82c9097a 0x12f40c4802114aa 0x1f644cb874f10d2) (w 0x2a4020872f10e2 0x366409286991c46 0x8600b8025016e 0x2a4010804709b5))) (q (q (w 0x29544cb872f016e 0x388c43888690fb2 0x12f40208025002e 0x37d44f640178d32) (w 0x86397872b1316 0x233c487857d0151 0x1cbc4c581c5036e 0x844ba4025802e)) (q (w 0x25740028943004a 0x1600b89f1002e 0x243a010c76d002d 0x233a012c57d036e) (w 0x39447880e10376 0x233a002c017000a 0x6dc0e2890f13e6 0x15541ac881c8083))))) (q (q (q (q (w 0x1044c540479722 0x5c34c80050042 0x50c09e89aa800b 0x23cc06d88d2802f) (w 0x1065288d548043 0x235a051c52f1491 0x58a054c8f701b6 0x1372055c1b905e2)) (q (w 0x395411f40b78126 0x2de52a80b682c7 0xa444ca80bd0639 0x181c7068239047a) (w 0x8240f28da10442 0x6262fd8afe82cf 0x26fc0dc81670b81 0x78459b416793ea))) (q (q (w 0x63e32285d68317 0x12f426e8b3b140d 0x69e68e8928833f 0x195a102c1b111a5) (w 0x1c3c158828d8c8e 0x845a242e38b82 0x13c4d5430391a6 0xe9657a84a286bb)) (q (w 0x1f4c3eb8a550ef2 0x189430085ae8857 0x17ee319825889ab 0xfb2377cb3704b1) (w 0x2fec377472588f2 0x90414785c1124e 0x26541a146ef847a 0xb6401c83c904b2)))) (q (q (q (w 0x2fec17b85b3166e 0x794110892705ea 0x35dc2d743438c0e 0x1bbe0f286ee8e87) (w 0x35da07cc0f90899 0x11362d985af0072 0x1d16340868505f6 0x1d5e1ff82011059)) (q (w 0xbd416b81dd04b1 0x267c1e4475d85f2 0x79c39242038406 0x340c34084d50e7a) (w 0x1a8c3808a251a32 0xdcc4a747618c0a 0x7c26e476991be 0x1dae653815a803f))) (q (q (w 0x11cc3b6c1e707d9 0x1c44343873d0b5e 0x2de23b7c6a50c0a 0x20ac57a884b1116) (w 0xfec2bc863909ea 0x1dfe0028c048c73 0x1dfc3c1c1c5131d 0x1e4055478b800a)) (q (w 0x3ac4d58389041e 0x27d40028e051b42 0x144bc88d30f16 0x34a46f488be8157) (w 0x70457840ab8156 0xe26002855511e6 0x1e2e08d857d1a41 0x263c0e080211476)))))) (q (q (q (q (q (w 0x27dc34e814f0e5a 0x1dca1c4c0050712 0x17e40aa89e31ca2 0x79411b823900ba) (w 0xd942e084670412 0x302a3c9c005097a 0x30c438a8109017a 0x2442084c2d518b2)) (q (w 0x1e4c088811b017e 0x840848167000a 0x53c2698cdd12d2 0x2fe00289f51456) (w 0x6e4084c4a905c5 0x2fc2ad8567110a 0x144bc838913ea 0x59e3028e06817f))) (q (q (w 0x18140f287451629 0x1aa41c4c0a305c7 0x2ae26980ab017e 0x2eac05fc57d13ed) (w 0x71446980210242 0x23cc2aa869d0d96 0x1dfc4c78a3b0382 0xf3a055c0050156)) (q (w 0x1bbc26a808100f2 0x1dfe0f285d90c02 0xfb4343856719c9 0x1bbc19584d5005e) (w 0x28ac26981e50c02 0x34ba377c00513ea 0xd0c312836508ce 0x27d451586ef0c1a)))) (q (q (q (w 0x16c2055c0ab000a 0x11321a1c62707b6 0xe22377cd5f17f6 0x2ac1c4c6a909a6) (w 0xb8e35482e28157 0x2582354c5351491 0x1d7a3c9c0051c06 0x1d7e4138a551712)) (q (w 0x1a940c4895b1aaa 0x22f43c9894d0242 0x182c0518ce912aa 0x258425e872d129e) (w 0x2ac4b18965000a 0x134c05187608f27 0x2ac3c9800512c2 0x156c2b380228157))) (q (q (w 0x125423381628ec3 0x359439c82db140a 0x123c20d41638422 0x391239cc43d0882) (w 0xe343c9c1210856 0x79c1f185b08f2b 0x15e4049479b8c0e 0x1de441084a28f3b)) (q (w 0x128e3e287cd13f6 0x1dd40ac479f8e36 0x1ebe013801d125a 0x25ea3d8c1210f3d) (w 0x6ec47947958f2a 0x2d1c1e547b981ca 0x1f6e55082768f7f 0x20ea10fc28f043d))))) (q (q (q (q (w 0x1e7a3eec13d0286 0x278a3cfc0e10d42 0x95c31147f59b8e 0x188e39689f484af) (w 0x12c41f647f7800a 0x263c3fb89f68ff3 0x1f6c5c847f7800a 0x1a8464847db8592)) (q (w 0x202e1fa8d908ff7 0x234a1d5c3ab064d 0x205e0028811838a 0x704479481d8fee) (w 0x2d1241bc555106b 0xcfc38d48398aaa 0x70441c88f290b7 0x12f40db89110236))) (q (q (w 0x196a42fc0e10d42 0x217c4fa4863895a 0x2ac40e87f7000a 0x230240ece030fef) (w 0x15f46ee485f8e5a 0x24040908399142e 0x1b0c42f872d12ce 0x22261a78b6a9107)) (q (w 0x1e7e09086cb0f3d 0x1fdc694885f11ad 0x224e396897c911f 0x224c3ed872d11ed) (w 0x6b405584bd103a 0x368c40e89669127 0x238c5c888230ef6 0x2ac25e81ad1126)))) (q (q (q (w 0x222448a4893911e 0x2074441899312fa 0x1a8444780e11126 0x20763fb8d290156) (w 0x2d12441c3830765 0x223e2aa88898242 0x27e43618e030f29 0x235407089ad0d42)) (q (w 0x1e5605587f71a52 0x247a449ca9904ed 0x1e544c848ad8592 0x1b2c4b94795903a) (w 0x2bdc48f481d8d8e 0x1a843d848c3943a 0xe2c50147b181c2 0x237e314865a91a3))) (q (q (w 0x1d3c2d781d305d9 0xd6402388230c42 0x7041ad88b51722 0x12f469488bf0592) (w 0x1a0470186a105be 0x238e30586a50dbe 0x238c3758ce911ad 0x1fdc3ca80ab0c16)) (q (w 0x239651a8d8091c7 0xc341ac8399039d 0xb24090842b0f3e 0x15540c188249207) (w 0x1a844b981c111c2 0x32c4722491781c2 0x4843cf842b067e 0x1a8415f89171237))))))) (q (q (q (q (q (q (w 0xdfc36180ab01c2 0x1e543528e030312 0x246a48bc8e30fee 0x25b248dc0e10d42) (w 0xdfc48189278146 0x1a8436189171c06 0x238c07087f70f2a 0xfd457c47958156)) (q (w 0x62470389e71207 0x245e07086050d4a 0x245c497c0a31385 0x238c3fb80ab0f2a) (w 0x1fdc69488d48f2b 0x368c4bd48e38f2a 0x245e411877b1c06 0x4840e984a31655))) (q (q (w 0x1b7c4bd8cff0592 0xf4430286a51c06 0x1a8425e891709ba 0x1b0c3ca89ad0fee) (w 0x27e405588e301c2 0x1447247958f2a 0x16dc00e84288fef 0xd2c1a087d9100a)) (q (w 0x13743fd8823103e 0xd0616486a1154a 0x29121a5c8930fa5 0x9f22dbc3ef07a2) (w 0x9f63508a9914aa 0x136c27d80270941 0x2bd413b82eb09ba 0x1f4c3eb8a9914aa)))) (q (q (q (w 0xb2435084bd061a 0x224e4b583248943 0x1dd4413804302b1 0xfbc3fa4043823e) (w 0x22123fac4fb1aaa 0x2d0a471c55b0ace 0x344248bc20107fe 0xe1401f49538592)) (q (w 0xe1605f8910807f 0x1b2c2ba838d0941 0x137415684da8943 0xe124b5c82714aa) (w 0xe1600288d30362 0x13524c6c1291495 0x26563558ce50d0e 0xab65d582ad09b9))) (q (q (w 0x295415680050f71 0x12f43618325104e 0x1446989f70d42 0x26540f08252855b) (w 0x94e35586250e22 0x278c27a83f5137d 0x125432189fb05a6 0x12a426d86511032)) (q (w 0x159c479888501ca 0x94c2a5856b0ab6 0x12f436186010c4a 0x4444fb80050d42) (w 0x144698979055a 0x224c1c58a4a84a7 0x9da156c2c90d96 0x15ac47980e511f2))))) (q (q (q (q (w 0xab247cc6a10a96 0x2ac1c28253131a 0x94e002879511a6 0x1e0a156c2af04d5) (w 0x94e00288d304a6 0xd9c24384671349 0x248423389a0870b 0xe163008625070a)) (q (w 0x265e361857d1c6d 0xb6c4ccc18f04b1 0x1b541d483270d1e 0x24444cb89f6933f) (w 0x94c07081ad1343 0xf5a4d9c0050156 0x27ec3d787f30fea 0x1dcc172880f125a))) (q (q (w 0x55c25185530eea 0x26a435084bd0606 0x23cc1a680e1029e 0x12a425887188607) (w 0x26544c0824b0df2 0x35449647af99ca 0x1eba06aca9914aa 0x1e543f9c3af05be)) (q (w 0x1df23fac0ab1366 0x63400c816f0e76 0x1dec3c2815d0322 0x23e426d82cb1046) (w 0x45c08f87f50a96 0x12f42bc85750606 0xd3407089a90d42 0x94c4d988f30156)))) (q (q (q (w 0x1e544fb8a91032e 0x1c4200cc00512f2 0x1aac31883db0266 0x35635080d48267) (w 0x64400e82631c01 0x1d3c3c2815d05ca 0x152c26d88230ef6 0x283408b811f0fe6)) (q (w 0x88425e8a910032 0x3844d487950d42 0x26cc47980ab069a 0x3844d08253000a) (w 0x6600280ab04a6 0x368a00ec0e11c21 0x5be16482770f8e 0x1b2c46881ad1221))) (q (q (w 0x98e0b788f30242 0x2ac12980050032 0x19c03887348033 0x29540aa84dd00be) (w 0x20bc413877b0176 0x1b0c69083250aa6 0x46c07086a1097a 0x94c4d480ab13ee)) (q (w 0x71c45781c111e6 0x263c0db8911017e 0x172a02fc0050032 0x1282033c2bf0c5a) (w 0x5b40d142538242 0x68e69488be82db 0x81a181c75903b5 0x81e05580e10afa)))))) (q (q (q (q (q (w 0xc0a216c56b0859 0xb241c688930252 0x17c3ca8e090346 0x2ac07280e10d86) (w 0x380c4b94207840e 0x24c1a043038312 0x4942798341839a 0x15e42ba84a10256)) (q (w 0x1e5438080ab097a 0x2baa250c1cd040e 0x222c3e187290b7e 0x209c57a86f10fb2) (w 0x18e45838341105e 0x34a402f45cb87ea 0x382425081a28eb3 0x3d2250c05f0f2a))) (q (q (w 0x137426d83d10a96 0x1a8454c8a550f0b 0x1c40da889c8fe7 0x13cc04984290feb) (w 0x200c0218157022e 0xdfc47f87f30eea 0x1a8c25e860b17f2 0x81c361879500be)) (q (w 0x12842ba85790afa 0x38241bf40438156 0x128412980429007 0x200c10387010156) (w 0x18f2021c79500be 0x1fec19f834d1586 0xb241a0809307de 0x361c1ea848a8683)))) (q (q (q (w 0xaa2245c6a10ff6 0xaa6378848b069a 0x155c01387371061 0x9dc17584dd09b6) (w 0x20bc413874f14aa 0xd0422183f1160e 0x12f446686cd0552 0x1e5435187010d42)) (q (w 0x4ac02f860b040e 0x1b0c1648893024a 0x2ac1c68ddf116e 0x224c09581250b96) (w 0x38240d182c9071a 0x1b0c05586a1097a 0x1e5402f8803040e 0x5720d1c0430eb2))) (q (q (w 0x23fc3f987750fea 0x1a8c25e860b17f2 0x10c0d18997003a 0x81c02f87950156) (w 0x10c3fb805e8087 0xaa670489268347 0x68c15482530039 0x81c38080ab0086)) (q (w 0x763ca805f1006 0x25f2021ce03117d 0x68e00e805f1c06 0x235a103c0e511ed) (w 0x94e02f801d1a52 0x1a1c2d983d1033d 0x181458f871503a6 0x15ac3cf84a3067e))))) (q (q (q (q (w 0xc041bf86a30d42 0x1b2c0b788f701c2 0x740d182530242 0x7602f87950156) (w 0x3462021cd290085 0x1b6447241a38a96 0x153c05d80b684a7 0x1d5c31c882f104e)) (q (w 0x4a41cc8a1d104a 0x22d41ad81b7116e 0x2ac35082df097a 0x23341fa86cb039a) (w 0x70446b86a30312 0x34a402182531182 0x1740e98d488087 0xc3c0ac8b1f03e2))) (q (q (w 0x20bc3ec877b0e9e 0xb2407084bd09f2 0x1d3c42d40b78242 0x13e42a5882f0e2a) (w 0x38435084bd1756 0x6dc48340bb8d96 0x15f4372852f04a7 0xaa430782528553)) (q (w 0x2ac07089030afa 0xcfc563851c8553 0x260c60f879f0a96 0x1a8435182a90146) (w 0x10c36580b701c2 0xaa6180837f0156 0x152c48d833f0559 0x1a8c4978c1f0f3e)))) (q (q (q (w 0x2ac36580e10d42 0xaa44c9830106fe 0x15f44f342a98086 0xaa44c481b7121a) (w 0x2ac02186cb016e 0x249a05bc6a30312 0x380c47f41899c06 0x29540d184da8553)) (q (w 0x1b0c1fa84f5104e 0x68e07086a1097a 0x68c2be81b70551 0x10c05580b70312) (w 0x259c52b8bf88087 0x2dc11086d90086 0x1a8c18140438d46 0x10c35181668313))) (q (q (w 0x298a021c0b70312 0x75c74640b78a6a 0x62658784f882cf 0x245a0d1c1c514b1) (w 0x68c37242a98256 0x22ea0d1c6d9146a 0x2dc400342ad9782 0x68c1fa82ad03f6)) (q (w 0x68e1648043097a 0x1a8c0e28b9b1199 0xc0e1b9871e855b 0x2d0a0d1c1a30559) (w 0x7a156c1f907ee 0x8bc3e6801b1042 0xe540b382eb045a 0x9f43e987a71cb6)))))))) (q (q (q (q (q (q (w 0x7ec16486a1039a 0x1a8c5cd89888037 0x68c74088c0803f 0x13740c2832c82cf) (w 0x1d4c57a82e909b6 0x1f5c2ba8a9914aa 0x4946c181890fa6 0x1b0c35084bd0006)) (q (w 0x2dc452640038592 0x59c001801b07ea 0x24d400f82a903f6 0x12f416481a31182) (w 0x1b0c0e680430e02 0x6e3688d028007 0xe0018bc1117e 0x2dc4e1401f91ae))) (q (q (w 0x4a40d7891482cf 0xfd416481fb1686 0x1b44707894b12fa 0x12f400f81671a06) (w 0xc4c980030086 0x7e5bf8d028007 0x17f451289770e79 0x1a0400f837106da)) (q (w 0x10c35187011a06 0x17d44a7401f8006 0xe001801f02cf 0x7e07086a10f25) (w 0x2c7c3bd822302b1 0xc942518189105e 0x1a8425e81210592 0x2e3c192418581c2)))) (q (q (q (w 0x5641c787728313 0x2c7c0ea822309be 0x128c1ca8397061e 0x484164801f0856) (w 0x38435086c3097a 0x68e3d18460803f 0x6120d7c1c71149 0x14bc69e401f803e)) (q (w 0x7e361801e830b 0x2432111cb8f1aa9 0xf04049422d836e 0x1c045998b1284fb) (w 0xbae03a82228553 0x256c4a68b9d12a9 0x7c4cb8754865b 0x38468186d106fe))) (q (q (w 0x15f4225401f8006 0x7c49981210176 0x19fc00180430d46 0x224a00fcd030da2) (w 0xcb205dc57d0732 0x2ddc54384bd0552 0xc36886cd0cfe 0x2e2a154c01f1a06)) (q (w 0x24c41b68a890b2a 0x340c33f801f0552 0x21fc689401f8086 0xb8443b42a9863e) (w 0xc0e3518302865b 0x1a84164842b061d 0xbac4e143418242 0x48447b80db16ee))))) (q (q (q (q (w 0x1b44707897d0606 0xc25e8d030cfe 0x10c00f894b003e 0xbae3618a0c803f) (w 0x66c57e82cd1655 0x167c26e84fb07a2 0x262452a89fb0bde 0x56411187750ee6)) (q (w 0x12f425182eb0aea 0x1b0c07086a112fe 0x2e644c4422380ea 0x20644fd84f507ea) (w 0x260c25e854b09b6 0xb7c2ee86a3030a 0x38402186c30d42 0x2cc2175c01f0006))) (q (q (w 0x15e42ba84f30126 0x88c08f811705d6 0x12f40c2898300ea 0x1a844bf89350d46) (w 0x7c021800301c2 0x7c0b3801f1326 0x59c07083408127 0x1b444c4896703f6)) (q (w 0x25fc04986b70d9a 0x10c001801f126a 0x171c18387288007 0x209c424888709f2) (w 0x10e3508db0803f 0x12f40218025003d 0x7e30a86130c2e 0x961b685331715)))) (q (q (q (w 0x243c2be83991051 0x944678121036e 0x277c4ba801f12ba 0x1adc36686d113e2) (w 0x185c309898b1a06 0x190c08740038006 0xc2f08b02803f 0x24e3e38158804b)) (q (w 0x2ddc08bc6a31791 0x9434085e109a6 0x16f449440038006 0x10c3e98827061e) (w 0x48436384bd0592 0x59e3218658804b 0x393a0c2c6430ca1 0x1aac31285ed0396))) (q (q (w 0x4a405d42238b3e 0xfb41b8847a8177 0x16b42d7803b15de 0x167c35586250bda) (w 0xc0e16480ba85d7 0x43a183c003102d 0xc4084341851e 0xf8c0f685b2871f)) (q (w 0x118623d83ec8887 0x190c38c448b83da 0xaec5f686530df2 0x16b41ed8aef06e2) (w 0x1aac2cf86250b5e 0xc0c45f44a18bc2 0x894322858100ce 0x1af415f80071a5e)))))) (w 0x9bf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139547600761561152),(2,66527433515093),(3,12952256536),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,981897982155915292),(11,9150409306713055330424),(12,74959636293042663605313601),(13,16980582583),(14,6235476935654773530689),(15,1044962121036120230),(16,9150287705672744869909),(17,981897982156111924),(18,2474713970187209530354342310617113),(20,792726454290980997),(31,14905446628856175190060),(32,13245226163519336554518),(33,1032478869355378396349382189109),(34,1135026966690889852),(35,309521886338974375509729124381),(37,128450951049373550557331463),(45,1135026966892191868),(47,9150346227178059522133),(51,9335119960524209971369),(59,7121109814474292248628),(63,7969916788280344584325),(71,3166850113202627131669033295454382120826470417),(73,1391626030229389320),(76,1067465272343003277),(78,389300641935207681905832873525591345864708),(81,16711753897),(82,119860794826878),(84,702645113209921557),(85,761165517469425716),(86,762647537465738977098257047572),(89,1035947774888738918),(90,87415469604880),(91,16711753881),(92,102762974726246477106176019),(93,38387748596225772267913247),(95,1116958684661604383),(106,69287733488148979809892869787776860166),(116,96768366002312),(119,1098981675319402643),(122,11364333881070241357844),(123,9335025395928627650713),(124,2150158272886700134584116373004294),(127,99517748977797),(128,990910679572783237),(132,9335047910626820530345),(133,954862087519273109),(134,954862087519248519),(135,1071984270166769830),(137,905329640121639048),(138,11437512784544503373843),(139,9335174025162765533384),(150,1139540462862180517),(153,1139538263839187145),(166,963857191877664901),(168,134156258173124),(175,32039854985043498058162180),(177,70126220897290829648175254),(178,905316444102901908),(179,1044962121103302832),(180,6715317487940734992405),(182,389329884951174371177438964367626783047694),(183,26297272815874931079487513),(185,8191196642473344655502),(192,96716463925149483340619797),(193,7121262915416448245783),(194,1062977070912110799),(195,15237542093418975084594),(196,292182262238226977200959291400),(197,1139538264241578153),(199,9076843046387410395302),(204,139103052849180),(205,2150158273491421285300415744196626),(207,35062058885136426941489172),(209,19797950563),(211,19608222563471558884526942178773352473),(212,110514073313433),(215,900826031097847817),(220,103366375415977),(222,106113408417808),(229,139101979811997),(230,548888),(231,12952256540),(232,10957888426480662511636),(236,1315075283132653572),(237,83564897206296),(251,10847144917140509089798),(254,2150190453584585897409895756611588),(257,73751891402854462116642948),(258,136350113136664),(259,702630816807034901),(271,1035927981732978822),(273,9335092949372611600541),(274,130855374028969),(278,126456790040606),(289,98967322140813),(290,99135754523020228232028167),(291,12953042968),(293,139102986469545),(294,105557411479576),(296,105565935476894),(297,109964115378206),(298,864795044384989340),(299,4021867631414518071340),(300,12483674284),(302,981897982156013608),(303,6715425574331791884309),(305,614054530470253365756814598169),(306,6641539518845151330325),(309,9335151500565008490670),(315,11363577191111095369757),(318,262470492295739760873408970758),(322,11437512780695877312527),(323,11363739315200122454036),(324,106113072857112),(326,1062963875161702575),(330,1107986125795221654),(333,106115422920873),(340,609136019684333936175377432744),(342,215426352508430627962171342855),(347,106115355779241),(360,127006747828393),(361,110514207531161),(368,11363433064927097757716),(369,1121512868871053481),(370,1387141674136010772),(373,76473081441260434231820456),(375,136905774579798),(377,1139528917520392345),(378,103366241058964),(383,1107989974220185750),(385,38387748596225772267937823),(386,139103791775908),(387,76471679002259942894207000),(388,1396149973036613654),(392,6715326459403781218327),(393,215426352397781691466688806934),(397,136905573720233),(398,104465886920854),(402,12618104422856248696854),(405,139101375635620),(406,419247152002633912475140212972383449022470),(407,59848912444900099224289344),(408,1139510222869733524),(416,8781695141206178537647),(417,127557107785892),(420,864726314840686608),(421,11474257655553352679453),(429,810733705034899477),(430,9150337241971252297848),(432,106115557081245),(439,287229897544375161693055123464),(442,7305775437236438368320),(447,1491011),(450,139102113833117),(451,1040435979809603753),(452,136901345747029),(455,76471679074317536932134936),(462,12953042972),(464,106115691282591),(466,4783972675629204604209137066236776162340814868),(467,869295345141883030),(468,105015642783903),(469,74355690216367624021074070),(470,74357940782199410422628500),(479,968373436022988947),(483,129755862401193),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(491,1459208065542299652),(492,9002984002601856114889),(494,138555311235258),(502,954875284611965060),(512,12027736546106405347334),(520,8191327264457945718919),(522,963883583378350214),(523,1035941177416278150),(524,1035945575462789254),(525,1035945575865442438),(527,7261394823392441142174833466449958),(531,136905573982409),(533,51676131947705964314789847773126770708),(534,139103724445853),(537,65803682120138649857889079200125059138),(545,9003056067342115446917),(546,68727597432856),(547,8389599256),(548,126456790040600),(549,106114146697246),(550,73753035303672658330419349),(552,112709740839044),(554,32702415023542671729326757736682564768141433520132),(555,113809252466820),(557,73753182904654541010337960),(558,120406322233476),(559,89464347903039054343864345),(560,9335007374382420426884),(561,1040435979809554582),(562,7084207323526202368121),(563,12483698857),(565,886400735498763035595321565225),(567,7416428880081804624008),(568,465562775817038979494213991597231269158932),(573,139101979844796),(578,138551418126360),(579,139100905914525),(581,76472380410940788137435301),(584,1062977070844739758),(589,609133602681357536394053042308),(592,76473081391716989167534185),(593,51343824948759735346563896008056684564),(599,8191327264457543311495),(616,981902380739747986),(618,1139544861311312036),(620,1531274456545656852),(623,23112581841192239749644943994028711566343137566744),(627,990910679573102740),(631,70126220906302428560302276),(635,1540282755446259734),(638,3468379737509561810952),(642,999917878962077846),(645,118211393167510),(655,118210990121095),(660,1107989974488637606),(668,106115691372716),(669,106115557138606),(670,12544308439912179998740),(671,105015844151461),(672,968378385771675798),(678,119688268305299409180672066),(686,16980336853),(694,1139544860438995101),(704,139101174472878),(718,118210990170247),(720,40878466961410820634091620507504132230),(728,129757942939812),(731,4036687295169752600836673964228628),(736,139100905971886),(742,1076488417469587590),(743,1062976519612530855),(748,99517144965267),(765,139104127238318),(769,995412079304810661),(780,299617156656046268773577433113),(781,732948758678933967724783665156),(782,11364045593509888409620),(783,139102651064516),(785,1135043454063018049),(796,314472437127551907312496664638),(799,1648378493358686254),(800,1648386740299874350),(805,131407076245678),(814,1396180210076278806),(825,129359564235807841105625138),(828,1022438075987951764),(842,1139529467410686085),(852,136902687924377),(880,9187577555123835412633),(881,1121530463204868279),(882,16712007896),(883,1139548157161939118),(884,12953534641),(886,8043748802220925706372),(887,604184864691123533187470663844),(889,10330568523584068886553),(890,9335115477817450897565),(891,138551351042169),(895,8523395679932774531204),(897,100059853537310),(907,139104060407996),(908,981897982156251301),(909,11363577188362450542617),(914,995412079304810628),(915,569517707961677439213285941417),(921,1040433780048076967),(922,22972247214609227875139588),(923,1751936540138848260),(924,574473699433001609407595872390),(925,1787965337157812228),(926,1121526065158439108),(927,129659876868988179732037639),(928,1823994134176776196),(929,604184865207686417045010022532),(930,74660172417262997005050020),(931,972891882211819716),(932,36572293687334791498874900),(933,31133308234815862091358230),(934,3514653),(935,3547445),(936,15237542059880044871702),(938,106115086336030),(939,257522661221316971963724513287),(941,87421375479832),(942,9002857884217687482516),(943,849285204261958138761799172121),(944,1139532215585505332),(945,1751958533056086060),(946,128452426897000134244352014),(947,10268688448),(948,9334903780586948034588),(949,31435023117832309941911560),(950,7822338331541218074789),(951,626472924218527541036272124073),(952,139104663568468),(956,3514649),(957,3547417),(959,1139544858291413145),(960,3416349),(961,136349710483520),(962,841892323336743878966412484628),(963,3383583),(964,3514655),(965,314471832221848183531907522580),(967,3219749),(968,3252517),(971,10268532800),(972,3186983),(973,129755862343813),(974,172881056593832657425963186654783232688134),(980,3481897),(981,74357129233564150579642518),(982,3547433),(983,9335043398780251873436),(984,2393586802816498431025333886427161),(985,1783483730447679532),(986,1819512527466643500),(987,9076901584935490994326),(988,9150274177279327641621),(989,14942340130748496445506),(990,120960709206217),(991,9076694401208206639236),(992,139100369068205),(993,126035018231867610875183154),(995,2531609),(996,3121461),(999,28317910111549796070685366212282779530186689921028),(1000,2548009),(1004,3547447),(1005,37782068178780599597047837),(1006,9297983259302731743356),(1007,92367097438248),(1008,117111478493331),(1011,19647332235247981995261972),(1014,3547457),(1015,139101711401124),(1020,954878033391034500),(1021,25692699239116721896177684),(1022,3318087),(1023,252563344724350999821138575364),(1024,522464290515632148),(1026,3481929),(1027,3514697),(1028,990909029500231833),(1029,128452205720740276673740808),(1030,80273342496875),(1031,14610298737421724516418),(1033,900800198816596040),(1034,954843394345042004),(1037,12581147876616525348872),(1038,126456051982423),(1040,3514709),(1042,287233222348656069942127542292),(1046,2109625640725028670359478737354774),(1049,864771401797632064),(1050,136352394838044),(1051,9150454324015550668885),(1052,309520071806429696615512195092),(1053,1134987379439861884),(1054,98964167204916),(1055,80273342496894),(1056,963850593599782998),(1057,819735405523927094),(1058,1035908187637710950),(1059,3383655),(1061,3481959),(1063,1071984270166646959),(1066,17613609726801645310645872814238875652),(1068,684627416702812184),(1070,810728206269186100),(1071,864774699862695960),(1072,981897982155816976),(1073,1062977069167222960),(1074,576945348234292206312541716633),(1077,900803498021822473),(1081,7084373967159050666048),(1082,127007083143303),(1083,419247152002633912475140212974033521770502),(1084,972894631460675720),(1085,3416445),(1086,14295834760),(1087,106115489980583),(1089,1441256888481579056),(1090,1117012568181407864),(1092,287229897618175680125071466516),(1095,2535588428842845903653306141712404),(1096,11363487112520941248532),(1097,292182262238226997544139243542),(1099,1139538264241643693),(1104,118211795869897),(1105,118760745795717),(1106,900799093062967305),(1110,11437373174605322559519),(1116,963883583378350231),(1121,26297272838398426908868639),(1122,887309742174822532),(1133,139102651064468),(1135,127557308907693),(1137,1139547059999326328),(1139,9150409303414520447096),(1148,5132063714780937301012009401622578),(1154,711649014467035166),(1164,120960574963913),(1166,1139529467276435661),(1167,11437373174605322534943),(1168,16980082875),(1169,13490135173),(1170,968374537145360519),(1172,12617964804669589348377),(1173,120960709157065),(1174,15384967400829514850324),(1180,8560329705973257527462),(1184,1035937876733272169),(1186,2150190453584401461496005454520324),(1192,139104933036233),(1193,93696437024588977114882070),(1199,139104060186781),(1204,16980025501),(1205,103674723845627863169122324),(1216,76472675594872015193186460),(1222,9150274177279461875735),(1226,139102986248356),(1227,4685864854621132103700),(1228,74357498236005666696560806),(1229,36574359943351278141587476),(1231,70126220757663846895968406),(1232,74959230527714090794819604),(1233,119989097627488584571437060),(1234,1062977069301235887),(1235,8486403092793753395252),(1237,1116972980930379896),(1239,8052963399303364416785811996065796),(1246,76473782561661417514041396),(1253,106114952101918),(1269,299617157098853705378940788756),(1271,15237433991081509568537),(1273,36574286156389825233756180),(1277,3383639),(1278,3383607),(1279,2547993),(1280,35665599322623818879647764),(1283,1261055728110739476),(1286,35666780058377316552851476),(1287,10367601645863683375126),(1288,292182262238213492790557589521),(1289,1540282755446104086),(1290,11437512784544503603222),(1291,11437373172956055117855),(1292,12544308438262644121620),(1293,9003002018649833898131),(1295,7969952822025367494789),(1296,93091568025196665124397081),(1297,11363568183911840456729),(1298,130304208502836),(1299,130306355986516),(1300,10330559516384411435016),(1302,1139546511787262172),(1303,138551418126366),(1304,138546787123230),(1305,119307280253000),(1306,119305065267224),(1307,118211795820692),(1308,136350113136704),(1309,136347495432222),(1310,1391648023146627120),(1311,136904835055688),(1312,1121530462130389064),(1313,12654988898856275050516),(1315,36573474423088291454156820),(1321,2548021),(1322,3416405),(1326,139103792021700),(1327,9003074081740625051817),(1328,74357498236005668642955430),(1330,16980344893),(1331,16980287676),(1332,1108003719927292057),(1333,1135013217493262360),(1335,15237433991081509568534),(1338,2629943),(1339,136905640345652),(1340,16980345020),(1341,262470492037476332793191841836),(1342,16712106199),(1343,9334921796642577686697),(1344,136905573990583),(1345,100059920719903),(1346,1098995419684708499),(1348,1139548159443738805),(1349,3088693),(1352,16643973207),(1353,16711868629),(1354,9335025395928627650708),(1356,3416373),(1357,16980222140),(1358,139101979771037),(1359,10367592619970448998420),(1361,287227781813447336650000859156),(1363,69822882570179408582328452),(1365,855784546259771542),(1368,1693419988264484949),(1369,972895730300870806),(1370,139104194724048),(1372,1139532766012637389),(1373,139104194724016),(1375,131407076188334),(1376,139104060407987),(1378,1139538263033618601),(1380,968374537145335958),(1382,905329639316308104),(1383,972894631594893460),(1384,11437553318590417354790),(1385,136905708208297),(1386,1044959372659728548),(1387,74357940935341591244529842),(1388,11363716812595618291732),(1389,9187586568371679437001),(1390,1098981675453817005),(1391,6896623451315922874106832384335954),(1393,11363716799950899028004),(1394,136905708339413),(1395,9335151507164628623556),(1396,11437512784544503603238),(1400,136352327770232),(1401,75566866777478066511241399),(1402,3514711),(1403,2810167),(1404,3210116313280386637844),(1408,1535760461839237140),(1410,1099005867595505860),(1411,12617996332616766767159),(1412,130857454665901),(1413,16712122600),(1414,1400671166997774358),(1416,238045945298952),(1417,810733700538114069),(1419,841892318282227916376992153620),(1420,32947139699609123953328172),(1421,1098981675453816996),(1423,11363577185613537116185),(1424,7261870196599025378302320429162534),(1426,1139544861714432164),(1427,7379400237759766667285),(1428,1098977826827509908),(1430,4685855830930679390233),(1431,2695449),(1432,2353017031244464389915278764572680),(1434,756683907134595081),(1435,1139538264241578148),(1436,11437553313091718209561),(1437,2793753),(1438,972894630990479507),(1440,163279154626568),(1441,26297162157928486757777430),(1442,35062243352584858605109268),(1443,1107994922022486151),(1444,42041906573284947472839198518743957524),(1445,9224227824150620070042),(1446,11437373174605322436639),(1447,110514207752345),(1448,11437512780696078565398),(1449,1044959372659425413),(1450,12618104419006816870422),(1451,16980566236),(1452,10367606130769331109908),(1453,1044953874296258756),(1454,959366238378991749),(1455,1139532214645030940),(1456,8560262141533687939208),(1457,8191327264458348617881),(1459,11474406286437630132246),(1460,99517748904069),(1461,287228385649131817761157406740),(1462,16712007881),(1463,9002984003701568995476),(1465,163279154610184),(1466,89464347903039054343880729),(1467,2040009),(1468,7748766872050519959116362566647870),(1469,2040054),(1470,139104933036201),(1471,16980566204),(1472,103367843513964111937658905),(1473,2039991),(1479,1544748417559986184),(1480,12544348966810663952413),(1481,2150128559605231334346751075393563),(1482,117110136447123),(1483,16712122581),(1485,16712106215),(1487,16711868597),(1488,9076770979996205965510),(1489,1108005919353659590),(1490,972895730301067411),(1491,9150553435095270719608),(1492,1108003719927611542),(1494,869298644079460476),(1495,614092010897345138692159750264),(1496,314470321470415540720478142508),(1497,7261870196598804012851694345314342),(1498,1044953874296242312),(1499,16711606425),(1500,16712122569),(1501,954875284611965093),(1502,16912425025),(1503,2040024),(1504,2039961),(1505,73753072152125359902728340),(1506,136904633532440),(1507,1135024764445753439),(1509,16711999704),(1511,16712007893),(1512,2040039),(1513,1040435979809603759),(1514,83571273310232),(1516,15973556400),(1517,1134990677504892952),(1518,9076798004892840640662),(1519,1108007568553975958),(1520,103366240837765),(1521,8523251546600475107475),(1522,138548666638360),(1523,15385107025613780828228),(1524,1035937873579024425),(1525,138552693170293),(1526,16980590780),(1527,1035945576267300947),(1528,1135023662853726292),(1530,138550679904310),(1531,9076843046387410083975),(1532,136905574121655),(1533,124807187701924),(1534,124806717800596),(1535,1040432131183132807),(1536,2109625640725028683870277619466262),(1537,12618117933655130808342),(1538,136347831435329),(1540,1108016912255041711),(1541,9335183005420965167254),(1542,1040435979809628310),(1544,99517748945029),(1545,855784546394038422),(1546,12618036865012607426579),(1548,1135006070667681844),(1549,1135011022027219100),(1550,1108016365787996358),(1552,103367511472574634396368969),(1553,76169447826614099730939934),(1554,2040023),(1555,1130537662727880868),(1556,1139540462862368932),(1557,136904768413877),(1558,122060556402895),(1559,7379517371482253041727),(1560,1098981675319574661),(1561,262468981064678267941168398340),(1562,3394583752915957235732),(1563,3394583752915957219336),(1564,2150098843603716468584700197396484),(1565,9261373529272213880982),(1566,1261023840260128773),(1568,74961333785352945877303326),(1569,299617157098853683939135242248),(1570,76473561164703738397106372),(1572,287229897544285106193786150932),(1573,1139544860908814523),(1574,7261870196598804012843447135625254),(1575,981897982156210240),(1576,129757941997617),(1577,119860593524862),(1578,93696104730988573316341785),(1579,10921215642751927107592),(1580,1098981675453816980),(1581,1139542110049312935),(1582,108203214755541697383784486),(1583,9298127387684947132540),(1585,16711852215),(1586,108203214755541699262603271),(1588,1040450274668888260),(1590,1139516820879220884),(1591,1693419988130267219),(1592,207259619721224),(1593,10268688414),(1594,36574359997418661046566920),(1595,136354877857879),(1596,1139516820879220900),(1597,1139544860908814515),(1598,8781695141208057897161),(1599,93998336402091954316001318),(1601,99135754491495030974652441),(1602,108312969494662),(1603,1261048030589820948),(1605,968378385771700374),(1606,76170185763930494244798588),(1607,31433842382078812268691464),(1609,74356870862035935812698271),(1610,106114751381520),(1612,9334899274795613192332),(1614,9076843046387410460847),(1615,8783305932520772082984367411355686),(1617,614085362838499057492575682680),(1618,307041169708493860410606764060),(1620,959372835784401053),(1621,89464348038150891455676424),(1622,4685720713594532995080),(1625,1117012568382709880),(1626,1121531563521802409),(1627,117112082866324),(1628,1139548161054310573),(1629,886400735498763035597200875593),(1630,89464347790448513903558663),(1631,10330568524683177787400),(1632,2941239),(1633,2287643984011888607240),(1634,287229897544285106193786183705),(1636,108202698242201285109932073),(1637,959376134184804486),(1638,4990047236500344320192460119933062),(1639,8560262142083443769477),(1640,73752444949314404689027219),(1641,767589927709886204974876516390),(1642,2941209),(1643,7895918079571503816727),(1644,11437445232199360462895),(1645,9076653868811560542377),(1646,139102986346669),(1647,136905573982361),(1648,9187451443338951557268),(1649,1139548161054597308),(1650,16980590812),(1651,16980345051),(1652,16712007833),(1653,127557309145264),(1654,74357129233564152391721113),(1655,139102986404013),(1656,131404995559591),(1657,1121531563521925336),(1658,7785431306752970793092),(1659,136902688039065),(1660,4990042280206309504225034221305990),(1661,103367622112502831582208031),(1663,135805256892580),(1664,9003002020299101733012),(1665,16980582646),(1666,1099005867595309229),(1667,103367511432038389324898335),(1668,1099008067021627556),(1669,117110136520837),(1670,9076770979996407218326),(1673,74357424264358147099312296),(1675,76169742915970285777748092),(1676,16980582620),(1677,10810269458237556883522),(1679,103367511432038389123325971),(1681,120960574890132),(1682,1098999269787607188),(1683,2040021),(1684,16711491737),(1685,69520245214845237038596230),(1686,139104060350652),(1687,129757942980784),(1688,990910679707410633),(1689,8560113501852780404871),(1691,3088695),(1692,9224480056519031406770),(1693,9003002018649834406021),(1695,9076798003793396162710),(1696,9187528000683587739782),(1697,9002984002601856114884),(1698,9002898420463094104198),(1699,1261037034668236822),(1701,8560239617486827618436),(1702,968358042658701438),(1703,12581201908815595192340),(1704,990909030104211609),(1706,12618036865013211799574),(1708,1139538263033782441),(1709,1139529467276443796),(1710,74357719601440902302261449),(1712,1108001519562055830),(1713,1139529467276443844),(1714,1040432131183288470),(1715,13909376486572957155350),(1716,139104194527408),(1717,93091568137790504300855325),(1718,100617461989524),(1719,74357498236005667501957255),(1720,1067452079008948356),(1724,127556839121065),(1725,16980590805),(1726,136905708437720),(1728,16711876777),(1730,9076770979996205965462),(1732,93696437024583479422345241),(1733,9002984002601856114836),(1734,16711868569),(1735,1121499673456427156),(1737,972894631259308180),(1738,9076798002144061571207),(1739,136905574121687),(1741,16712007895),(1742,16980582615),(1743,9076770979996205637767),(1744,100617462030484),(1746,1261048029516054545),(1747,11363757332347545362452),(1748,7969930299079227113577),(1749,13872496543863465910313),(1751,1130525566757953671),(1753,11363716799950899027988),(1754,12214804599),(1755,981901280825409620),(1756,139102986444981),(1757,136353804632183),(1759,1040435979809603750),(1761,1139514621720789020),(1763,127006882062505),(1765,981897982155882520),(1766,959366236768223379),(1768,1693419988264484917),(1769,15237433991081979469849),(1772,1035941177416278183),(1773,1044931881915711621),(1776,591805464962424588981860171977),(1777,36574359997418661046566932),(1778,139103791849648),(1779,999917878961578119),(1781,1040451924943102153),(1782,129757941899301),(1783,11437553330685045162015),(1784,103367511418527590241263641),(1785,299617157098853704279294943254),(1786,1139516820879220905),(1787,1261055726500126728),(1788,130857387352233),(1789,2150158272886700134584118252052486),(1791,1071984268623061157),(1793,16711606441),(1797,36574359943365020157657108),(1799,136905774579814),(1800,3468379745757912309780),(1802,9076667379610442629270),(1803,933442456991607486040481513494),(1804,1139514072100151446),(1805,999917878961954963),(1806,139102181204144),(1807,139103791816880),(1808,70125113921483229197443096),(1809,1693419988130267191),(1810,1044931881915957381),(1811,64080447956958928911794201),(1812,15436030071),(1813,69517699208314365409640468),(1814,7822122094977765023765),(1815,954848886466486293),(1816,549710667369995835210221011076),(1820,8560329705974398263431),(1824,66498890031625530464845957),(1825,8117526774614708363397),(1826,11437373172956055117849),(1827,12618144951404268347417),(1828,113945538557681798851362836),(1829,89464348038150891925479432),(1830,1044931881915957285),(1835,9076766458802244731033),(1836,954875284611965077),(1837,93696104915640006664953897),(1838,93695551328666361425813529),(1839,31132127499062362404732936),(1840,1932073379146440726),(1841,1391641423861981206),(1843,15384967400829514850329),(1844,810742502202318997),(1846,626461740068109465145184551058),(1847,105557411479580),(1855,138546921807937),(1858,139101174407261),(1861,98960341893144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137a279c6bd0605 0x233446384a10bc2 0x235c183838f05be 0x1c64253865a8943) (w 0x16b437c86e907b6 0x191455d44df8b5e 0x2484374451d8b02 0x155e3558b248a6b)) (q (w 0x8fa250c1c50941 0x1a1c26f45bd856e 0x18943558bed1242 0xd8c3748d2e89bf) (w 0x172e2f0862509be 0x270a2eec6e90a39 0x25522fac5e109be 0x137c2d785ad0916))) (q (q (w 0x134c355859f0c4a 0x183e25083070bc2 0x178430783630bb9 0x178426f45dd860e) (w 0x26e44ad836d0c1f 0x128625083070bba 0x16bc2d6836d0915 0x1aac2cf862505d6)) (q (w 0x16b2245c5e11282 0x135431281e708c2 0x134c230c6ab0b3e 0x178423045dd8bc2) (w 0x122c2ee84488c27 0x1472224c4d3083a 0x4bc231451d857e 0xc744b945dd8a72)))) (q (q (q (w 0x279c2de84f302c2 0x24343298299053a 0xafc0d885810c4a 0xdb428e88cd12b6) (w 0x1074245844906c6 0xc1c2f084d30942 0x137c4df4161871e 0xc1e00189bf0bfe)) (q (w 0x24ea224c4df118d 0x71422444a189be 0x112618380050bc2 0x231c45d82b71c41) (w 0x24ea28ec0050bc2 0x71428e45bd9c3e 0x142f2844906c6 0x23a224c161071e))) (q (q (w 0x91a047c1910122 0x1a1c56f42478892 0x189453c8bed0a96 0x178c00244498d56) (w 0x5860b08247071e 0x28ea123c6fb1695 0x137a1c7c0e1132e 0x31fc18744df8bfe)) (q (w 0x244228ec6630cbe 0x12cc70e4617836e 0x1ade1b186e90c7b 0xc1e00189bf060e) (w 0x26e2366c4df12d9 0x1bc62f2822105d6 0x1426982df0c1e 0x1c7e26f89548c1f))))) (q (q (q (q (w 0x178434c84bd0891 0x300c4138a55000a 0x32c63686cd0242 0x2832224c60f0e3e) (w 0x137c129460f8d7a 0x1124307811b04a7 0x11242be82528893 0x12129c0050bea)) (q (w 0x94c1b686f10b96 0x1282129c00509a6 0x112612980050bc2 0x4c00680111025) (w 0x196c2ad84a90943 0x137c6f2862514f2 0x142f08449057e 0x60e09081828893))) (q (q (w 0x11260b08449060d 0x142f086e90b79 0x172e31e89548b7b 0x300c417874f0e36) (w 0x18f44b645f58242 0x1745c78c028c1f 0x183c555823f0222 0x1894329829d0532)) (q (w 0x2c4c00285e10bea 0x1b3631e89b88beb 0x1af43d886150049 0x172c180837f000a) (w 0x189432986450d9a 0x9600285e10e3a 0x134058863d0115 0x824555823f1c4a)))) (q (q (q (w 0x1894307865b0a72 0x17840a785f5004a 0x1f1c1724025800a 0x16f415b80248163) (w 0xd8c1b8833f0b02 0x96129836d06e6 0x61c3bc882108e1 0x1c6c3e287cd13f6)) (q (w 0x1a6435e84bd0592 0x11c631e89c2830f 0xb9440089f10945 0x2aac08886990d7a) (w 0xadc23844a38a72 0x941b182531296 0x960b083070892 0xc0b0838f12c1))) (q (q (w 0x10942118a4684a7 0xc1e09080050312 0x1f4c21586150f85 0xc1c391871d1c8a) (w 0x1b0c25e80e10592 0xc041bf81210d32 0xe3e3228580860f 0xafc211c4610ca6)) (q (w 0x1784380895b144a 0x25cc31284228893 0x58c1164423857e 0x108c50681110236) (w 0x178436184f109a6 0x1424585e3000a 0x29e22dec4d3083a 0x172e312865b0b2e)))))) (q (q (q (q (q (w 0x172c2c086450459 0x15f415f86250ca6 0x112407083070b7a 0x142f085e30916) (w 0x10740b084d304a6 0x88c4f1422d804a 0x10740c4874b0042 0x1d4361814f09a6)) (q (w 0x15f451d42238242 0x58401280030446 0x14e429a83bc8447 0x94e63c836d03d2) (w 0xc116822312f2 0xc1e0f286ee8447 0x88c4a3805f0bc2 0x1abc012841d09a6))) (q (q (w 0xc4f4822d06da 0x134c183848a80bf 0x17841b686af083a 0x94116805f000a) (w 0x17c00189f680bf 0x178c30989e68447 0x9420e805f0916 0x8b62698223000a)) (q (w 0x384180837f030d 0x128c1048e4c830f 0x160415b81870846 0x8b419f837106c6) (w 0x17840b0844901c2 0x107402f848b0bc6 0x134c1118005004a 0x1abc1b6830680bf)))) (q (q (q (w 0x142f0848b00be 0x134c012841d0446 0x1be43218c4e804b 0x99c23d8bed0ca6) (w 0x16bc22d85ad04da 0x262435586250b3e 0x17e2f082210bca 0x263c4a784f30499)) (q (w 0x7a0b0c0250006 0x159c627401f880a 0x119c31e42238ab6 0x1402f89351242) (w 0x94001898f1306 0x178c2308988845b 0x1784269822d083a 0x263c002805f126a))) (q (q (w 0xcba116c0250006 0x3a2126c989154e 0x3a624382b10412 0xdd42598abf0ca1) (w 0x16e407482551306 0x5844b38873049a 0x8b42f086250f36 0x17c49a88c1010e)) (q (w 0x260c001898f000a 0x4440d240e9804a 0x126424e8901168a 0x33942a58223132e) (w 0x194437d8333066e 0x189431e84b308ce 0x142f08699097a 0x3840018025131e))))) (q (q (q (q (w 0x24d44a7898301d2 0xc4c7800500be 0x2602074c22d004a 0xfb423984790dea) (w 0x167c26a85ad03ce 0x178c4c486250d56 0x17c49a85e1083a 0x17c074899280bf)) (q (w 0x134c001898f000a 0xf6c573405f804a 0x586253816681d3 0x313c32284a70ca1) (w 0x2fb449086f904b2 0x10bc1a041678c4a 0x170432286510ca6 0x225c2d683db02ce))) (q (q (w 0x17944c189890b3e 0x189435785e10bd2 0x316c21a846e82cf 0xac44c186530cb6) (w 0x26242e083650bc6 0x16bc343859f17da 0x59c49a81e50656 0x263c00285e10c4a)) (q (w 0x17c3578003004a 0x963218c528007 0x194202fc6431ab9 0x99c32d41678c8e) (w 0x116c13685ae8447 0x1aac33f868117da 0x340c116c5fd0c4a 0x116c11185ae849b)))) (q (q (q (w 0x1c4c2af86871966 0x17fc31286ab0e2e 0x116c13385ae8447 0xdf41998d128657) (w 0x33945f6856b04d2 0x1a04343868f0b3e 0x12cc32882930656 0x17fc31286ab0c7a)) (q (w 0x93400183af137e 0x32cc0b38884865f 0x1a1c672856f0abe 0x88c1bd848708b6) (w 0x88e2ff86250d56 0xd341028b6b1221 0x88c479816f01ca 0x26fc001832f12f2))) (q (q (w 0x88e12689610d42 0x1bec197cc9d04b1 0x47c3ce43418d0e 0x1b0c25e84fb09ea) (w 0x11ec5dd43758336 0x2fb4343873d0b5e 0x108e2fe86250d46 0x278c43b863b1975)) (q (w 0xf442f085ed048a 0xb940e985b50b5e 0x1d3c423880505c2 0x136c4118819103e) (w 0x19bc47980e5069a 0x23e42b589f71522 0x2fb453c86870a96 0x1a844d489e9097a))))))) (q (q (q (q (q (q (w 0x91631286ab0006 0x286429e85791949 0x1f344fd882109ea 0xf441e980f50f8a) (w 0x10d63508701097a 0x1943a7889110ed 0x10d426e8b311046 0x10d600186a1097a)) (q (w 0x10d407081bb11a5 0x17842f689e307ea 0x27dc548868708b6 0xdec2438ce504f6) (w 0x26a44f4817f0ad6 0x91419f86250d56 0x88c1268961128e 0x11262f68d08886b))) (q (q (w 0x278c2f383f508a9 0x7540eb88470892 0xb2c5a4881903a6 0x1c3426d866f059a) (w 0x27a425e854b11f2 0x1aac00186a11352 0x7f222ac2450c4a 0xb2c2e48b3100da)) (q (w 0xfd4424866f059a 0x278c2f0892d0ff6 0x30a422485af07a2 0x1bec1be825b04da) (w 0x12f422a8ce50d0e 0x1a844d489e9075e 0xcfc31286ab0006 0x258447980e5048a)))) (q (q (q (w 0x9344a384351522 0x1bec2fd406d8446 0x18c42b7871083fb 0x1c44343845a8447) (w 0x93657b84f8848b 0x7f638a81fd0e2d 0x1b1c610425b890e 0x1156199837c886b)) (q (w 0x2cda1d5c2170755 0x16d2096c633025a 0xb2413b446f84da 0x96e2b5825a88e7) (w 0xeaa173c1d505cd 0x151c26843ab8daa 0xb6c579833d018e 0xab609582ac818f))) (q (q (w 0x37aa04cc47f0131 0xb545ae447f8a2e 0x128e28a8b62890f 0x1a52268c2d51821) (w 0x17fc1a144f38a1e 0x7e2fb801e8687 0x388a29ec6b30ad9 0x1aac26a45478d36)) (q (w 0x157e362895289ab 0x36ca221c6b30885 0x1b5464e456d8d36 0x17e2fb805e8adf) (w 0x30ca111c6ab0445 0x130c6f84579878a 0xf061e087348987 0x392a2dec6a70dc1))))) (q (q (q (q (w 0x1a6c6d545cb8bca 0x17ee36b87aa8beb 0x1ffa307c6c91cb5 0x1b2423546138786) (w 0x96e355825a88d7 0x66a30ac6a11c91 0x1a7c023419b8786 0x194e33a8744808f)) (q (w 0x1d5a101c6b30405 0x1b0431c412b8256 0x45e2fe81168c73 0xc0a05dc6cb0175) (w 0x1b2428e43038d86 0xc1e35983068a3b 0x27ca347c1ff1899 0x1b2c449469581b2))) (q (q (w 0x58e2fc81628d9b 0x1f3a230c60108c1 0x169437245f98d92 0x1c44292868309ca) (w 0x1a8c5cb867f0ac6 0x1bbe355877e8dc3 0x1a3a378c0db132d 0x1d465f468f8d92)) (q (w 0x340c34081168deb 0x962386c41d022f 0x134c08b471d8526 0x1cd6038815c8e3f) (w 0x1d163b782b10cb5 0x183a3a5cb77118d 0x1b444a8475394a6 0x187654c861c8eaf)))) (q (q (q (w 0x134c3accb77022d 0x248419b81a48edf 0x221400b849d0932 0x159c3cd865108ce) (w 0x1ebc312863d0ab6 0x265c48881ad0752 0x17842598ac5075e 0xc13189790032)) (q (w 0x2584469806d13d2 0x663b789f70ede 0x1dec0da8735115d 0x1ebc2a58a191046) (w 0x25841d786a1035a 0x26fc469800300da 0x234c4d0876f0032 0x98e0d880198ede))) (q (q (w 0x12f416985b70351 0x58c24a88b88353 0x10d20b1cdf91b8e 0x26fc0b189e312d6) (w 0x1a8425e84f10352 0x644bc857d1522 0x24444fb830300da 0x663b7896104c6)) (q (w 0xb241c581290d99 0xea406382588353 0xeac44b85c10682 0xb54357859f0daa) (w 0x98e4f185ed018f 0x2fb412c8687112d 0x194414985c11242 0x12cc31e86250bfe)))))) (q (q (q (q (q (w 0x321c4a343ab8032 0x98a366c8d30b6f 0x13c427c84350222 0x10a2131c4bd09a6) (w 0xfd42f38c1506ea 0x5c063477f80ea 0x278c22481ed0bda 0x201413185750efe)) (q (w 0x1dcc3bb891113f6 0x13c44a386cd132e 0x1abc4d489e909a6 0x25e454889f70032) (w 0x234c31283ab137e 0x42447140178ede 0x31e0f281b9132a 0x191c32b853f1825))) (q (q (w 0xfb444285b50952 0x1a0467285670ab6 0xd941bb82951816 0x13444738e190b82) (w 0xeac31280c7002e 0x25e400c86af09a6 0x384446940178ede 0x32063c76f002e)) (q (w 0x67a131c4ab094a 0x27ec32e811506ea 0x15d4503877313fa 0x27a446980c70242) (w 0x5c1c68a911352 0xeac4df89f70006 0x19142e040c78ede 0xfb4258847b0ca2)))) (q (q (q (w 0x167c22485ad03da 0x67e31286af0bda 0xdd64118c9f1031 0x137426d854f04f9) (w 0x18e44168375024a 0xfd42f381fb0256 0x67c4a388f313c6 0x12f426986ef12d2)) (q (w 0xe34548801913d2 0x26fc4fb8003002e 0x4ae3b780c70756 0xc2c1baccc10b91) (w 0x278c1fa85e703f6 0x197c377819f128e 0x134c063812b0cc6 0x5c1c68a910032))) (q (q (w 0xeac4df89f70006 0x5dc19e40178ede 0x31e3a887728033 0x7c0b0828f0435) (w 0x70c457412b8bee 0x19bc5a143ab8556 0x69e09086cb034e 0x237223dcb27118d)) (q (w 0x37ba29fc8bb01b6 0x1b2c2be8129049a 0x25a400d8168849b 0x7ec2f38c008037) (w 0x15d40cf88ee8aeb 0x36c0908b7708f6 0xc1c684bd09a6 0x15d4386874a8aeb))))) (q (q (q (q (w 0x6c4b480a90a7e 0x6e036801709a6 0x134c00d80b7022d 0x15d610389648037) (w 0x1e243f181810339 0x184a0c0c7d713fa 0x22bc0d084ff013e 0x1f8c0e1878713f6)) (q (w 0x1cec3d983510766 0x7e40fd81f3059e 0xeac0c08def123e 0x15f44a389a913d2) (w 0x258204fc3990252 0x234c01080e112d2 0x2eca0c0c01b002e 0x20bc41587d91096))) (q (q (w 0x53c00d8204833b 0x170470c41a18302 0x25e432888e70526 0x17fc31e89230966) (w 0x23cc31289bf013e 0x27e54889f712d2 0xa8447184a90cad 0xcfc60583b319ca)) (q (w 0x134459482f911ce 0x81631286ab05aa 0x8144bc81fb0499 0x212c4458b790c6e) (w 0x20bc4158af50fda 0x278c2f383f5086a 0xe4c04f841d033e 0x38c06989f70afa)))) (q (q (q (w 0x12f4269896911e6 0x6044a380170196 0x1b400d81a11222 0x19fc4de401b8006) (w 0x15ac380852f0dba 0x38405585e106b6 0x1b6351801b002e 0x134c3808a250e89)) (q (w 0x1b41ad825b0ad6 0x6c07080ab0bc2 0xc0c132406d802e 0x22f41ad81ad11ae) (w 0x742f08bf904be 0x6c001806d119e 0x6c35480170d46 0x1b600d83890e3e))) (q (q (w 0x234a04fc6350019 0x1b400b80e10f72 0xcc2069c06d12c2 0x34c00d80170196) (w 0x84377801a81c7 0x1b4069801701c6 0x252c2f289e6802f 0x252c2f484708037)) (q (w 0x5c00285e10656 0x1b635586250b3e 0x19fc37c805f18a5 0x38e21787f881a7) (w 0x1944388855b0049 0x67c1ed84b301a6 0x6c2cf806d0b5a 0x5c00285e109a6)))))))) (q (q (q (q (q (q (q (w 0x116a036c6250d56 0x34e2cf844904da 0x5c001872f00d9 0x3840dd88d680db) (w 0x6120c0c9650aea 0x159c1f687190966 0x79c21687af0ab6 0x134c2cf84490b5a)) (q (w 0xc1d780050bc2 0x1894355806d002e 0x50e0a1883e830b 0xcdc24c8173034a) (w 0xea4325849d1242 0x2b1432882b108ce 0x270c259879b0c7a 0x46c5a241738c4a))) (q (q (w 0x1ebc46b854b0343 0xac455f825b05a6 0x270c259863d0ca2 0xebc34c84bd122a) (w 0x178c0b986250006 0x1784036818513ce 0x5ce0c08017000a 0xb4c47b816f11ad)) (q (w 0x19441588abf04b6 0x270c4be84b30c7a 0x5cc4f385e30c4a 0x178403681850006) (w 0xc3978017000a 0x5c001883d002e 0x170462582588007 0x4c482416f8d5e)))) (q (q (q (w 0x4c00683ce82e7 0x1a1c5f681090022 0x265426a855b0ace 0xe036800303ca) (w 0x106c0b281bb0219 0x426507815680db 0x29e20c0c6f90e21 0x6162f6862501a6)) (q (w 0x69607884cb1529 0x2d4c102c03709cd 0x159c6db425f87d6 0x17c456a42658ab6) (w 0xf942da43318b3e 0x14e219bc6ad0c62 0xa4412c43518c66 0x84436a85a08713))) (q (q (w 0xafc033865a885b 0x158c2b588ea885f 0xd141aa87b4886b 0xb2e16582e888e3) (w 0xf9400880130791 0x484188449d87d6 0x1cec09389ae8623 0xe5c0f98ae889ab)) (q (w 0x168629c846289ff 0x1b92309c6ab0891 0x1f1c2b645bd8b7a 0x359c6e8463582ae) (w 0x18e616485e503f6 0x13e4509866105d1 0x1dd43b98a9913f6 0x17b406946a982ae))))) (q (q (q (q (w 0x39843eb40d38c4a 0x4a45868a168d9b 0x191412c46ef8732 0x147470b86da8e1b) (w 0x22bc03889be8a3b 0x18b413486568e33 0x4a409088b68e3f 0x55c3338b588e8b)) (q (w 0x41c27646a98d52 0x4c0068011079a 0x1d463568631093a 0x572304c60915b5) (w 0x1dbe06c80b18162 0x339412586f90939 0xc3c33683748eff 0x14b42de43759686))) (q (q (w 0x69c33883748b7b 0x13b406580f4834f 0x39a427647938d5a 0x1ba414647958b6a) (w 0x12a4146c3630b02 0x1e543cec49d06c7 0xdc434386890df2 0x18942b18d2d0e22)) (q (w 0x16dc4df479f8d5a 0x1e8e03a8df68b6f 0x1cc46b81c31165 0x1e4c1e8842900ea) (w 0x21c4437874f100e 0x270c34d83f50db6 0x25044b2894b13ce 0x1a2448c86ad030a)))) (q (q (q (w 0x227a3d5c56319ca 0x1d403988c10386 0x201c3c983d10852 0x1b6c438886f0e9e) (w 0x26244c1869b07ea 0x1eac397894f126a 0x246435681851282 0x1e4e2b18ce50d12)) (q (w 0x25e41d98a750c1d 0xa44488831f0726 0x195c0d682a1051e 0x96424e86470952) (w 0x251c19f837d0f2a 0x16da148c98f12c2 0x1d406c8429165e 0x12642cc852711a6))) (q (q (w 0x22141e884a90e3e 0x9b447983371852 0x179c1fa829106f6 0x25844fb89e3137e) (w 0x1be448c8793128e 0x19fc34386890df6 0x29e40c28ac11522 0x1e7c2b1862519ca)) (q (w 0x15f408441858d5a 0x19442d482fa8213 0x13b424e84a90c8e 0xf4440542918d12) (w 0x1124614877713ce 0xa4406582f102ba 0x270c0b785e900ea 0x3374356894b11ae)))))) (q (q (q (q (q (w 0x29e437c86251582 0x339434489191aa2 0xad40e4437b8ac6 0x191c2cc86570b16) (w 0x30a462784e30952 0x5bc14882f1066e 0x14f4356837b0e5e 0x1a1c3128ac119ba)) (q (w 0x354453c836d0df2 0x158c0c28ce50d12 0xf442f0880a866f 0x30a42d7877713c6) (w 0x32c17885b70892 0x26fc0b780750522 0x246419b894711a6 0x1a1c34486f91aa2))) (q (q (w 0x18946728a791582 0x1ab40c2856319ba 0x7f62c081fc830b 0x962148c4a7087d) (w 0x1bec0c58467134a 0x62e30086250d0e 0x1bba19bc0d90ad9 0x62c3bf437b8afa)) (q (w 0x6140c5c56319ca 0x69e09081a6830b 0xfd40d344e383f6 0x2f408341a783f6) (w 0x148c25585988a7b 0x374c3b98df68b6f 0x1e4e2968a808ddf 0x1c542d286891ac5)))) (q (q (q (w 0x16962b186ad1a5a 0x1ab424e87511889 0x441e647518ac6 0x69408086890446) (w 0x158c24e87511ac6 0x6163708184834b 0x5ba0d3c6cb034d 0x179c0d3416f99ba)) (q (w 0x88e08b89cc834f 0xfd427181c51191 0x24f44da85e90d7a 0xbaa271c1850006) (w 0x6dc484419f833e 0x17a434d86950ea3 0x614001893d136a 0x39b405e8e188d2b))) (q (q (w 0x1a544ab836d18da 0x138c4b781c51192 0x257c475819f138e 0xc0c289cd0c4a) (w 0x1a5639789d089c7 0x2734271879f930a 0x1b72271c003030a 0xa4c2e0822d0b2a)) (q (w 0x994254865b0ca2 0x18942fe8d190846 0x61400184e30d56 0x9940c08db68847) (w 0xafc6f2865b0952 0x60635586250c02 0x1e7c0c284230006 0xc11181850006))))) (q (q (q (q (w 0x1adc26f4223830a 0x2732271c2230847 0x138c4c2869516ee 0x61611181850006) (w 0x116a0b0c5f702c1 0x29e4343837106da 0x962111c62519ca 0xf1427a42b5856a)) (q (w 0x370c3b443c38786 0x116e10c8dbe878b 0x48e4d7812309a9 0x1102034c0691879) (w 0x268a26ac0870c0e 0x1ff43d044e3824a 0x4f609e81428d2b 0x270a0a1c00d0799))) (q (q (w 0x255235bc9e70bc6 0x1e523b4c95b0bc6 0x112c49a446f88de 0x1e5607d8d4a8897) (w 0x30a23cfc03303dd 0x14421b47a187a2 0xedc66d47ab8882 0x1ebe34886830b02)) (q (w 0x347a3d8c0d91bc5 0x1042e444c5898a 0x17261cf8b4a8083 0x2032304c6a70c11) (w 0x1ece008800d0026 0x1ed6263850f0a05 0x1e5a3dccd610a0d 0x33dc20b47978e5e)))) (q (q (q (w 0x14246cf84930ba2 0x19f434886e30a0e 0x148409d86d70642 0x367c2498d408ba3) (w 0x19ec43285070a12 0x174418a8cdf0dca 0xc56290813b0dae 0xc54191867d19bd)) (q (w 0x27a218ac13b0dae 0xc564ba83150f2e 0x1692290cc090cad 0x143c30f855d0f3a) (w 0x31c436d455d8c4a 0x1a642e8c0db0b4b 0x17842ae89c90dc7 0x22ac03881c111e2))) (q (q (w 0x11822aec9bb038e 0x250c4ef8df9071e 0x36c2d285e90bc6 0xe3e4dd84d30d32) (w 0x27242b1818b0445 0x1c42ae86ab071e 0x71c0e088ab11e2 0xeec290438f9376)) (q (w 0x18ac38b8ac10b02 0x161c2c785830f66 0x37cc0cc44618dae 0x100c0888ccf0bc2) (w 0x27243d986990a16 0x158c2ad8567101a 0x118425785991c36 0x262c1c784b30a2e))))))) (q (q (q (q (q (q (w 0x1ae4395872f13da 0x6664678c2513d2 0x30721c7c5ff199d 0x127427244618c86) (w 0x27c418a81988a43 0x136a0ccc97513aa 0x7cc42a431595b2 0x139c3ca84e483e7)) (q (w 0x1e5609d83268abb 0x1e5e4e7887d1381 0x175c2ea80590435 0xba43e487088f3b) (w 0xd6434f80e50aaa 0x1f0e3628d888f67 0x1f26362857d1a0d 0xe963bc88210749))) (q (q (w 0x1a740728d4f1721 0x75c1ea8aa28f9f 0x1fd62ad8ce68fe7 0x157a3fbc1191bc5) (w 0xd2e4bc82c90696 0x27122afc185130d 0xb3406a47f9830a 0x71c44d40d58ce2)) (q (w 0x1dc35c85a500e2 0x1de180870112aa 0x1692166c059064d 0x1c5a3fdc6b900de) (w 0x8da316c62d06e2 0x1dc23fec23f0b4e 0x2a7a00bc9d9002e 0x44418f8153058e)))) (q (q (q (w 0x26d2163c5a1042e 0x4223b8c8a700e2 0xd8a084c6c30236 0xef21b1cbed0c4a) (w 0x100c28147ff856e 0x3640e088ec9003 0x202e35c89dc9007 0x1c5c61483710f3d)) (q (w 0x12ac1ed86310902 0x1e7c6988db68f3f 0x1a241b1480d8a2e 0x9942c384030a06) (w 0x1b5c3fa8517101a 0x203606c85a486c7 0x1a6c0e08e2d0b49 0xd8c4da85e900ea))) (q (q (w 0x27444ab893d0d72 0xd8c53e89cc86c7 0x61412989c51192 0x161c0d243638d56) (w 0x131c28784f31946 0x386c24d481193b2 0x13cc0d285870f6a 0x126e36b84c70a1e)) (q (w 0x17a440bc0750b49 0x1a6c40585a49033 0x232c40186e11022 0x200e3fa849b12b2) (w 0x204635585e10445 0x207e03781c71151 0x24fc40f88111005 0x158c3fa849b1196))))) (q (q (q (q (w 0xd8e0c2825306c6 0x50470a449b8316 0x200e16a8a7f1cda 0x6061b1849b0301) (w 0x5f21b1c6d71005 0x50419080c9073e 0x32636b82dd099e 0x163c1e5809f0e2d)) (q (w 0x145c28585070a12 0x126e2ca8cee813f 0x2ea46ec85870a0e 0x27e36b87f5013e) (w 0x27c344867b1971 0xc8470a8323076e 0x32436b89251aca 0x27e3fa81c1036e))) (q (q (w 0x200e1db8aab0b01 0x200c6718bdd0e29 0x27c345867d0d22 0xc5c3ff409f8dae) (w 0xcf415b431785b6 0x5ec3898351077a 0xc5c3fa81b70382 0x77c0148278862f)) (q (w 0x165438585030796 0x1ec21a8c6890b1e 0x22140118c530d72 0xd446774015802a) (w 0xadc1de85390632 0x52436b83170df6 0x6dc0e080c90d56 0xa7a18bc09f0fea)))) (q (q (q (w 0xf2c0068497092a 0x159c2c785950a06 0x123c23b800c853f 0x321a8c5030b32) (w 0xd461a885870c62 0x22c2c98da90029 0x26ac3fe85030d32 0xf241e5845708a2)) (q (w 0x5614f8d9d06a2 0x1804712808b047d 0xa7c56080150a2e 0x16043d78209063e) (w 0x52418b83b70776 0x42c064809f0222 0x7040db81c706c6 0x1b5c0c084d30fea))) (q (q (w 0xadc1dd8246802b 0xa464c409f8772 0x16542fd402983be 0x1a2c33e8ce30e2a) (w 0x524492820f1006 0x141424a865683bf 0x163c2ca85971b96 0x27c03387170ace)) (q (w 0xd8c08580c902f6 0xebc3ad818109a6 0x543fa828902fe 0xef429c80290632) (w 0x77c42c817b013e 0x134c1b1810b0192 0x5fc1d7875b0302 0xa63fa80150512)))))) (q (q (q (q (q (w 0x160410486011c49 0x21640bd809f0052 0xd8c08580c903be 0xebc3ad818109a6) (w 0x1fd400a828902fe 0x10bc2f085a4802b 0x1c403387170b2e 0x23b406d81c71152)) (q (w 0x276435c86990382 0xc4ee88cb1c06 0x26da014c0150302 0x604001802909be) (w 0x178411c4029802a 0xb9433381d30f62 0x55c3ba8a9905d2 0x19c70189d880cf))) (q (q (w 0x160440182090222 0xa4350833f0776 0x23b406d8df512b2 0xc00a88cb0382) (w 0x199c62e40158302 0xb94013894507f2 0x211c170832d05d2 0x1dcc4e98a99125a)) (q (w 0x1a840ae82c70eea 0x23b44ac8b1304f6 0xdcc1b685810a72 0xc4ce833f06e2) (w 0xc7c2ca8c7a8053 0x9aa033c3a310fe 0x19e03383bd0b2a 0xa4033849b0a71)))) (q (q (q (w 0x26dc0d786df0bc2 0x54465893f0eae 0x1b4454083010332 0xa60c080030d46) (w 0x32c0708c6d12b1 0xc40540678006 0x1aac06984de813f 0x17d42f289b713a6)) (q (w 0x1de4437809f0db6 0xc4ac86a1127e 0x12d41618e1c813f 0x1bc4548075136e) (w 0x2764129809f02ba 0x24fc46580670052 0xa60c08003002a 0xe8c2c08cef0a71))) (q (q (w 0x161c28b880080cf 0x74c3508b16813f 0x1a1c12985b512c2 0x30dc1e886330e26) (w 0x2a6452a80670a96 0x96c010815d0eea 0x14e4014818114fa 0x1aac03783a30b02)) (q (w 0x29ec1528cbc80cf 0xd144df83d304fa 0x130425f82e9013e 0xb8426d86710976) (w 0x1ddc54c8a550f52 0x120c0ae8c370eea 0x152c2b588e311e6 0x384350806f1352))))) (q (q (q (q (w 0x34e1e880f48193 0x1a2c135887f063d 0x24b20bdc715077a 0x1dd454c818101a6) (w 0x2582069c06f02ba 0x5ec19f80d306da 0x1b5c0c081c10042 0x19e03380291b3a)) (q (w 0x19c064825312c1 0xc040c080030332 0xa46ce88af0dae 0x544a381c70d56) (w 0xf32033c0291b3a 0x27c2578e1b199e 0x1b5c28b84a50806 0x94c17540c98b0e))) (q (q (w 0x3244df85e713c6 0x604269881111c6 0x251c46980670bc2 0x19e0148d9d002a) (w 0x34e312828d14f1 0x169459a886b1275 0x34e25480d282f7 0x57438b861d0ee9)) (q (w 0x252c629886b0c62 0x6be33386b911ae 0xb9449681d30f41 0x21a438b874f067e) (w 0x372c2fa863110e2 0x2b20efc8bb118e 0x186443883d10e9e 0xdc412285e10db6)))) (q (q (q (w 0x1aac34c8717067e 0x6bc1ad81df0c4a 0x34c0e3835b0d32 0x94c0e080670fea) (w 0x1da056c181002a 0x22f449889550bd2 0x42c1ad80ad00ef 0x19c34c84d30382)) (q (w 0x2b60c0801504a6 0x42c033869900ed 0x2b42b5835b09a6 0x1de0c0801504a6) (w 0x29544368c6f09b5 0x34e34c87a70f52 0x266c3c8835503b1 0xf4c33884bf101e))) (q (q (w 0x295426c84db07aa 0x6be36d88690c2a 0x24ec49b84830d72 0x1a6412e88dd1296) (w 0x208c03a8b1083bf 0x199435c84db1386 0x67c46642458d32 0x7d411882810b8e)) (q (w 0xba43dd806508e2 0x19c433684bf0af2 0x75c26c84db07a6 0x18543a78a55108e) (w 0x1b6c438886910ce 0x372c45a86b90906 0x73446b88bb118e 0x134c24580d30d32))))))))) (q (q (q (q (q (q (q (q (w 0x71c122817a80cb 0x1dc245806503be 0x152c2b3856b06b6 0x134c3fa8253015a) (w 0x5418080030332 0x1960c080670d32 0x218203bc5670f3d 0x2d12056cc530ff6)) (q (w 0x27c2a581110976 0x34e28b8d310a16 0x1dc06980ad04b9 0x543fa825306b6) (w 0x19434c80290dae 0x7040e380670302 0x34e037815a815b 0x2cc1e486ed18d1))) (q (q (w 0x145c0088013001a 0x6062b3813282f7 0x67e2f085e502f6 0x3240cf818104b9) (w 0x19c00a87f50bc2 0x1da033c02900ca 0x56032801504a6 0x546e585ff0191)) (q (w 0xa40328067015a 0xa60e280158fea 0x1b4c281868d0bbd 0x19e69b8ae880cb) (w 0x105a03bc68d0a05 0x337a056c48f0022 0x12c401141818d46 0x77e33a8a2c833f)))) (q (q (q (w 0x30ea0fac5890295 0x1edc38842458cfe 0x52a123c24503be 0x5041e442538012) (w 0xd6419b426b8292 0xea40a3832084f7 0x12746a142818dae 0xa3635884a10513)) (q (w 0x362a14fc35705cd 0x2d4a152c67d0d22 0x3492163c1ed17fa 0x140a081c6b50206) (w 0x20fa173c3cb079a 0xc4b742eb8e5e 0x144c3431792e2 0xcb616d86e88633))) (q (q (w 0x2a644fd8a231aa9 0x3640ab87750ee6 0xd4629d875c866f 0x1cf21b1c18512b1) (w 0x17f435285b31ae2 0xf56312861286e3 0x1b6a217c6310b69 0x17fc56a44718bca)) (q (w 0x126e5c18842892f 0x2aca081c5650205 0x28a209ac51b026a 0x143c27244a180ea) (w 0x1a9c2b284e4894b 0x15e62c38d94895f 0x27d22efc5831b29 0x27d22fdc0030d3a))))) (q (q (q (q (w 0x18763968613830a 0x8da318c6b51a01 0x3ec2754633841e 0x4bc09b88408ccb) (w 0x107451f8b6c826f 0x1b461ac87ce8ceb 0x1c2e00184bd13f2 0x16f64b285bd13a1)) (q (w 0x8ca389c1e512c9 0x103c23042339682 0x110425b88b288c3 0x124225bc05d00de) (w 0x99e127826704e2 0x12464f38e0f19e5 0x1a9c24881a71481 0x1d5e4a589d113ee))) (q (q (w 0x25f23aeca9313b9 0x235c3ae87571502 0x1a9c2de87130a4a 0x383a2dec9d113ee) (w 0x279a389c2ef034e 0x131c4ee81a70bde 0x14943538ae51786 0x7423abc94b0e26)) (q (w 0x7ec4fc822f0d3e 0x169c13689e71a5a 0x32c01b81ef0bde 0x1c4c57287570bc2) (w 0x1d416f81d30592 0x318c4be41d19296 0x19d44e141d183a2 0x2d420e8c8d703a2)))) (q (q (q (w 0x7444fb45a783f6 0x81601d820483a3 0x99a2f7c3df1a95 0x17bc56742678bfa) (w 0x14b45e582668bdf 0xdd2133c2df03de 0xdd636581fb07ea 0x14b42b1820504cd)) (q (w 0x27f448f8c72840b 0x1a7c1a78ae30f8a 0x74c164820513f2 0x25f2133c1c51326) (w 0x124233ac6a70f26 0x1f1454189fd0c1e 0x131c5348ae3122a 0x2774177869f069e))) (q (q (w 0xc04102826713f2 0x14b40e289930cea 0x1a9c0e9894b03a2 0x14946c041d193ee) (w 0x4fc0a2883e840b 0x74410289f6828b 0x20fa0e8c9d10b7a 0xb6c12c426783ce)) (q (w 0x46473144919c2a 0x3852296c0d9050e 0x1bcc08889dd0dae 0xef41c083351a8e) (w 0x540bf82df0a72 0x270a2dec2bf029e 0x71c45983c70e6a 0x245415f85bd04e2)))))) (q (q (q (q (q (w 0xd6417287cd0ef2 0x3640a7801513f2 0x14b44be401583a6 0x560e98915002a) (w 0x2f436b804d0295 0x142c04f8439028a 0x15643768c53014a 0x29628884c707b2)) (q (w 0x17a42cf8e391295 0xf1e4e185e10d6e 0x160c24e8d4318a5 0x16f635884c70b0e) (w 0x17a41e382671295 0x353428542679386 0xf64052855918a6 0x1ef401b8511098e))) (q (q (w 0x27443588a3707be 0x1b6c3318c54814b 0xe844be8db5122a 0x27f41de83830a72) (w 0x57464787730542 0x2ef21d0cb1110e2 0xe841e3c99314ce 0xbc44a5826700ea)) (q (w 0x27440f281e901e6 0x2944e180cb03a6 0xb2471542f183a2 0x1bfc1ac897d0d6e) (w 0x41c29e89f91c36 0x16f42b2856311ee 0xe8627089650196 0x14f400784a91c61)))) (q (q (q (w 0x16640e083d9820e 0xf1c1d0850f0b7a 0x64c1ec43c7806e 0xe8428785bd0b32) (w 0x235c1788037078e 0xbc605281d113a2 0x2ef21d0c5bd0945 0x36bc0e289931af6)) (q (w 0x1454076883f0b7a 0x7444e8803705e2 0x7446ad8e7e81db 0x274426380ed0a2a) (w 0x124c24e42f18ece 0x131c37f85090a86 0x118424e43c78da6 0xf1c06186930a8a))) (q (q (w 0x131c35b82670da6 0x30e2d1803b0d62 0x99e0f280751295 0x14b434b896518ea) (w 0x15946ad88f713f2 0x36d435884e903a6 0x51448a826b12fa 0x2f0c06181110076)) (q (w 0x235c35884eb09d2 0x2944e180ed05e2 0xf664e881d1098e 0x124e24a84990a09) (w 0x9ec214826712c9 0x21c4437874f100e 0xfbc34b897d0db6 0x141447b89f90dae))))) (q (q (q (q (w 0x16f42b28d5b17be 0x30c1ec83c71c52 0x13a45e183d10076 0x274435884c709d6) (w 0x235c05289c301da 0x32aa052c1d105e2 0x143c05240c380ea 0x103c5d040a593a2)) (q (w 0x1ad466840ed8da6 0x2a14107883e84cf 0xbc62918b3c84f7 0x15418f8683196d) (w 0x1d44e182f1107e 0x24544f58df70196 0x7a40f68539027a 0x1af436d88710ef6))) (q (q (w 0xb540c289f90d2e 0x2944ee81e51296 0x20fa1e3c9d103a2 0x15bc22d853b150a) (w 0x7a40f6859f0a72 0x7941e385e10036 0x27440e886b505aa 0x167c216894a878f)) (q (w 0xbc44e186b70bd2 0xbc62f0883f017a 0x1ada1ecc59f1271 0x15c1ec801b159a) (w 0x116e2f08055009a 0x314c16d86fd0031 0x15bc02f862704b2 0x167c36a81511386)))) (q (q (q (w 0x252c00d85390bd2 0xec0f381eb029a 0x53c358845b05e2 0xd6417240198bc2) (w 0x1d3c1ce81eb81b2 0x74c0c289f910e2 0x6435e89651ba2 0x6dc0a6401993ba)) (q (w 0x23da178c0a5029e 0x7bc00ac1c1002a 0x6413682f1027a 0x274405283c712ca) (w 0x6dc00a401983a2 0xb45fb8088802b 0x6cc43e86d50b3e 0x24544e185e10036))) (q (q (w 0x21a437985f51ba2 0x7ac3e68a990ef2 0x6144fc86bd03a6 0x25941ce894b029e) (w 0x564ee8965002a 0x4f600d81e90b41 0x245403781b31165 0x7ae35e89eb0b4a)) (q (w 0x1bc178c1c71165 0xedc18e81f1045e 0x1eb40f580cb18b2 0x252c09e86db10e2) (w 0x27e434b86bd03a6 0x5435a89dd030a 0xc7429d827a827b 0x7740f185391556))))))) (q (q (q (q (q (q (w 0x6400a86b5027a 0x5605281d113a2 0x99a00cc48d0c81 0x14b448a413d8996) (w 0x74c0e088f7036e 0x544be81e512ca 0xd1c0f941dd83a2 0x2b8c14f80cf01ba)) (q (w 0x1f643a7830f050e 0x35c2067c2c90d2e 0x21f43588151005a 0x21c42fa89c307be) (w 0x259431c89e7019e 0x1af40e989b113e2 0x252c090818513f2 0x332c2ac8630819f))) (q (q (w 0x189c202840d18a6 0x148c1ef85ad18d2 0x6c2f489c30b3e 0x1a5c35e86db0bc2) (w 0x1ad44a5818513f2 0x148c25b815a83c7 0x17a44e181eb87be 0x1dec4a581210bc2)) (q (w 0x7ce06781e310e2 0xf7c265852304cd 0x4842ff81ea84cf 0x21c43bd894b13ba) (w 0x33e4ee80cf03c6 0x33c4e1807518e9 0x6144fc86970d7a 0x27740f9894b0242)))) (q (q (q (w 0x274400a897d03ba 0x264a00ac1d1014a 0x61400a80cf977a 0x560e880a513ba) (w 0x2944ee81851779 0x5446b876703a2 0x2960e280ce802b 0x28f42b641d1830a)) (q (w 0xaac1d0897d1506 0x70c1a689151166 0x259447b80cb0362 0x2ef417980f71ab6) (w 0x2774263894b0a4e 0x3de3b389d103a2 0x1aac1ea876d02a1 0x776350878483a3))) (q (q (w 0x27da0f1c5831a7d 0xafc11c41eb8e62 0x9ee2048c6883e7 0x1992179c2ef1771) (w 0x19c4023439d87c2 0x11b41e040478cd6 0x136405c806100ea 0x55c034815d0322)) (q (w 0x36c3bc874d1042 0x1a61ad8c3680c3 0x196a05cc62f10c5 0xe8625886270c02) (w 0xf0637684030019 0x25921e3c3e51b25 0x6144b1445b8e5a 0x128e1e0850888db))))) (q (q (q (q (w 0x258c2368d9d12b1 0x12de004810688db 0x1a20cfc4a9033d 0x35f2034c54b0ad6) (w 0x1d7c49444e194ee 0x25342928957097a 0x28c5fc89a70dca 0x25645e088bd08da)) (q (w 0x14462fe86a5184a 0x39a228acbf91299 0x18dc56a8acf1612 0x2234192872912ae) (w 0x2ce43eb87d915ea 0x272c09083990afa 0x22f423686eb0966 0x1a0429785151782))) (q (q (w 0x7ec3608bb90d06 0x17f428a81a712aa 0x2f0445e89310d4a 0x1444612895912b6) (w 0x14461b18c18864b 0x145636b814717bd 0x150e32882b30c95 0xef22a2c7d11671)) (q (w 0x150c32d432d865a 0x1bd459d8a188a87 0x25945e883248b7b 0x12b4675432592c2) (w 0x160429a45f58bfe 0xa2401145358566 0x1b4c23045818d62 0x18c6313815088c3)))) (q (q (q (w 0x1b5c6764639893a 0xfe41f9827c8c83 0xc94396894e8ccb 0x542376c46d0ceb) (w 0x4fc42e46f58c52 0x126428581c91bce 0xf04011843f05a6 0x1d8209fc5170966)) (q (w 0x1a343408363013e 0x18942ff86ab0656 0x1aac195868719ca 0x194204fc5ff0c4a) (w 0x1fd42b58567027e 0x1bec672859706c6 0x27c3cd82c108ce 0x18f42ff86250a6a))) (q (q (w 0x4fe0418cf4813f 0x1662195c5ed08c1 0x504191419f833e 0x19d21b1c6d705ba) (w 0x27e04f89630e56 0x1602230c6d90dd9 0x1266229844f098e 0x8a25bc00f096d)) (q (w 0x67a011c5830b0e 0x67e39589630ac6 0x1cac0cf87f512c5 0x11844b084990046) (w 0x11f41f640238a1e 0x9a41c44035806a 0x4340b2419f8666 0x364476410d80ae)))))) (q (q (q (q (q (w 0x10346b741659196 0xa7419342698daa 0xe2636a8217109e 0xcce16a833305f1) (w 0x30419980c51819 0x2f8c62c40c18d66 0x30434983390676 0x1acc16a859f0daa)) (q (w 0x85c68282588183 0x31606086b30b3e 0x31416a80bd0645 0x9d417e43338daa) (w 0x118635981e90b5e 0x30406283331332 0x30616a859f0daa 0x7b4221844d16d1))) (q (q (w 0x1c942d640c58d66 0x170431283410e2a 0x86449c80570712 0x1acc16a86d504d2) (w 0x16b2199c59f112e 0x31419986250792 0x30435982d50b3e 0x252c2f489c28667)) (q (w 0x11f639589d08713 0x264224cc72b107d 0x9a41e445818e5e 0x11842d98039089a) (w 0x1acc16a859f03d2 0x2d1c49c40398182 0xb542cf86d50432 0x165e39589aa88c3)))) (q (q (q (w 0x20fc33ac83b1856 0x31419980c108c2 0x3412062c2d50b3e 0x2c1400843338d66) (w 0xcec34984c9093a 0x174c20a8057064e 0xccc12c86b305aa 0x1b54062859f0ade)) (q (w 0x165c41d433b8c86 0x118610c81ed002a 0x165e2d98b530791 0x134c3128c2b08c1) (w 0xcec2ed82190b2e 0x3142cf86b30182 0x165c64285ad0daa 0x167c19d85db0432))) (q (q (w 0x1b5406280c10d66 0xf2c0f685968677 0x167c2eb85d50432 0x1b5406280c10d66) (w 0x1934291843688c3 0x110c1ef83cb0b5a 0x314230833b04d2 0x31606086b30b3e)) (q (w 0xd042ea86750049 0x7a41e5845108ba 0x1a4c060859703da 0x167c16a80c5098e) (w 0x35ba19dc6b30daa 0x32209c6d50826 0x11861e483e90c86 0x114401286250ce9))))) (q (q (q (q (w 0x11842d985ad03da 0x85c01c825915ae 0xb5436a85db0baa 0x104c19d80c10d66) (w 0xcba10bc59f018a 0x16cc1f4800d15ae 0x1b5401c83cb03da 0xcec06086b305aa)) (q (w 0x85c207859f0826 0xfa42174039818a 0x30635981ed001a 0xbf201cc5ed0071) (w 0x31635981e906ee 0x1acc29c853b15b9 0x85e0a48bfe83d3 0x232a197c5890a19))) (q (q (w 0x16b219dc8c90006 0x12f43684413893a 0x104e3588412885f 0x11864e6800313b1) (w 0x972121c2430901 0x1bd212ec5590ac2 0x7da2cbc6b107be 0x572200c4010d2a)) (q (w 0x180c1ea464d81b2 0x34e2301c62502a2 0x7dc18746758d62 0x158444241f7861a) (w 0x2d9c18446938ab2 0x86a34ac4bd0242 0x127c36a8053052e 0x5a029c5d5021e)))) (q (q (q (w 0x1a642fd40178d46 0x86e2b18264821f 0x2a1209bc13b026d 0x162428a42658d6a) (w 0x3a635580e88a2b 0xb1a2dbc5610b6d 0x1b5c3ca42c7820a 0x133626685de8bf7)) (q (w 0x9ea257c525095d 0x1b5c649427b8a2e 0x7a61d181e88bbf 0x11c2351c029145d) (w 0x1a7c14f44718d76 0x1260248400853f 0x6721a0c67f0681 0x18940e8419d8d92))) (q (q (w 0x30e2f380c283a3 0x48a200c6c90a39 0x1ac42ae41238786 0x147634c85a48787) (w 0x11ba1bac5e706e9 0x39c3f9446f8d62 0x1a60a7806881cf 0x15764e085e313c9)) (q (w 0x17640f28d330795 0x25ca2ecc2d309a2 0x122376c96d0bc6 0x3844b140498912) (w 0x89c024448991aa 0x209c65f89291806 0x48425e80050eea 0x1c6c38384da8093)))))))) (q (q (q (q (q (q (w 0xc340248a9914aa 0x384164842b061e 0x12f436c810f0d7a 0x1ccc0f942278242) (w 0x167c19981e50536 0x1bfe37b80ce8deb 0x142f086f50006 0x1c4e0e286f68e0f)) (q (w 0xc5ed87258006 0x1ccc05288d68e67 0xc5f240a58006 0x27e4113897c8eaf) (w 0xdfc001896513e2 0x1d760018c18844f 0x2a64391804913dd 0x48458f87490f8a))) (q (q (w 0x1cac4bd404981c2 0xc3ae80490e93 0x14e41c340498b72 0x96416d86f7070f) (w 0x178400180490ade 0x1d7e20e80050b3e 0x264c12c82db070d 0x27e411381eb0ade)) (q (w 0x1b640e981e10ebe 0x107400285e10006 0x294383859f0b72 0x7ac0f98992870f) (w 0x89c001821113f2 0x107400285e10db2 0xe1c05287070b72 0x1d7e0018748844f)))) (q (q (q (w 0x27b4000842b03ed 0xb24130872b03b2 0xc35e8121030e 0x1d2407086d9021e) (w 0xc1bf875d0092 0x21443cc88530f1e 0x107400282210bd6 0x89c05287070b72)) (q (w 0x8440f986f68093 0xc1c382270092 0x28c2024c0050bc2 0x89e00180a58afa) (w 0x258c07281c111e9 0x189c121834284c3 0xcf40bb814c8487 0x14e419f8923064e))) (q (q (w 0xaec37482e503de 0x34bc0e986770cfa 0x14a21c3c5b10b5a 0xe1c31482590a72) (w 0xf442a58243008a 0x2a6452a84dd09b6 0x178425e810f09e2 0xc13089630966)) (q (w 0x267c15d88de870f 0x13ec27a8111178e 0x1bdc3958387104e 0x13c436c83d907de) (w 0x12cc25e80030d7a 0x17842b780390092 0x167c36a805f000a 0x4440528c02870f))))) (q (q (q (q (w 0x14e4001882708c6 0x16c40168088814b 0x13741e88b4f0876 0xaec16180a514aa) (w 0x19442e7826119e2 0x1b6408786f70e5e 0x178413484b3097a 0x1241c3859f000a)) (q (w 0x1bda052c0030072 0x5c42e444638006 0x12a0b8c6fd06c2 0x16140508913024e) (w 0x13d42a487631056 0xf5c1fe867b0fe2 0x8ac06a85b302be 0xb9417481d303ae))) (q (q (w 0x27b42f0833d067e 0x1bf429b8003135a 0x152c1e88a990652 0x12f426e84db08d2) (w 0x248c46a404b94aa 0x5e4489883b0de2 0x23d4170804b02ee 0x98429c822702e2)) (q (w 0x1af454c8463075e 0x9a420e86d9021e 0x258c024894903e2 0xc31380450072) (w 0x96416d86d500be 0x167c2b780a50c52 0x12e1c380050bc2 0x28649185dd08b9)))) (q (q (q (w 0x28446a86f31461 0x1bdc397817111ea 0x11412c804b0eea 0x258c05286270c52) (w 0x9a42b780390006 0x1b5402f80050bc2 0x1bda025c72b0b3e 0x2f62052c913036e)) (q (w 0x22c406ac6370586 0x1dcc44580d30e52 0x300c3358dd315ea 0x15f405d83991322) (w 0x48400186bd0e5e 0x162c20280528177 0x18c2093c4b30c86 0x2ec052415f87b6))) (q (q (w 0x12c4bd872511aa 0x12e00180491292 0x12a0bbcbbd1461 0x34c46b404b8e56) (w 0x2f640958c9510ea 0x1f643bd8b4d1326 0x245467d8129105e 0x252c4be81f10ae6)) (q (w 0x101400f8053024e 0x142f0802518a6 0x12c024859f0966 0x175c147879c804b) (w 0xb2436841278caa 0x27e44be896511ee 0x57c35982430ad2 0x12f4001802507b6)))))) (q (q (q (q (w 0x9602580490966 0x23dc26d83591601 0x4ae4fc89650aea 0x90c0e9854b0ad2) (w 0x17c62983db0686 0xc01280390daa 0x12cc25e86d9021e 0x9602580490b3e)) (q (w 0x237a023c0470da1 0x264c0b882590dd2 0x27e425986d903d6 0x17842cf856f0006) (w 0x5c60258025000a 0xaec050864d11ad 0x18843bd822b1a5e 0x11c4c988230256))) (q (q (w 0x23dc3988b910aaa 0xe4134896502e2 0x178425e86d9021e 0x1244a5859f000a) (w 0xc025802513f2 0x235c0548888804b 0x25f425e86d9021e 0xc4fc88f70aaa)) (q (w 0x28639887668093 0x9400189f90092 0x7044c940258096 0x4ae0018049977a) (w 0xc02580490049 0x23dc0548838804b 0x53c5de89930382 0x27e425e86d9021e)))) (q (q (q (w 0x1264be81290006 0x27e402480a111ad 0x2a444740498006 0x6c40d688d711ee) (w 0x27e425e86d9021e 0x25f402489150006 0x12e2f289e48093 0x7ca050c75f0091)) (q (w 0x1bdc4a4812983ca 0xc0c05d81f112c6 0x12f4001872b049a 0x29405dc0050bc2) (w 0x1ccc050872b0006 0x1cec21940498092 0x231403640a187a2 0x252426a85d905a6))) (q (q (w 0x23542f285311246 0x1b625985e113ca 0x1764169810d0835 0x178426984f10eae) (w 0x14012804908b2 0x2940dd8bd4814b 0x13c4269845900da 0x1400180250092)) (w 0x14b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,66527433515093),(3,12952256536),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,11073994836),(11,139104664338552),(12,1648386740300013614),(13,1035920281728655465),(14,6235476935654773530689),(15,127007486189734),(16,9150287705672744869909),(17,968391029953650740),(18,1040442022962061397),(20,16980123831),(26,116561655931021),(28,15503646901),(31,14905446628856175190060),(32,19608222563471558884526943829047427094),(33,1032478869355378396349382189109),(34,1135026966690889852),(35,4612172453921891459101),(36,905323588780482645),(37,9298194909241751183401),(41,4827787959671130988326630935019688),(45,1135026966892191868),(47,1108012517094449353),(48,1062187615950208848628499587097),(50,71939609662750368669941926),(51,13909376490421583519782),(52,76472712362200541656457224),(54,343042845502145391527638186203417808805912),(59,9076820523440800456902),(63,7969916788280344584325),(71,386578382959305066761281567924922548912145),(73,1391626030229389320),(76,130302598054029),(78,389300641935207681905832873525591345864708),(79,110512999227444),(80,3791394847026880089692596381216815180366790660),(81,16711753897),(82,66196104976193441873174552),(84,702645113209921557),(85,761165517469425716),(86,8486484173537817460935),(88,2213847999418284015624),(89,1035947774888738918),(90,87415469604880),(91,16711753881),(92,1044947826982125741),(93,497690283651999560723973005337),(95,1116958684661604383),(96,9335070434673412186245),(97,89464311009554755215458329),(98,1139510223473844372),(99,10367601624420723245078),(100,1044953324943122615),(103,138551351033977),(105,1261030437330010129),(106,110513871790191),(113,954878033323925636),(115,287227781813469854648137752581),(116,1139538264241840329),(118,1040450275608510671),(119,1098981675319402643),(122,11364333881070241357844),(123,756688858494476372),(124,2150158272886700134584116373004294),(127,99517748977797),(128,990910679572783237),(129,118211795656861),(132,4685864852971864662036),(133,954862087519273109),(135,136347294294101),(137,905329640121639048),(138,11437512784544503373843),(139,139104932757704),(145,983027758704023976658424029188),(147,4990062093292194452270971035762856),(148,1044941228570124454),(149,707134418850603093),(150,1139538264241963181),(153,1139538263839187145),(154,118210788843673),(155,824242854582845526),(158,972894630655205523),(159,950370032562618505),(161,8043730788922128744582),(162,968361341193584766),(166,963857191877664901),(168,134156258173124),(175,134155922415817),(176,127007486189744),(177,1040449175090028713),(178,7895909108658213396501),(179,1062977069368598703),(180,6715317487940734992405),(182,389329884951174371177438964367626783047694),(183,139102986346670),(185,65894058146376852752597022),(187,138546787590174),(189,8043748803320638677094),(192,139104932782233),(193,869294789479309335),(194,2072663),(195,36573216159650315363590169),(196,292182262238226977200959291400),(197,16980287657),(199,9076843046387410395302),(204,7181353014),(205,262470492369558262365773406226),(206,103669226418631032005124134),(207,12819341489),(208,287229897618175680123460853780),(209,19797950563),(210,76472601843936063990956184),(211,3800421132487614603289),(212,28412966877254317213392927),(215,90553729304086931517757192410486305815678741737873428),(220,103366375415977),(222,106113408417808),(229,139101979811997),(230,548888),(231,12952256540),(232,9335092949372880093353),(236,1315075283132653572),(237,83564897206296),(238,102770059001050325406097428),(239,139104798736604),(241,1108005919353659542),(244,106115691372725),(250,67405547363205976796840070),(251,6288274921542192697173355966676998),(254,1139544860908855470),(257,7416406362082459566212),(258,16711852201),(259,702630816807034901),(267,1040449723704950919),(269,139103053660244),(271,1035927981732978822),(273,9335151507164225872040),(274,130855374028969),(278,1139547611499757736),(281,31433842382078812268707848),(290,1130522268155822230),(291,76473265944738765915865238),(293,139102986469545),(294,4685864852973475381279),(296,105565935476894),(297,6715326495144419672197),(298,864795044384989340),(299,4021867631414518071340),(300,12483674284),(301,16979968157),(302,995412629463040040),(303,8560307184677793996933),(305,119860794826885),(306,117110606307475),(307,117111478722707),(309,968382234062151812),(315,11363577191111095369757),(317,127008023060676),(318,262470492295739760873408970758),(320,968374537145385119),(322,11437512780695877312527),(323,11363739315200122454036),(324,73752518749803148616515789),(326,65894427121819315724681288),(328,8560262141533687955592),(330,1107986125795221654),(333,106115422920873),(335,11363757328498919055401),(338,972894631259168916),(340,609136019684333936175377432744),(342,26297162171439285639913479),(346,102266461061265),(347,106115355779241),(355,127557644492933),(357,11363716799951167463444),(358,74356280566225577106915463),(360,127006747828393),(369,1121512868871053481),(370,1387141674136010772),(371,74357129233564148096352388),(373,657599221734514753),(375,136905774579798),(376,12953042960),(377,136902687572054),(378,103366241058964),(383,1107989974220185750),(385,4685864854622742945823),(386,139103791775908),(387,8560244123286015221929),(388,1396149973036613654),(392,819741999438700567),(393,215426352397781691466688806934),(394,841892318282227916377462054932),(395,1139528367697477686),(396,7896071221203576725568),(397,136905573720233),(398,104465886920854),(402,106114952658996),(405,15503909071),(406,869299194305110195),(407,9076766473646993825942),(408,127007888842916),(409,127558516908205),(411,255041944922882352690147565590),(413,1139528367697231896),(416,9335183032362355581100),(417,13758963876),(420,864726314840686608),(421,5030488230267736517742854200860694),(424,9002880402215824334996),(429,810733705034899477),(430,9150337241971252297848),(433,118209782268051),(439,287229897544375161693055123464),(440,9187496469987362930820),(442,31133049917338539434254358),(445,4685864846376405737503),(447,1491011),(450,139102113833117),(452,900812292907540585),(455,972891882211819653),(462,73752444949314405024342149),(464,13758759081),(466,71282244885533473440121001912261853204),(467,869295345141883030),(468,105015642783903),(469,9150274177277985431593),(470,74357940782199410422628500),(479,968373436022988947),(480,981902929958609095),(481,574470677118448066485179187353),(482,1139514613868953628),(483,118761551667348),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(490,16980435108),(492,1044962120432017574),(494,138555311235258),(502,954875284611965060),(512,36574064795469738422878230),(520,8191327264457945718919),(521,8707908162163903733966),(522,963883583378350214),(523,1035941177416278150),(524,1035945575462789254),(525,1035945575865442438),(527,7261394823392441142174833466449958),(529,16980189377),(531,136905573982409),(533,51676131947705964314789847773126770708),(534,574474002033391393988452622470),(535,4612077878327770497053),(538,139103052660764),(545,1044959371854258309),(546,68727597432856),(547,8389599256),(548,134156258173092),(549,92363272028190),(550,73753035303672658330419349),(552,112709740839044),(554,7084410015749225414812),(555,113809252466820),(557,98964435640372),(558,120406322233476),(559,89464347903039054343864345),(560,1139547059529613432),(562,7084207323526202368121),(563,12483698857),(565,108202919607636518030991401),(566,136901278269492),(567,4787208281858330549579497157853352),(568,1693419988130258985),(569,11363577191111229612061),(573,7379400274594278998037),(574,116556622143572),(575,127008291610825),(578,138551418126360),(579,959367338091946117),(580,9297969744653746610197),(581,76472380410938587771510889),(584,9076667379610174193814),(585,1076479072627450006),(587,124259109773476),(588,657599221734547577),(589,1121476580557750326),(590,119861063303365),(592,84627943648308485461057558),(593,609132393755537921765214331030),(594,9003002018100078592196),(599,1121513419298078877),(603,810733705035423879),(609,12618104421206980812825),(610,12618104422856248205331),(614,1108005919353659527),(616,100617461899397),(620,1531274456545656852),(623,139101711376572),(624,1121531561642000436),(625,14647106643980540108804),(627,990910679573102740),(631,70126220906302428560302276),(633,139102651064453),(635,1540282755446259734),(638,3468379737509561810952),(639,93696437024583479422476329),(642,999917878962077846),(645,118211393167510),(648,963869284827602996),(650,118211795673247),(654,36574359943365020157640712),(655,118210990121095),(656,73752592545788292178264270),(662,36572035423901214126088217),(666,16980123825),(668,106115691372716),(669,106115557138606),(670,6641530511650326749316),(671,6198808653876867432469),(672,968378385771675798),(673,8707908164362255843521),(674,10957937967175269867545),(675,1693419987324559413),(678,119688268305299409180672066),(683,139103792021668),(686,9298194951023394496617),(687,139102583783488),(694,11363739317949035880468),(695,1044962122311065775),(700,9076770979996205965447),(704,1135012667737473145),(715,127007888842925),(718,118210990170247),(720,1040437629076996246),(722,36574359997418661046550536),(723,93696104915636158239940630),(728,129757942939812),(731,122060086550729),(734,2352987321288095131052189881147412),(736,139100905971886),(741,89464975227449398050234376),(742,1076488417469587590),(744,299617157098853704279294943240),(751,7932955736241568268447),(759,574469468081893935421320233092),(762,13758963888),(764,3456759802610970310560007358970267057571020804),(765,7932955736241568268441),(769,9335151506614537322696),(772,136905708183753),(775,11437445230550093045801),(777,136347764326487),(778,13909259409475521249300),(779,136352394838046),(780,299617156656046268773577433113),(781,732948758678933967724783665156),(782,1116962534630023233),(783,139102651064516),(785,1135043454063018049),(790,139102986444973),(793,6752301057431852613767),(794,36572219900358495922470932),(796,9003051559345247076557),(798,16980189360),(799,1648378493358686254),(800,8191327264458147291289),(805,131407076245678),(806,1261037034668236808),(809,9113736524087724253348),(814,1396180210076278806),(818,262474421489152474352848510994),(825,129359564235807841105625138),(826,9224480049370997866674),(828,1022438075987951764),(839,108210298305266000844955695),(841,1117014217918627960),(842,292180146544188141653834645529),(849,106115154018334),(852,28412966764657727445843988),(859,1035937873914699881),(870,1400648623116722198),(880,16980582613),(881,36574359943365020426117128),(882,16712007896),(883,1139548157161939118),(884,12953534641),(886,8486403093895547002934),(887,28412966773666026614890504),(888,4685864854621132136473),(890,1044962120096456873),(891,138551351042169),(895,16913006713),(897,100059853537310),(901,4648971366475189600285),(902,131407143190700),(905,138548733796473),(907,139104060407996),(908,9150485859658302169097),(909,11363577188362450542617),(910,131404123218092),(911,1139541561568633005),(915,569517707961677439213285941417),(922,1261048029516038161),(923,1751936540138848260),(924,574473699433001609407595872390),(926,1121526065158439108),(927,129659876868988179732037639),(928,1823994134176776196),(929,604184865207686417045010022532),(930,711652309847171095),(931,972891882211819716),(932,1135007170179309622),(933,136899398795288),(934,3514653),(935,3547445),(936,116561185243166),(937,11400551742402673942569),(938,106115086336030),(940,16980582612),(941,87421375479832),(945,1751958533056086060),(946,128452426897000134244352014),(948,8486403092796035375156),(949,31435023117832309941911560),(951,2213847999418552492040),(952,7822320286348798533641),(956,3514649),(957,3547417),(959,1139531666299666601),(960,3416349),(961,136349710483520),(963,3383583),(964,3514655),(965,314471832221848183531907522580),(971,1134981881210241096),(976,1139540462862106693),(977,10330568534579856269337),(980,3481897),(981,8560262142083443753095),(982,3547433),(985,37783433354946639397535773),(986,1108007568553976006),(988,74357129233564151049543830),(990,120960709206217),(991,9076694401208206639236),(992,139100369068205),(993,11437553313092724842521),(995,2531609),(996,12618144951404469870623),(1004,3547447),(1005,37782068178780599597047837),(1006,9297983259302731743356),(1007,92367097438248),(1008,117111478493331),(1011,19647332235247981995261972),(1014,3547457),(1015,139101711401124),(1018,2072795),(1019,299617157098853687786754744340),(1020,139102583947348),(1026,3481929),(1027,3514697),(1028,990909029500231833),(1030,299617157098853686687108898824),(1033,900800198816596040),(1034,954843394345042004),(1035,299617157098853697683030482964),(1036,36574359997401619690102804),(1037,12581147876616525348872),(1038,126456051982423),(1042,287233222348656069942127542292),(1049,864771401797632064),(1050,136352394838044),(1051,9150454324015550668885),(1052,309520071806429696615512195092),(1053,1134987379439861884),(1054,98964167204916),(1056,963850593599782998),(1057,819735405523927094),(1058,1035908187637710950),(1059,3383655),(1061,3481959),(1068,684627416702812184),(1071,864774699862695960),(1084,972894631460675720),(1085,3416445),(1086,14295834760),(1087,106115489980583),(1089,1441256888481579056),(1090,1117012568181407864),(1092,287229897618175680125071466516),(1104,118211795869897),(1105,118760745795717),(1106,900799093062967305),(1110,11437373174605322559519),(1121,26297272838398426908868639),(1133,139102651064468),(1137,1139547059999326328),(1164,120960574963913),(1166,1139529467276435661),(1168,16980082875),(1169,13490135173),(1173,120960709157065),(1174,15384967400829514850324),(1184,1035937876733272169),(1199,139104060186781),(1204,16980025501),(1222,9150274177279461875735),(1237,1116972980930379896),(1271,15237433991081509568537),(1273,36574286156389825233756180),(1277,3383639),(1278,3383607),(1279,2547993),(1280,35665599322623818879647764),(1288,292182262238213492790557589521),(1290,11437512784544503603222),(1293,9003002018649833898131),(1295,7969952822025367494789),(1296,93091568025196665124397081),(1299,130306355986516),(1303,138551418126366),(1304,138546787123230),(1305,119307280253000),(1306,119305065267224),(1308,136350113136704),(1309,136347495432222),(1310,1391648023146627120),(1313,12654988898856275050516),(1321,2548021),(1322,3416405),(1326,139103792021700),(1327,9003074081740625051817),(1328,74357498236005668642955430),(1330,16980344893),(1331,16980287676),(1332,1108003719927292057),(1333,1135013217493262360),(1335,15237433991081509568534),(1340,16980345020),(1341,262470492037476332793191841836),(1345,100059920719903),(1348,1139548159443738805),(1349,3088693),(1356,3416373),(1357,16980222140),(1358,139101979771037),(1368,1693419988264484949),(1370,139104194724048),(1372,1139532766012637389),(1375,131407076188334),(1376,139104060407987),(1380,968374537145335958),(1383,972894631594893460),(1384,11437553318590417354790),(1385,136905708208297),(1386,1044959372659728548),(1393,11363716799950899028004),(1394,136905708339413),(1396,11437512784544503603238),(1400,136352327770232),(1402,3514711),(1404,3210116313280386637844),(1411,12617996332616766767159),(1413,16712122600),(1417,810733700538114069),(1420,32947139699609123953328172),(1421,1098981675453816996),(1424,7261870196599025378302320429162534),(1430,4685855830930679390233),(1436,11437553313091718209561),(1438,972894630990479507),(1441,26297162157928486757777430),(1442,35062243352584858605109268),(1443,1107994922022486151),(1446,11437373174605322436639),(1450,12618104419006816870422),(1451,16980566236),(1453,1044953874296258756),(1455,1139532214645030940),(1456,8560262141533687939208),(1461,287228385649131817761157406740),(1463,9002984003701568995476),(1465,163279154610184),(1466,89464347903039054343880729),(1467,2040009),(1468,7748766872050519959116362566647870),(1469,2040054),(1470,139104933036201),(1471,16980566204),(1472,103367843513964111937658905),(1473,2039991),(1481,2150128559605231334346751075393563),(1482,117110136447123),(1485,16712106215),(1487,16711868597),(1489,1108005919353659590),(1490,972895730301067411),(1491,9150553435095270719608),(1492,1108003719927611542),(1494,869298644079460476),(1495,614092010897345138692159750264),(1496,314470321470415540720478142508),(1498,1044953874296242312),(1499,16711606425),(1500,16712122569),(1501,954875284611965093),(1502,16912425025),(1503,2040024),(1504,2039961),(1506,136904633532440),(1511,16712007893),(1512,2040039),(1513,1040435979809603759),(1516,15973556400),(1519,1108007568553975958),(1520,103366240837765),(1522,138548666638360),(1523,15385107025613780828228),(1524,1035937873579024425),(1525,138552693170293),(1526,16980590780),(1527,1035945576267300947),(1528,1135023662853726292),(1530,138550679904310),(1532,136905574121655),(1533,124807187701924),(1538,136347831435329),(1540,1108016912255041711),(1548,1135006070667681844),(1549,1135011022027219100),(1553,76169447826614099730939934),(1554,2040023),(1555,1130537662727880868),(1558,122060556402895),(1559,7379517371482253041727),(1560,1098981675319574661),(1562,3394583752915957235732),(1564,2150098843603716468584700197396484),(1568,74961333785352945877303326),(1569,299617157098853683939135242248),(1572,287229897544285106193786150932),(1575,981897982156210240),(1576,129757941997617),(1577,119860593524862),(1579,10921215642751927107592),(1580,1098981675453816980),(1581,1139542110049312935),(1583,9298127387684947132540),(1585,16711852215),(1586,108203214755541699262603271),(1588,1040450274668888260),(1594,36574359997418661046566920),(1595,136354877857879),(1598,8781695141208057897161),(1601,99135754491495030974652441),(1602,108312969494662),(1603,1261048030589820948),(1605,968378385771700374),(1606,76170185763930494244798588),(1617,614085362838499057492575682680),(1620,959372835784401053),(1622,4685720713594532995080),(1626,1121531563521802409),(1631,10330568524683177787400),(1632,2941239),(1633,2287643984011888607240),(1634,287229897544285106193786183705),(1636,108202698242201285109932073),(1637,959376134184804486),(1638,4990047236500344320192460119933062),(1639,8560262142083443769477),(1641,767589927709886204974876516390),(1642,2941209),(1643,7895918079571503816727),(1644,11437445232199360462895),(1648,9187451443338951557268),(1650,16980590812),(1652,16712007833),(1653,127557309145264),(1660,4990042280206309504225034221305990),(1663,135805256892580),(1669,117110136520837),(1670,9076770979996407218326),(1673,74357424264358147099312296),(1675,76169742915970285777748092),(1676,16980582620),(1677,10810269458237556883522),(1681,120960574890132),(1683,2040021),(1684,16711491737),(1685,69520245214845237038596230),(1687,129757942980784),(1691,3088695),(1693,9003002018649834406021),(1698,9002898420463094104198),(1701,8560239617486827618436),(1702,968358042658701438),(1706,12618036865013211799574),(1708,1139538263033782441),(1709,1139529467276443796),(1716,139104194527408),(1717,93091568137790504300855325),(1718,100617461989524),(1724,127556839121065),(1726,136905708437720),(1728,16711876777),(1730,9076770979996205965462),(1733,9002984002601856114836),(1734,16711868569),(1735,1121499673456427156),(1738,9076798002144061571207),(1739,136905574121687),(1741,16712007895),(1742,16980582615),(1743,9076770979996205637767),(1744,100617462030484),(1746,1261048029516054545),(1747,11363757332347545362452),(1751,1130525566757953671),(1755,981901280825409620),(1756,139102986444981),(1757,136353804632183),(1765,981897982155882520),(1766,959366236768223379),(1768,1693419988264484917),(1769,15237433991081979469849),(1772,1035941177416278183),(1773,1044931881915711621),(1776,591805464962424588981860171977),(1778,139103791849648),(1779,999917878961578119),(1782,129757941899301),(1787,1261055726500126728),(1789,2150158272886700134584118252052486),(1791,1071984268623061157),(1797,36574359943365020157657108),(1799,136905774579814),(1805,999917878961954963),(1811,64080447956958928911794201),(1812,15436030071),(1815,954848886466486293),(1816,549710667369995835210221011076),(1824,66498890031625530464845957),(1825,8117526774614708363397),(1827,12618144951404268347417),(1835,9076766458802244731033),(1836,954875284611965077),(1838,93695551328666361425813529),(1839,31132127499062362404732936),(1843,15384967400829514850329),(1847,105557411479580),(1858,139101174407261),(1861,98960341893144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4052872b0035 0xc01284590092 0x6e27884d3000a 0x2a448a85550341) (w 0x264c0e081b711ee 0x43c001872b177a 0x6c0a784bd0db2 0x1a8c37888f480db)) (q (w 0x2ef400189910382 0xc03689f9014b 0x160200dc01b0092 0x29446a4049838a) (w 0x12600189f90092 0x71446a80bb1461 0x1244bd86f70e5e 0x12600189f90006))) (q (q (w 0x279a036c1c111b9 0xafc0674025804a 0x2ef2052c003044a 0x188402340bb8006) (w 0x70432d896511ee 0x2ec4c982bf0536 0x142f084bd04b2 0x314a023c0490966)) (q (w 0x29415886470bea 0x17844a58d79008e 0x1401285e50036 0x260a00dc0490e56) (w 0x12a424f40258e62 0xb440f28742808f 0x25f2024c59f0d66 0x58a052c4f102c6)))) (q (q (q (w 0xc052874909e2 0xc0c3958176814b 0x2ee00d80a50006 0xb24385812b11ed) (w 0x29600d80a50176 0x29405dcc1912c9 0x178400184d30092 0x126004801b000a)) (q (w 0x29649a85e91305 0x33e4e085e91291 0xc00d80490e56 0x140248389000a) (w 0x2ef422240498036 0x32fa095c003021b 0x25f44b2877b01c2 0x13ec21686f5105e))) (q (q (w 0x17a41fb80631296 0x2ef439589931386 0x12f400186bd09e2 0x47c2cf80050bc2) (w 0x18e024801b0256 0x1c140fb81a30ce5 0x61c164842b074a 0x25f44b2812101c2)) (q (w 0x17a44a5842d0dea 0x264c4e189f11362 0x1af42788bbd0e56 0x12f436c810f0006) (w 0x16e400d80050bc2 0x434031859f0092 0xc0c51840638006 0x2ef437b86f512c6))))) (q (q (q (q (w 0x27e4067842d12f6 0x13c4024859f00c6 0x6c00285e10006 0x1adc395855c8093) (w 0xc00d804900c7 0xf6c0bd4049800a 0x16e413d832b08fe 0x47e29c831e821b)) (q (w 0x263c4c28049130d 0x1a7c1ac8a208257 0x167c2f88a6082c7 0x309c5f641718da6) (w 0x286a0bbc6ab0c4a 0x38c09340f181e2 0x1b4c2ea81ed03ca 0x17b40a884490b3e))) (q (q (w 0x6144e940e38d66 0x5e62c38c2c824f 0x36bc28184ab082d 0x1a2433f844f0b32) (w 0x3de07b88d682f7 0x25220c3c1851291 0x290c6aa41a19a52 0x2fe44bd41a3897a)) (q (w 0x1a940d088d50242 0x7ae4a4860513b6 0x562051c0a31291 0x122435081a3084a) (w 0x1dec46a82e312c6 0x273c25e8d55105e 0x1f0c51841a39382 0x1f640d1801d0156)))) (q (q (q (w 0x27e44f28d55105e 0x270418d8b9b12f6 0x12f40d088d50146 0x1a944a489ed139e) (w 0x252410281eb13b6 0x1b3c28c8cb4803b 0x763528949003a 0x28e1c580750ddd)) (q (w 0x2702055c3ef0851 0x30944ed41a196ee 0x745e088d5034e 0x2f444f2401d8342) (w 0x2e0c4bd401d803a 0x2cf420c401d803a 0x17fc221400f801e 0x101c06c883b12c6))) (q (q (w 0x1594346804511ea 0xf1c0078acf0ab2 0x273c29180cb1a46 0x276c00e89f50092) (w 0x7b43468496801f 0xf7c09e883b143e 0x13242ac89188343 0x12443e89ce8347)) (q (w 0x27e20f5c01d13ea 0x258c50a81f38e46 0x27f44fd81a109ee 0x1740288cbf0ee6) (w 0x1b1c2dc800f03d6 0x1244e785230242 0xfbc4ed801d13ea 0x6861cc8912801f)))))) (q (q (q (q (q (w 0xf7c0d1805b0e8d 0x1244e78523001e 0x3e4ed801d13ea 0x7ae34d81e512c5) (w 0x258c0fbc6010251 0x1244fa42058d36 0x306c43f4227803a 0x20e0418d168457)) (q (w 0x89c121c10d13b5 0xdc5674261939e 0x1034022883b0992 0x20c220843d094e) (w 0xf7c198852b0fc2 0x33a041c6b102be 0x132433a42698966 0x96402282db0dfa))) (q (q (w 0x167c36a856f00be 0x9ee358815f0b2e 0x68c29184ef0089 0x1ac41ef815f04d2) (w 0x33c2f08227139e 0x90c4a485e513ca 0x252406785e513ca 0x90e13d8260819f)) (q (w 0x17453787a5045d 0x14c0f8843b0ae6 0x7e00f84a70c86 0x7c029c1a30089) (w 0x57c0e988d50242 0x1ac419883df0106 0x4344ed8227139e 0x33c4a4824312f6)))) (q (q (q (w 0x57c029401f8b3e 0x276c11389cf0d62 0x7e00f8409080a 0x27e2029cbad1635) (w 0x20e00e89f50e26 0x136c25f84c104f9 0xb54564415f89b2 0x9865de89908487)) (q (w 0xe9c41d804d0c65 0x7ac56a89ce84d3 0x2d5418641eb8d32 0x9ee36589fd13f6) (w 0x344a13ec3e709cd 0x116c23642c39812 0xb4636c8325129e 0x2b5215ac2bd0569))) (q (q (w 0xaf63468d4b005a 0x253c168872f12c1 0xb4441e896085a7 0xc360428dda85c3) (w 0xb844a780290175 0x31f205dc2d112c2 0xb4c4b2407780ee 0x382c08c88fc85a7)) (q (w 0x1afc0e08b13036e 0x2534168896105a6 0x259401189570176 0xb444b089650a22) (w 0x27e04f89648177 0xb444b0851112c9 0x8c0e88c1885c3 0x24c415f83a105c2))))) (q (q (q (q (w 0xb4c4aa87690bd2 0x2ec4b282d112c2 0xb4c1d78e8b013e 0x27e0388c748047) (w 0x11c205dc53b0045 0x151a168ce5d1a6e 0x3a14011406780ce 0x27741cc8b2d1892)) (q (w 0x704476869901b6 0x71446581b71216 0x1f0a169c02912e2 0x36e44ee80230d9a) (w 0x242c08c81c111da 0x25c40e288cb036e 0xb4c4e285630052 0xb866dc802285a7))) (q (q (w 0xc6e34b85551989 0x2772192c4b30e4d 0xca616989db0e56 0xb241a68a3d05d1) (w 0x277219ec0e505d3 0xd8619489870e5e 0x9a21b6c36d0045 0x3684243805301e6)) (q (w 0x9a614d82b70d6a 0x7c44f781f30611 0x21c43ec88670242 0x1b6c04188d503ee) (w 0x20ea0f9c1850d7a 0x4a4120804f172a 0xadc0f985e1058e 0x4a60c281e50536)))) (q (q (q (w 0x14ec1a882651919 0x61410241f38d6a 0x4a4134897a83ef 0x7dc094c18503ca) (w 0x84c10681f283ef 0x7c45a183f513ca 0x4a4331866103ee 0x61404188d50242)) (q (w 0x80c07983ce840b 0x270430381eb061a 0xabc1058129040a 0x2702094c1f7030a) (w 0x7cc02782050226 0x44e0fb81850252 0x25ec104820f03e5 0x44e0c281f70226))) (q (q (w 0x1e944fd8b811461 0x4a61d78075045e 0x148c0d1805b0871 0x33c09489c107be) (w 0x74c04188d51292 0x1640f889f900a6 0x20ec10c89e5009e 0x99416a86b51862)) (q (w 0x1f7461140538a76 0x27ca02dc97b1226 0x16c094c1090cc2 0x30c406589f900a6) (w 0xb5435a853b18b2 0x20c46a80cf12f6 0x17403a879680a7 0x1af42698c7503d7))))))) (q (q (q (q (q (q (w 0x1dec0f58df683e7 0x7cc33084f9105e 0x444685805b0afa 0xb54269831d13f2) (w 0x20c46a86bd12f6 0x22c450889c080b7 0x28c40e38bd90afa 0x7ce33086bd075e)) (q (w 0x27e40f9811b145d 0x8ba0f9c08311aa 0x1b6c43887ad03d6 0x32c17d81d303e6) (w 0x235435e86b509a6 0xa3c14c81f10106 0x25ec1d182d500b6 0x7ae0298949019e))) (q (q (w 0x7ce0f88b73045d 0x7cc03781b31161 0x20c46a894903a6 0x3cc64641b3819e) (w 0x7cc0d982fa83e7 0x6ce35a82d5042a 0x6cc489812913f1 0x14c1d1805b03d6)) (q (w 0x20c46a8949019e 0x2e0c4fa405392f6 0x317a029c97b00a6 0x16e4ed82d51a16) (w 0x276c02d81e91915 0x1b6a029c97b00a6 0x1de44fe886f0cba 0x55c02dc6bf0ee6)))) (q (q (q (w 0x6ce0e388b08253 0xfac27585951c85 0x1a4416c883b0d6a 0x7de68581eb83e6) (w 0x27e200fc5f1003d 0x197c18585c70e42 0x211c43686db0cc6 0x30c3d287a913fa)) (q (w 0x19d2101c6bf03f6 0xbe41af86d307ba 0x1c8c02d42058d6a 0x1dcc4fd84f913f2) (w 0x48463a815b0cc2 0x80c4f2820513b6 0x132c13389c100ea 0x20c46a81f71076))) (q (q (w 0x7ac17d81d30d7e 0x7cc4a48053019e 0x31443b541f78d6a 0x333424e42058466) (w 0x276c48981750da6 0x44409081191b9a 0x168c10189e5040a 0x27041e885ab0b52)) (q (w 0x20ec265826709da 0x20c46a83011a16 0x33c0f582fb03a6 0x1ad40f9894900a6) (w 0x342c1e6417583ee 0x27041ef84ed0996 0x20c46a817500ea 0x1ad40f9894903d6))))) (q (q (q (q (w 0x15e4008417583ee 0x17443e41eb899a 0x23542ce8913195a 0x27940fd89f90106) (w 0x4a20fbc9490da6 0x8160fd84010e42 0x32c10281191461 0x270410181d305f6)) (q (w 0x1a1436989e503ee 0x23544a486b5075e 0x27e406780530106 0xe6409441f782ea) (w 0x362c48980cb0232 0x7dc6ca81eb0b12 0x235435a850f13f2 0x5d406780530106))) (q (q (w 0x7c4f24129898e 0x4a404188d5001e 0xe644fc400f80a6 0x1d45178df700b6) (w 0x33c4a4800f1382 0x14c09489db0242 0xcca007c08311aa 0x1da00fc59f0bda)) (q (w 0x14e36984090a2e 0x9f201cc0390045 0x1b6451940778ac2 0x89c4e740cf977e) (w 0x1f1c326412993b6 0x30944db417582c6 0x2cb40d5890a83ef 0x80e4b889c511da)))) (q (q (q (w 0x11ec48385550f15 0x1a740e081b711d2 0x14944da8003044e 0x2ddc4e1874b177e) (w 0x2ddc0fb40cf819e 0x1a3c3b240cf819e 0xe5c142863b03fe 0x7fe203843683ef)) (q (w 0x81635a8d4516dd 0x82e15f860d0619 0x322c18e822b0921 0x344a106c5390dae) (w 0x85660d8381066a 0x852115c32d0551 0x195c2fb82c305aa 0x12cc01483bb1a5e))) (q (q (w 0x17dc2048cce845f 0x32432586588467 0x1ed42b842658966 0x113c22c85871256) (w 0x195c133c64b157e 0x14e41d183b504ea 0x9a636b84b30052 0x195c117824f04cd)) (q (w 0xeec36b84b30052 0x35b2117c1c104d2 0x8540f688a30056 0xa4115822f04ea) (w 0x12cc11981c10dae 0x9920f6c5170416 0xe7c1d186e90bfe 0x12cc28b823303da)))))) (q (q (q (q (q (w 0x85615d80b883db 0x1cac4ee801b0029 0xa40f681290686 0xd84024847c8037) (w 0x16dc0db858c8457 0x113c229801b045f 0x17dc5da401b83da 0x3904273841b0056)) (q (w 0x24259800d0ab2 0x31a2119c3e10a46 0xee46954265880a 0x7140db814d17b2) (w 0x9941058009092a 0xe3c29183e10466 0x18520a6c4b30a46 0x8ac094420b81c2))) (q (q (w 0x534119c0290457 0x37b200dc1ed0036 0x124475414d8c42 0x1cac62941ed91da) (w 0x9960148045808a 0x136027804d0639 0x21f421b84070111 0x53c29184b307be)) (q (w 0x3782027c1c70bfe 0xafc0b0c22502c2 0x148c25985ff009e 0x18340b0404f84ca) (w 0x13c1194161857e 0x3dc0148a6a809f 0x994027816109a6 0x68c11985230966)))) (q (q (q (w 0x10da027c01b0466 0x5240a0826b0796 0x4c1e4843681ef 0x3dc0f183c10022) (w 0x3de36b85170192 0x5862f286bb1c15 0x5045d281e30781 0x3da132c6d70a2e)) (q (w 0x6c02784b30bfe 0x17dc3258656809f 0x93c15d80b90c5e 0x12cc01481c1041a) (w 0x50422840b9889e 0x8ca05cc0b90292 0x113c22980b9045e 0x270a00dc01b009e))) (q (q (w 0xa4027c9c10e56 0x32a401140b98036 0x8be373802281ef 0x276c0948113001d) (w 0x20e04188d4801f 0x2322089c18505a5 0xfa400642339782 0x9a61d18bd284cf)) (q (w 0x37ea135c0d911e9 0x2dac2bb857b07ee 0xc041bf81a91186 0xf4c5f341a98592) (w 0x22b40d487d30aa2 0x8a0d4c69d097a 0x363c0114205840a 0x98e1318cce84eb))))) (q (q (q (q (w 0x16f213ec12119ad 0x261a142c0db0aaa 0x50a14dc9850006 0x29540af41438022) (w 0x56e3b8815a8553 0x4643e189ff0941 0x6f405a88d8855f 0x55c0ae811900e2)) (q (w 0x1f1c6d340b5875e 0x24c0b141bd82ae 0xd3c0de42b781b2 0xc11380e10242) (w 0x1cb40c5801c8587 0x33c5bb89831386 0xc36396801c85a7 0x360428c89b70006))) (q (q (w 0x270c4c182d3136a 0x8a169c0cf16ee 0x1bc4036431d86d6 0x22ec693893d1296) (w 0x2efc28c893f0a66 0x2dba036c3af0896 0x3740ac432d87d6 0x1afc3fb406b80d6)) (q (w 0x1afc08c809e81bb 0x24fc3958186813f 0x61e03689471296 0x976263825d1231) (w 0x24f418d84231291 0x6dc47d839904ba 0x6c499894b030e 0x71445d806d128e)))) (q (q (q (w 0x382a00dc1c111ba 0x251c4a586b90a7e 0x24f212ec8bb00da 0x4440e2825d1142) (w 0x61c00d81c10a16 0x10fc6f3808884bb 0x71412e85e1199e 0x6c0e385870806)) (q (w 0x6e25981870a2e 0xf0a0c3c32b1281 0x8a12ec52b07be 0x1cb44a541038206) (w 0x24d449f81851292 0x2ae2036cc2500da 0x1f7c4a3431b8962 0x12740a8433380da))) (q (q (w 0x61c24586b10c4a 0xe646d2805b1282 0x71c22588990232 0x1fd400d89331276) (w 0x1cac45d89490052 0xccc49a894b038a 0x252a00dc06d128e 0x6c49f41878e56)) (q (w 0x251c0c38949030a 0xb64011401b80da 0x61e33b8c2680db 0x1da16cc6b10c71) (w 0x8a03bc52701f6 0xbec01140fb85ee 0xbee17f802285ef 0x8a17cc2f90045)))))))) (q (q (q (q (q (q (q (w 0x3f401142ff86d2 0xbf617e802281fb 0x41a17ac2f50045 0x1acc011410785be) (w 0x3ae07580228667 0x8a079c0f30045 0x1abc0114105820a 0xd0e35a8022866b)) (q (w 0xdf216ac2d50045 0xb5c011435185be 0xd7e1b2802285af 0x7ba0f2c1e50045) (w 0xde401141ef85be 0xda61bb802286cb 0x8a1b5cb1b0045 0x1f04011437797c2))) (q (q (w 0xdf62e0802286f3 0x8a1c0cbaf0045 0x2fec0114295852a 0xe266208022870f) (w 0x8a1c7ca1f0045 0x2024011439f98b6 0xe8e54480228743 0x8a1d2c3bf0045)) (q (w 0xb7c6a540ff81fe 0xed64b48022874f 0x42a1dccccb0045 0xb7c713410b85be) (w 0xf0e2688022877f 0xd6a12ac2df04a9 0x6e4011435b85be 0xf5e32980228373)))) (q (q (q (w 0x8a077c0ef0045 0xc1c01142e385c6 0x8b616f822c860f 0x11521eec4430045) (w 0xb7c23743e185be 0x69616f81a487cf 0x8a0b7c16f0045 0xb7c1b842c7858e)) (q (w 0xfa616f853c86e3 0x8a1f5cb9f0045 0xb7c034413d827a 0x7a60f4802280d3) (w 0x8a1d6c3ad0045 0x31401140c18182 0xfde16f84b6818b 0x8a1fecd0b0045))) (q (q (w 0x90c01140e381c6 0xaf616f82bc8487 0x8a007c00f0045 0xb7c2f741f383e6) (w 0x7e00f80228807 0x2762011c2df04b9 0x2f444e3425d86c2 0xb246b542df939a)) (q (w 0x10260ea82e4880f 0x30e2206c0710c99 0xe54164830f09fe 0x7560eb81d515d2) (w 0xabc0ebc5251389 0x58c47681ab1216 0x277411686e513b6 0xb240678b7b0bfa))))) (q (q (q (q (w 0x754061422d8442 0x1f143e589fd0f52 0x26744ea81fb045a 0x7565e889d30d92) (w 0x242c13e83991401 0x1b240a78165036e 0x8b61778bd113a6 0x75a05ac17f0169)) (q (w 0x1f5c3bc80b501c2 0x182c48586e50f86 0x754116893f0356 0x2dec05ac2ef019e) (w 0x44006817282ff 0x2424001890a82e7 0x131c358852083ab 0x321c4df41d78a1e))) (q (q (w 0xabe2c38692845b 0x109a177c62313ed 0x78c251430f8d4e 0xe5628b81eb0296) (w 0xc3c45080450d25 0x1ef42b185590ac2 0x156c2b383c0808b 0x105e5e089cc861f)) (q (w 0x211c185866f1991 0x21c443387d90833 0x1a2c72c82fc884b 0x2fb426f817708f2) (w 0x5de199836d14f2 0x1a14348806d0729 0x276c28a897a872b 0x157a213c9cf1226)))) (q (q (q (w 0xa44c289010a2a 0x2642213c4270e06 0x109c0c2897b0d46 0x89e0018226884f) (w 0x10a651880290ea9 0xae423382db0501 0x37940e889888503 0x14742f085e30502)) (q (w 0xd6c460889f00e2 0xbec0d681b1036a 0xa6c0a386d70d72 0x24044b384d31462) (w 0x1cc1a442819306 0x24d40528c4300ea 0x1a6435c89830502 0x29428b87b8814b))) (q (q (w 0xa6c2c486d7028e 0x28c4214890112ce 0x9fc141842709a6 0xe0c1c8839b072e) (w 0xfbc2e18cd2814b 0xf041488c4e828f 0x7ec364842484ff 0x7b60f688f28503)) (q (w 0x1a8454c8a550629 0x189c2ff85ac8507 0x9c40f7429187b6 0x33fc39e8ce1006e) (w 0x276201bc6810d06 0xc561b0829b9782 0x21e21a4c18513b1 0xe463f0813f0a56)))))) (q (q (q (q (q (w 0x50a011c5ff0045 0x13241cbc475094e 0x8e01183910fc2 0x10f423b848f0285) (w 0xf7c358860714be 0x4fc264868d0a56 0x8e01183910fc2 0xe4401183970741)) (q (w 0xf2a011c7e10992 0x12cc220843700f6 0x14ac011839d0bfe 0x8e1ef86b10fc2) (w 0x1ee2ff83df16b5 0x4c11a84950cb1 0xb4138810703de 0x1a0c67f85ad159e))) (q (q (w 0x8c1ef86b10d02 0x15840d184b30bfe 0xac044413f90fa 0xc9415e81c7159e) (w 0x21f42ff802307be 0xb400983ca8113 0x17e2cf833100be 0x4fc02f80890dfd)) (q (w 0x21f40d185610ac6 0xaf4567405f80f6 0x4fe1ef80850056 0x89202fc04500bd) (w 0x12546ff81ef046a 0x1ce420d8431027e 0x11403d85ff07be 0x4fc2028692827f)))) (q (q (q (w 0x2bc203dc05f00f6 0xcc43f789f50112 0x11402f83df00f6 0xb4c01b860880bf) (w 0x17c2ff83df083a 0x100c03e887c806f 0x8c01b800907ee 0x97c08340378bfe)) (q (w 0x1394273868d0996 0x8c1ef86b1006e 0x2d8400840238bfe 0xe9c1e6829100fa) (w 0x404078868d0992 0x17fc1ef86b109ca 0x129c0ff40378046 0x159401b405f8022))) (q (q (w 0xf2c5ad40238046 0xf7c011813d0bfe 0x17c25687aa806f 0xf74346838e80bf) (w 0xf7c02f803680f7 0x8e2ff802300f6 0xde188827d12e1 0x6f2011c1a30045)) (q (w 0x15c166405f8242 0x8e291802280af 0xdf203dc0f305ed 0x92c111408982ce) (w 0x406070873481e3 0x77209ec51b0c81 0x4fe07282770ce2 0x140c2cc817b0159))))) (q (q (q (q (w 0x1cb411340ad8d12 0x12fc1e98d1a8287 0x136c26c802703b2 0x21a452a80e10416) (w 0x59e1b28716804f 0x155425e80db1111 0x108462b417b844e 0x7ec307828102ee)) (q (w 0x1f643d68151119a 0x2ac443886ab0c4a 0x22fc46383990bd2 0x5de35c84d307a2) (w 0x1784199854b0445 0x3741cc8b2d1892 0x20644b641a38d32 0x1a6400d81770346))) (q (q (w 0x1c01484230d72 0x1a6440c801a82ef 0xa1a0bbc1770d72 0xca20d1c5471516) (w 0x2c12941dd8006 0x18d435489d88017 0xc0401b833f0dc2 0x15cc2c38a79036e)) (q (w 0xfa428241ff8ac6 0x158c0ff8c2c8417 0x42451d41ff8196 0x42631a89f713b2) (w 0x1b84084818502c9 0x131c38a8037067e 0x7fc27486890976 0xebc18081c1036e)))) (q (q (q (w 0x4262b181c50d5a 0x424292850f0691 0x426084850f0226 0x1664274848f0415) (w 0x13cc263850f0382 0x4240c288cb0b0e 0x4262b186ad038a 0x1a089c2010551)) (q (w 0x5dc26e40078732 0x1a6c25d81c106b6 0x1b4c207850c82cb 0x4440b2860f119a) (w 0x231c35f8007142a 0xcec2c388c90846 0x295443887d90212 0x235c0e2801b10d2))) (q (q (w 0x154c53d4007838a 0x764000815f0a9e 0xd141aa87630f1a 0x22d41ad84070346) (w 0x233c34d830106fe 0x21a452a88710e9e 0xe14000c6bf1562 0x1f6424182c903ee)) (q (w 0x21b4433884710e2 0x2ac446b80070442 0x108c46381091192 0x20b2c1c50d7e) (w 0x7c412d830b014a 0x17cc2ea85db0c92 0x120c16487010b3e 0x1afc55888710fb2))))))) (q (q (q (q (q (q (w 0x2334369840f0442 0x2ac400388d702ca 0x232421188c70d7e 0x608481c50676) (w 0x42f1832b1199 0x108c0e288c70676 0x309446940018212 0x71400081090676)) (q (w 0x40c2817e8003 0x2960d389b4800f 0x1e084800708c1 0x27344fb8b2d1475) (w 0x4241d780071b3a 0x289c4af40078002 0x271a0b2c1090e02 0x14b42f181d307aa))) (q (q (w 0x59471788eb01ba 0x42400380010d36 0x35620b2c1090ea2 0x5de2f0848b0952) (w 0x6dc44a80710b4a 0x1afc0848423038e 0x59407080070d36 0x108c0bb41a38002)) (q (w 0x68c06e80070212 0x1a6c000816501c2 0x6dc1df4007800e 0xc040848001000e) (w 0x2cb448340018846 0x1e0db84231386 0x131c28787f50519 0x231a084c185136e)))) (q (q (q (w 0x4244da81c5000e 0x742003c0010846 0x6c15f8de50846 0x42600385e10bd2) (w 0x379408487f50165 0x178c2f08001057e 0x42600385e90036 0x59628787f50349)) (q (w 0x62c0844177838a 0x42600385e90036 0x2ce4428bd10165 0x1be46f2826707d9) (w 0x238c388853501e2 0x17843558c250c4a 0x108c000810902ee 0x238c3bf822281e3))) (q (q (w 0x2ca0bbc01708c2 0x88c2f385670ab6 0x45a0d1c5e10036 0x17840bb81a30316) (w 0x1c08480f1002e 0xcea003c0010846 0x26d416f8417034e 0x12741f340178006)) (q (w 0x339434386890df2 0x86c00b862514f2 0x232a00bc01b0006 0x5c4ec829b02fe) (w 0x2df200bc0010846 0x276414d88cb016a 0x221200bc185002e 0x2cb44e640b58b06))))) (q (q (q (q (w 0xebc51d81c511a6 0x173412340f193ee 0x24743158de50cae 0xacc44283f707d2) (w 0x7f43fa8d5b06e6 0x13cc263850f14ce 0x108c47180f10d5a 0x309400b81c50002)) (q (w 0xd6c4644017802e 0x1c5c19f856d1c5e 0x1d3c2b3862b0396 0x1a6c35f86db10e2) (w 0x36da078c017000e 0x299438d41098fea 0x1afc36d88710e9e 0x5de00b80070d36))) (q (q (w 0x5dc2ad80dd02e5 0x5c34d80070002 0x372a003c1b701c2 0x42400080070fea) (w 0x1e0e2800101e2 0x6140e281650651 0x60008017000e 0x2742003c5e1060d)) (q (w 0x1c00d40178732 0x56a003c9b50bd2 0x1d42078c8c9038e 0x714078805b002e) (w 0x1fe41f589cd000e 0x1e211800106da 0x232400381190ea1 0x158c1704007838a)))) (q (q (q (w 0x2b2003c0070002 0x1a2433f858701da 0xb9c0fa8244802f 0x7ac00680130796) (w 0x19fc34480170c56 0x108c18083a30e2e 0x1fd400081c506da 0x38c2078c58f015b)) (q (w 0x4400680130296 0xcd41b682f88213 0x2dfc283414b80da 0xdb4267814b017a) (w 0x2fb205ec0f10002 0xdb405e84571b5e 0x159c07881090002 0x108c0e287f5015a))) (q (q (w 0x14d46b440bd8602 0x12a405e800b0926 0x108c18080f10212 0x2b42b387f5038a) (w 0x165453c400b836e 0x2e000800b06da 0x6c1cc80751cbd 0x108c4db82e313ba)) (q (w 0xc0401b8bd113a6 0x6dc0ea81c50676 0xc00081dd08c2 0x1e005800709a6) (w 0x14a005c02b16dd 0x6e400d402b8bee 0x25bc024897080a7 0x198c3388b44815b)))))) (q (q (q (q (q (w 0x34642b18758817b 0x4260f2801a81e3 0x9720a5c28310d1 0x90400d415b81e2) (w 0x3ac03682f682cb 0x5de6608cc882e7 0x6a0bfc13b0529 0x7ec200418b95a6)) (q (w 0x69611989cc8347 0x6a002c5e50009 0x2edc4be407980f2 0x16fc2dd8b788373) (w 0x2bd4021884b1116 0x2ca021c8271056 0x181400d40b38512 0x74611e801a8397))) (q (q (w 0x274a0eac2bb04f1 0xc043648dbb17a2 0x12cc2ff8ab483b3 0x205c01c8e2883bb) (w 0x29720f2c6991386 0x1c42141eb8c02 0x7ac1b841f58052 0x7de306801a83d7)) (q (w 0x20ec0fa82eb1065 0x7d40f5888483eb 0x20ec22e83c9079e 0x7620f5c45708a2) (w 0x113c16c41d98d96 0x59e2b5816683fb 0x47a0ffc6ab0c05 0x1a84203411f85aa)))) (q (q (q (w 0x82e30882568403 0x2c6210dc6cb0d29 0x1afc03342238c22 0x39e35080e680cf) (w 0x222112c285044d 0x1ac405940898e1e 0x6a60d482268167 0x6a11ac2b90035)) (q (w 0x180400d423d857e 0x92e2f9801a8483 0x6a129c2c10035 0x21c00d42578562) (w 0x206040801a810f 0x6a03ec07d0035 0x84c00d42098412 0x846108801a8427))) (q (q (w 0x6a0f0c1e10035 0x21400d41e783ce 0x83e107801a810b 0x6a11cc2390035) (w 0x8fc00d4237846e 0x6e11d801a847f 0x7ba10ec2210439 0x88416241ef8442)) (q (w 0x17f40fa89aa8443 0xf3c1e486250b5a 0x7ae0f5883b066a 0x8ee4d581f58932) (w 0x145c5ad425f8bfa 0xccc08485b284cf 0x7d46cd89aa84e3 0x1cc44d5425f84be))))) (q (q (q (q (w 0x9e611e823e84ef 0x119213ecc251355 0x9c2142c1eb038a 0x97c42042718482) (w 0x33a2143c8150092 0x14cc4d542898396 0x1b944d5428d850a 0x26ac2fe828d050a)) (q (w 0x69c0e54285850a 0x211434188430dba 0x1a9c67080cf18c6 0xa1442c83c917a2) (w 0xa140e081070476 0x35f2146c25f1082 0x1a9c67082918d06 0x7ac08387311356))) (q (q (w 0xa3441982850792 0x1a9c14884ae852b 0x20cc13b83c9052a 0x8ea13bc1eb051a) (w 0x210a11dc2770a4a 0x33c1fa8b8315f2 0x2054070825f1082 0x211414288590476)) (q (w 0x38402f427797a2 0x20541a7825f1082 0x7ac14288590476 0x7ae13b88330936) (w 0x26aa11dc23b050d 0x126a0f5c23b03d6 0x204c1428859034e 0x9c45e8884516ee)))) (q (q (q (w 0x26ac0f583cf0792 0x7ac13e884083d7 0xf642ae41eb83ea 0x8fc11e826083eb) (w 0xf644f285e500fa 0x83c10c804a8477 0x8ec20581288097 0x6a10cc04b0046)) (q (w 0x160211dc23503c2 0x96416d80570a72 0x1444fc818f0476 0x7d42f486d50b3e) (w 0x12c10c89c10aba 0x96416d83228097 0x1b542cf818f0476 0x6c11e858080a3))) (q (q (w 0x27e40288c5f03ce 0x16c432782388037 0xb662f802d005e 0x8f42d081e10471) (w 0x15e1b1825e80a3 0x6c01680510dfd 0x167c2eb8495082a 0x15740fa85e90daa)) (q (w 0x21402b401b9382 0x1bfa016c0230252 0x27942f2802d04f2 0x6c011812902e2) (w 0xb636b8e568037 0x277a00dc04b0035 0x2f12025c9e917a2 0x95c12c405197a2))))))))) (q (q (q (q (q (q (q (q (w 0xd3c6d34057846a 0x21c0fb843e82e3 0x2d62c380b4810f 0x63e31383e50b61) (w 0x920fac4c70949 0x189c5f4865b047a 0x6144e084b103fa 0x1ac40fa8453136e)) (q (w 0x1784291856107ca 0x86611e865a804b 0x49c2ae87311312 0x114c25881fd0c4e) (w 0x15841f286b103ea 0x17a42f185e10a46 0x114c0fe4025804a 0x22bc129865a83fb))) (q (q (w 0x1f343bc87350477 0x234c4c7834f05ca 0x27d410c80cb0962 0x104c34386790e22) (w 0x63c31381d30212 0x7f44f185e70962 0x113c2f08025137e 0x15841f286b108a6)) (q (w 0x9629285230a4e 0x63e11e82410cb5 0x25a10cc4b10c4e 0x3de01981ef01ee) (w 0x19e401881c1012d 0xc635880f70b6a 0x166c2068cd50b89 0x23cc2da836b0c6e)))) (q (q (q (w 0x25413782730cae 0x12c424080310576 0xfd463b8025115e 0x234c10c81a712f2) (w 0x278c29189bf0a4e 0xf9435881f513b2 0x71c31385250ac2 0x27640c282ee804b)) (q (w 0x15841f286b103ea 0x7f42928025131e 0x9bc01981ee804b 0x12c431385b50902) (w 0xce67c8d0c8063 0x183a04acd3b07d1 0x131c01940f782ee 0x2e017800a8067))) (q (q (w 0x7420bbc1cb0dc9 0x1b7a0fac165043e 0x153438441fd8396 0x11ac2d7848d0c42) (w 0x212c334859b160e 0x1f5407b819d10f6 0x17e401f81d30fa6 0x7ec0b8829f15c6)) (q (w 0x89c1a782c90d3a 0x2c1c00c846a807f 0x27f44fd884719b2 0x8fa00cc2c90f8a) (w 0xb2a07bc2110496 0x67c11c4171868e 0x82408f419d863e 0x4fa08fc2ff0176))))) (q (q (q (q (w 0x52c238419f94aa 0x36c06e421f8d36 0x52e0a58dd0847f 0x1f40fb820f04f1) (w 0x98601189c2841f 0x192a137c6870aad 0x2c82139c6570496 0x211c43887d903f6)) (q (w 0x4c12f427790ce 0x159c2ad800d0022 0x155c6f28bba84bf 0xce434380570b5a) (w 0x1aac3128a7919ca 0x1adc558427d8482 0xa0c43481ff1c52 0x24841af833f040e))) (q (q (w 0x97c254865b00ae 0xd8413e854b0ad6 0x189439789d1030a 0x5140e442078482) (w 0x96c2858263010e 0x94c12b864b157e 0x43431e87f5156a 0x90410385170966)) (q (w 0x1cbc1d7818506c2 0x1cc15585ca810f 0xfbc1978914840f 0x68c2358a830222) (w 0xad432b863704ee 0xd844be82071166 0x1eb42f4872f030a 0x68e433884710e2)))) (q (q (q (w 0x376415588830bf5 0x4ec0e185091166 0x3840b342578a36 0x235c40b88d70152) (w 0x12c40d1825702cf 0x17a40c2836118a6 0x11c443887ed1c52 0x1a6439789c313ce)) (q (w 0x59a0d1cac103be 0x1be40d180170a36 0x339419f83390d12 0x1a640c2836114f2) (w 0x1cbc4e185e90c4a 0xb5472b41a39c52 0x8c44be81f10dae 0x22cc03982ab040e))) (q (q (w 0x59c2f4872f0386 0x68c2b588f7027e 0x21a43d6874f14aa 0x279c714847110e2) (w 0x189434c818506c2 0x4fe39789c30bd2 0x7bc1be864501c5 0xec53c8ce50682)) (q (w 0xf540a881ff025a 0xd8409f85ed0b3e 0x189439789d1030a 0x722043c0870d56) (w 0x98c0a28d4d015e 0x2afc12d850b087e 0x1fd455a82930c96 0x12cc08685ff0c7a)))))) (q (q (q (q (q (w 0x6141b080870a2e 0x29a043c72f075e 0x104409a8065052e 0x103c023851b0386) (w 0x88432b40478b0e 0x3192032c64b0e3e 0x57c25080a78cda 0x2954423802709b6)) (q (w 0x21a443383550ef6 0x9e6e8814b10e2 0x2614003802912dd 0xf440558246815f) (w 0x25c41984810272 0xd440be80c1074a 0x194403824f0376 0x313c23884b110de))) (q (q (w 0x1bec00b807314d2 0x9f40ef86870d12 0x1a643128ce514f2 0x146c0e1889f0fea) (w 0x260c4c485e3015e 0x21c0c28361038a 0xcfc1e88618802f 0x1d3c0708a7901ea)) (q (w 0x178c055cdd110e2 0x1d42e840f59306 0x1a6453c827d078a 0x3d40438983015e) (w 0x260c4c488c10bc6 0x5c7148087015e 0xb8405588be81eb 0x3d400380290dda)))) (q (q (q (w 0x38a404380af002e 0x21a40898066802f 0x178c34c85470732 0xcfc10f824080cf) (w 0x21c0578bed156a 0xd8412f84a90a96 0x4ec3448493030a 0x3940338967027a)) (q (w 0x264c2c384830a96 0x24040578b5f1316 0xd8412f851b0362 0x155a033c087030a) (w 0x9040848089070e 0xa040a382768113 0x2ae43887d90732 0x259c70d83c31065))) (q (q (w 0x12a404484710156 0x97c28d85870822 0x1a640d8890100ce 0x6141b080171c52) (w 0x26242f180af1326 0x9a033c0871306 0x9e06d85e30d32 0x56426d80a702bd)) (q (w 0x219c3bd8a55108e 0x1d4238887110d2 0x224053c5e30d32 0x19c46080db004e) (w 0x262c4c1898916be 0x38a404380af12fe 0x97c25484830a96 0x9e0c28361002e))))) (q (q (q (q (w 0x29c0448699035d 0x1bb44b988e102d2 0x6641bf88bf12da 0x9c00381c50052) (w 0x15ac12f84830952 0xd8471480170a96 0x5e04380af030a 0x4b4013c03b03dd)) (q (w 0x17b42cf83d502a2 0xee31286ab04fa 0xe40714067802e 0x19c0b786450c4a) (w 0x7fc0c28361002e 0x17fc0994017802e 0x24ac3fa8087189e 0x108c00b818506c2))) (q (q (w 0x248c4194067802e 0x161c28b84110262 0x1a404440a78a16 0x9fc133805d07a2) (w 0x230406d816103ee 0x1fd425980af014e 0x44418785670a2e 0xd8400b825f0a16)) (q (w 0x19c0438b5f030a 0x161c321802a80d3 0x21c03489888057 0x5c033825f0056) (w 0x5c211818506c2 0x158c0bc849c802f 0xae28787f50c3e 0x5e0c28361002e)))) (q (q (q (w 0x90431482350cb5 0x248c28f81ea80cf 0x25c018806680d3 0x139424080fd0d1a) (w 0x1ac424e83c70c4e 0x6ec25880770386 0x5c37f40318a4e 0x25ec168891280cf)) (q (w 0x25ea03bc9e511aa 0x6f2043c9e5034e 0x704470409781b2 0x4400681ea814f) (w 0x41c152400d8026 0x5c031401185ba 0x18e00b822a8027 0x2ae00b8bf113a1))) (q (q (w 0x802027c017009d 0x5c5f240f586b2 0x41e00b8bf481fb 0x1cac05480dd1229) (w 0x27e40d0807681bb 0x46402d8da480ef 0x244c458805b8732 0x3f4027801713f2)) (q (w 0x22ca089c067038a 0x1a5c3958915013e 0x13c0db81c70226 0x41c03381c501fa) (w 0x121403341138026 0x10340d9412d802e 0x205a098c1c111ea 0x19c00b81c104d6))))))) (q (q (q (q (q (q (w 0x1dec09841338d36 0x5c0968dd110e2 0x4c714804f00ce 0xbc2098c447025b) (w 0x19c0e088f7081a 0x21c43bd812d0e56 0x13c09880131ba2 0x47c029412d9c52)) (q (w 0x2ac098c0db102e 0x1b5c0098e2917d6 0x44c0e088f5001e 0x71407e804f002e) (w 0x317a09ac067025a 0xca09cc2d507fa 0x143c09c82431b3e 0x3c36b8135098e))) (q (q (w 0x19c0968113002e 0x2ac36b8130826b 0x3f40098e2900c6 0x23dc34b804f038a) (w 0x19c09681130382 0x8da098c1350e56 0x205c0f58209009a 0x2ec065810501e6)) (q (w 0x3ec17b83b70776 0x4c42698343002a 0x3f409a86970e56 0x44c09681c505aa) (w 0x13c0338e290026 0x19c0e280fc8027 0xfb40178164809b 0x17a409940f38b62)))) (q (q (q (w 0xe6406c8a008227 0x70451888f50232 0x1ae40268067075e 0x23d2096c01713f2) (w 0x70400d805d101a 0x4b44bd821101ee 0x4c033824b047a 0x27e435c804d0d36)) (q (w 0x27e435c8113002e 0x6e026804f002e 0x23dc459807102e9 0x41c16481c1038e) (w 0x1cac026804f00ce 0xd643b740718036 0x8e402e88f703a6 0x1c410882790382))) (q (q (w 0x4c033824b047a 0x1c600d872b009a 0x3640ba86670b49 0x17a403a81c111ee) (w 0x13400d872b00e2 0x6e02780670d36 0x8e401782130115 0x167c084827102ca)) (q (w 0x4c11e81c70496 0xbe033801b038a 0x143c05d81f30409 0xb540078269042e) (w 0x23d437189cf0026 0x13c2f480750382 0x3f44fc86b9005e 0x5c033801b038a))))) (q (q (q (q (w 0x3c02d8106801f 0x27e40e38a311162 0x71407e83af002e 0x13c01785e900ce) (w 0x13605481e4801f 0x274400a834306d5 0xb5413480bb009a 0x2454459809f12fa)) (q (w 0x1cac0e081b7038e 0xbc2f4800f0d2e 0x4c00d81c501fa 0x244a007c067009e) (w 0x18d2009c9f9165a 0x245447b811906b2 0x2ac71780130e56 0x71407e81b70382))) (q (q (w 0x107400b80b9020e 0x3c0118067001e 0x28c411f88f48027 0x3f40558beb075e) (w 0x5c05c8107038a 0x19c0e0800f083a 0x2ac0db8beb01ba 0x2e408381c501fa)) (q (w 0x704007841d002e 0xa6405d401b80ce 0x4241ca823901f6 0x2e40e282190666) (w 0x4c03181b7083a 0x12cc033823d0cb2 0x6a009c00f03ee 0x1dc39589e70bca)))) (q (q (q (w 0x2e408381b717d6 0x714007841d002e 0x18c086801300ce 0x3e0078023001e) (w 0x4e09780eb0759 0x7d200bc3191309 0xcb200dc1d100b2 0x904675402f8d62)) (q (w 0x75401a85b0809b 0xc1201ac62903c2 0xb941e881d30482 0x13e54c80e1125a) (w 0x1cf202cc6a503f9 0x33943438557004e 0x1d4a013c5fd0c4a 0x299a02dc473071a))) (q (q (w 0x188c031c8db0326 0x30944fb8c25139a 0xf4473387e480cf 0x65415584810766) (w 0x12c40df833f115e 0x22141c98a9d0c56 0x6b43fa81791222 0x1e84733407191a6)) (q (w 0x574058877503a6 0x1d453c8625067e 0x3840388517137e 0x15c026407191a6) (w 0x221454e84b106ce 0x9f2026c7f502f2 0x134c038804d0a2e 0x3094033854b00e3)))))) (q (q (q (q (q (w 0x30944fb8c250c46 0x9441f040678376 0x13cc03f803a80ef 0x5242808ba7043a) (w 0x2b040ef8321063e 0xeca01dc0b50c56 0x1f8c17281530452 0x1f5c4fe8a990ef2)) (q (w 0x25e43e181190fa6 0xe4c2c881c90076 0x244454d807704aa 0xbbc05a89f7069a) (w 0x162447988d301b2 0x9cc6f2403b875e 0x95401d81c904a6 0xbbc258862b1536))) (q (q (w 0xebc2c38589016a 0x1dd454c819e8077 0x27342aa822d13ea 0x234c06c850f0a2e) (w 0x1fe612806711e6 0xc6c3fa81790019 0x1fc04fc2ef0117 0x152c61280670076)) (q (w 0x19c01d809e80ff 0x27d204fc54b184a 0x145c4e6855504fa 0x23cc03f809f0a1e) (w 0x1fe2a58c2500ce 0x273204ac09509d1 0x2d42c185870062 0xf52018c51b0116)))) (q (q (q (w 0xaac03287e703a6 0xcf2032c8af075e 0x192c4bc86570542 0x25e204fc6a10a82) (w 0xa842e9833d005a 0x27c125865b0ca2 0x1a843158ac1048e 0x44409d834a805b)) (q (w 0xb40728064813f 0x95403b8031013e 0x24443158a9b0726 0x162405a81c30b26) (w 0xd341d7808b0b0e 0x152c016c51b11e6 0x188c612807f00ce 0xc661289f7184a))) (q (q (w 0x1022013c62d004d 0xa44bc406586ae 0x161c0eb4029800e 0xfdc71840678b06) (w 0x131c69d84e9012a 0x240088b4680ff 0x2636b80331a1a 0x27d402288371399)) (q (w 0x1ac403f40118052 0x143c0bc80670a1e 0x152c4798555139a 0x263c008802913ea) (w 0xc44c781c10062 0x263c0e28011984a 0x460088bc10062 0xc626084bf0cc9))))) (q (q (q (q (w 0xd6406c80931b4d 0x142c0f1800c8067 0x464019407f8a2e 0x22bc25c818e8067) (w 0x1bac3848621081a 0x1de41ac869f0022 0x58c3a788810f9a 0x263c01489f50592)) (q (w 0x263c41a89f711a6 0x2c0b24093937e 0x143c12086b103ce 0x18bc125865a8017) (w 0x83405a85930012 0x143c0058ba71946 0x704014823d098e 0x264c7809312f2))) (q (q (w 0x1c22005c2af00cd 0x21ec17684d9029a 0x1dd43388a9914aa 0x25634f815506de) (w 0xd4314826d01e5 0x90404a8111041a 0x27340e0823d0432 0x36400886eb0012)) (q (w 0x1c6401489f506b2 0x25e40e088f3038e 0x27dc469898f0126 0x27dc37587b28013) (w 0xa44fa89790592 0x23cc3108045139a 0x8f40fb8d2f0382 0x2ed201ac98f0012)))) (q (q (q (w 0x7ac0428165190a 0x854106409383ee 0x83c04982650282 0x145c0fb81c1006a) (w 0x263c014823d0012 0x70401988f28013 0x27d446981b71222 0x1d44bc898f0052)) (q (w 0x272019c8d30012 0x82c111839b0afe 0x1c240b5808d0122 0x6340c8806502e2) (w 0x1e0454c887b0f0e 0x1a7c0a987750ee6 0xd6375835901b2 0xd4088800b17bd))) (q (q (w 0x27d44d489e90022 0x234c00480750052 0x6dc48880330dae 0x70447981c7115e) (w 0x2e4df89f7131e 0xce14187750459 0xa44fa801106b2 0x2c4e680e1131e)) (q (w 0x263c41a800911a6 0x1b2452985a68017 0xd2032c11901ea 0x1fc457811100de) (w 0x442a18627038e 0x1b5c25989a913d2 0x278c03289790192 0x27340db8911021a)))))))) (q (q (q (q (q (q (w 0xa44fa8009008a 0x2c2ff88d3131e 0x263c0e088f313ee 0x12a4080823a8013) (w 0x9f402788e30eea 0x234c312802b139a 0x22005c241137e 0x13e4fb80358e5a)) (q (w 0x23cc1a6800b05dd 0x18c13e400b8012 0x13c4fa40658ad6 0x2e0058065009f) (w 0x22a019c0331399 0x143c00485630076 0x3641a68033009e 0x2c004801111e6))) (q (q (w 0x1c44fb400b91a6 0x242b58063139a 0x262005c04f0016 0xf422085b1096a) (w 0x7dc04283e303ce 0x3a43468ca28067 0x2e9c471807f0076 0x145c00486d70192)) (q (w 0x145c0fb80330016 0xce00580450216 0xa844bc838d05d1 0x384350863d0066) (w 0x23cc4698045139a 0x13c00589f70012 0x145c2b5804c8067 0x27dc31180330016)))) (q (q (q (w 0x3244bc40338012 0x278c149805b0c96 0x18f42ff810d156a 0xcc02289cd0012) (w 0x2c4fb84b311e6 0xcc01a89f48067 0x15ac038403393ee 0x27dc02289cd0012)) (q (w 0x27dc311800b0066 0x2e3c180098012 0x242b1802d13ed 0x23c488403385de) (w 0x120c0e181b1115e 0x444fb802d11c6 0x23cc1a689a913d2 0x1d3466c82ef0012))) (q (q (w 0x11cc3e287cd13fa 0x23cc01989cd01ca 0x464f1800b0592 0x1a44190807717d9) (w 0x238c6c281b10d12 0x2c1d789f7005a 0x25e428d813b0dae 0x2c17780090022)) (q (w 0x238c32180468023 0x2400589f7005a 0x1cb400540118022 0x6ec4fb801113ea) (w 0x206c26c40098012 0x136c0188c828017 0x1dd43bb8a55100a 0x32005c0750016))))) (q (q (q (q (w 0x362c380670ac2 0x2792004cc250011 0x9444240118e5a 0x184c4ec40258166) (w 0x25a018c009005b 0xa2c0b6403386b2 0x1df442b863f0492 0x130c26287290246)) (q (w 0x1e2457a888d00d6 0x374c3eb87d90ee6 0xcc1cc87c307e2 0x15f4375811b06f6) (w 0xd6405f86a88067 0x28e4488811b01b2 0xa44fa800913b2 0x263a01ac8d3131e))) (q (q (w 0xd601a88f30382 0xc601a8c050061 0x27640e2861d131d 0xc64fb80310012) (w 0x2f44028812112e5 0xee5e088d6806b 0xf601880f10039 0x276a022c29b1195)) (q (w 0x2f04463404781e2 0xdd45e08744809b 0x2efc018404f8592 0xc44e2805b8a4a) (w 0x6dc48540638012 0x1c6c3e289fd0f86 0x18c004898713ba 0x1941ac820280cb)))) (q (q (q (w 0x2774269804712e2 0x18c0188009130e 0x11c39680311706 0x244ee80310012) (w 0x2b942b18b5680c7 0x72c00e80af00cb 0xd6402f40678062 0x25bc0e08e2f11d6)) (q (w 0x18c0bb85251706 0x2f3c4c2406b8062 0xc40e5806700d6 0x17c412897280cf) (w 0x89c35083590aaa 0xe0c500406b81c2 0x89c02f833f077a 0xc4403580a701c2))) (q (q (w 0x2e0c5e8881d036e 0x18c01880cf047a 0xb242178e6e80d7 0x1be031822712ce) (w 0x259c03783031325 0x2e0c033806b00c6 0x9bc67240678062 0x2b942b181de80d7)) (q (w 0x9f419b843480df 0x24312806f024e 0x19c01881cb17a2 0x1be20e80630242) (w 0x159427480cb00bd 0x1cb4707833711ee 0x1a9c2928ae50d06 0x18c09080310396)))))) (q (q (q (q (w 0x274202fc067069e 0x7402f80718e5a 0x17e018806700de 0x270a032c1cb00c9) (w 0x1a04396801515aa 0x19c01881cb15ca 0x540388066802b 0xc200ac05f007a)) (q (w 0x25f4033830d00ca 0x2e0c00a896f0062 0x50c03140158062 0x25f201ec01500ce) (w 0x18c03380150586 0x560188b83007a 0x2f444c4800112e5 0x158c01340018062))) (q (q (w 0x40d38967062e 0x5403180310012 0xcc15b81ce8003 0x26244b980350592) (w 0x40438075103a 0x540188bd100c6 0x13f42be87548003 0x60c0d383f500ea)) (q (w 0x69c4b38063002a 0x603180150002 0x40678b771305 0x1b8408b40018062) (w 0x2f44000841d0022 0x1b844b740278062 0x69c3968227003a 0x40318031004e)))) (q (q (q (w 0x2ddc4da4027802a 0x1cb4113801d0dc2 0xc40318001004e 0x9e5e889e68003) (w 0x25f2019c0010062 0x18c0008033034e 0x44c94015802a 0xce0188015019e)) (q (w 0x600a800104c1 0x2ddc4b682c31369 0xc400a80330002 0x60188b8300c6) (w 0x5608d857d09f9 0x22fa019c003015d 0x444f340359706 0x72008c03117a2))) (q (q (w 0x16c018401d8dc2 0xc4a01ec001034a 0x15f41cc87c90086 0x1bac45b87450592) (w 0x2e0c01d81b7117e 0x1b1c01e84bd044e 0x1145e888cd07ea 0xc400482891182)) (q (w 0x6dc3a2403b8002 0x1f6c0d481da8087 0xc414488cf097a 0xf4113803b069e) (w 0xd40048001008a 0xee01880010512 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8053497881),(1,16979255381),(2,544992185599828009),(3,16980123703),(4,14429388853),(5,3133412609026184436625187035770770930866003988),(6,122610177990869),(7,121),(8,1134973083640668213),(9,74357940782199408543555636),(10,4685864846374794895368),(11,7896161332229927927872),(12,4081456981274068874095027312495222590781431849),(13,70126183936238790938525736),(14,16711852156),(15,15503564852),(16,9150287705672744869909),(17,1745097),(18,74961444555905329372528742),(19,16711139430),(20,139104865493112),(21,16980304085),(22,136353804157048),(23,972895731307413637),(24,16643981365),(25,139102448705600),(26,136899398647832),(27,963870386418819095),(28,15503646772),(29,65975597047848),(30,8053751861),(31,1361640227110556674282218210300957995782918732246064553310900342276100),(32,19608222563471558884526943829047427094),(33,869278296805138455),(34,117655797940248),(35,136903559970902),(36,8120885333),(37,8053940326),(38,136902620020760),(39,616541895934415287239779459113),(40,16710942744),(41,103366374359080),(43,12483698728),(44,16712122408),(48,1062187615950208848628499587097),(52,118210990121106),(53,139103791972516),(54,12013690932),(60,84121834545192),(61,9002970472558433034292),(62,110510113611816),(64,84121834528808),(65,16912449560),(68,9335047911177783246888),(80,3791394847026880089692596381216815180366790660),(81,232759024215745508842280312857),(82,524947026748403106550892535833),(86,963886880704634934),(91,16711753881),(93,106115557081140),(94,3394583743570108399636),(96,9335070434673411792948),(97,89464311009554755215458329),(98,1139508573870653492),(99,10367601624420723245078),(100,1044953324943122615),(103,16711688264),(105,1261030437330010129),(106,110513871790191),(113,71939794170722952454520884),(115,25692699261630871540932613),(117,84122639949876),(118,1040450275608510671),(119,1098981673708707892),(120,2072825),(124,2150158272886700134584116373004294),(127,97867072053300),(129,118211795460148),(130,117107988668468),(132,11073388584),(135,136347294294101),(138,11437512784544503373843),(143,9076667382909312073768),(148,138552828133500),(149,1117010369560707136),(155,824242854582845526),(173,16980295766),(175,6896306499370610955911931900362758),(178,1044931881580167208),(183,139102986289204),(185,1098968479300739124),(189,4280036485001132613657),(191,9076766458802043297844),(192,139104932782233),(195,138004548583588),(196,292182262238226977200959291400),(197,136905708208168),(204,7181353014),(205,262470492369558262365773406226),(206,609136623999638260204197675048),(211,3800421132487614603289),(220,136899466346550),(230,548888),(232,1044926384022028328),(236,14362271799),(238,16980492489),(241,1108005919353659542),(244,106115691372596),(245,9798992004),(246,1117010369560412188),(250,70126183859667699789512744),(251,15638011944),(260,100617059360808),(269,26297272838396777641328665),(270,1035923583015108649),(274,287228386387060127503889965081),(275,8322211925),(278,84633957858870501090467860),(279,1139548157161881652),(281,136903425425432),(284,1044931881714614312),(286,12953460776),(288,1908776),(290,1130522268155822230),(294,4685864852973475381279),(300,12483674284),(302,16644751446),(303,139103053734094),(314,1121499673254854708),(317,15237402456538739040278),(324,16711360552),(342,26297162171439285639913479),(355,127557644099636),(362,12282388532),(363,12550823988),(367,116556286443604),(377,136902687572054),(378,103365100077108),(379,1098976176620339252),(380,1098981675118002228),(381,1107989974219931700),(382,9002857882567748780084),(388,1396149973036613654),(394,14362550358),(395,1139528367697477686),(398,106115556941876),(409,2007092),(413,1139528367697231896),(430,9150337241971252297848),(431,139100906020916),(436,139100905906228),(439,287229897544375161693055123464),(442,31133049917338539434254358),(443,103363288014900),(444,139100100599860),(446,139100905914420),(447,1491011),(448,614092010897345122198344368180),(451,124807187562548),(452,74961333785319406343454750),(463,1139542110049198132),(468,105015642783903),(469,9150274177277985431593),(474,16979828788),(476,959376132037197876),(481,100615582687284),(491,9113736524087724113972),(524,68627683121558699099494753616242483238),(527,7261394823392441142174833466449958),(533,51676131947705964314789847773126770708),(535,4612077878327770497053),(550,73753035303672658330419349),(559,89464347903039054343864345),(560,1139547059529613432),(614,1108005919353659527),(620,1531274456545656852),(624,1121531561642000436),(625,14647106643980540108804),(655,118210990121095),(674,10957937967175269867545),(683,139103792021668),(751,7932955736241568268447),(779,136352394838046),(781,732948758678933967724783665156),(798,16980189360),(805,131407076245678),(841,1117014217918627960),(887,28412966773666026614890504),(888,4685864854621132136473),(902,131407143190700),(910,131404123218092),(923,1751936540138848260),(927,129659876868988179732037639),(928,1823994134176776196),(930,711652309847171095),(941,87421375479832),(956,3514649),(960,3416349),(977,10330568534579856269337),(980,3481897),(991,9076694401208206639236),(1052,309520071806429696615512195092),(1059,3383655),(1071,864774699862695960),(1106,900799093062967305),(1168,16980082875),(1222,9150274177279461875735),(1278,3383607),(1305,119307280253000),(1306,119305065267224),(1309,136347495432222),(1322,3416405),(1340,16980345020),(1357,16980222140),(1384,11437553318590417354790),(1400,136352327770232),(1402,3514711),(1413,16712122600),(1436,11437553313091718209561),(1446,11437373174605322436639),(1466,89464347903039054343880729),(1467,2040009),(1469,2040054),(1473,2039991),(1481,2150128559605231334346751075393563),(1489,1108005919353659590),(1491,9150553435095270719608),(1492,1108003719927611542),(1496,314470321470415540720478142508),(1500,16712122569),(1503,2040024),(1504,2039961),(1512,2040039),(1516,15973556400),(1519,1108007568553975958),(1526,16980590780),(1527,1035945576267300947),(1538,136347831435329),(1540,1108016912255041711),(1554,2040023),(1559,7379517371482253041727),(1562,3394583752915957235732),(1572,287229897544285106193786150932),(1633,2287643984011888607240),(1636,108202698242201285109932073),(1650,16980590812),(1683,2040021),(1734,16711868569),(1739,136905574121687),(1769,15237433991081979469849),(1799,136905774579814),(1827,12618144951404268347417),(1836,954875284611965077),(1847,105557411479580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x13c46081ab1169 0xb24217803100a2 0x401d8045044e 0xc45e0803d0012) (w 0x13c5e08034809f 0xfa01ac0310002 0x17f435289f10032 0xd439685e707ea)) (q (w 0x4943a08031044e 0xdd42718857055a 0xec25e82c901ce 0x7340048045007a) (w 0x11400180110002 0x24000803d006a 0x89c39680348007 0x40048045007a))) (q (q (w 0x6600088d70023 0xc00c80110371 0x33c42f40038062 0xf411380310006) (w 0x235c0048001008a 0x2dc02640098002 0xc400480030002 0x56c4ed4001801e)) (q (w 0x261d485de8007 0x4606482930c95 0x1382006c1e30019 0x3c4fa85130d9e) (w 0x41401740198002 0x660158018805f 0x4084824100d5 0xb6007802c8057)))) (q (q (q (w 0xd7c49040198032 0x7400c40318002 0x232a00ec72d0033 0x3c4694035862a) (w 0xf6007898e8077 0x71401d401d803a 0x106200ec01d007f 0x3c4fb404d93fa)) (q (w 0x1ea00ec01d009f 0x4017405180da 0x1460008050805f 0xb1c0b2835d0471) (w 0x4240288241047a 0x1464c780010666 0x16e0078c050031 0x2f7a028c00f00a2))) (q (q (w 0x23ca006c50f001a 0x17e000800f0206 0x1cdc04d83f90e7d 0x33406b861b0f1a) (w 0x1f5c3d4877902a6 0x22bc08c8b390faa 0xdfc0db81c71222 0x179c0fd80750602)) (q (w 0x26fc396898f0002 0x14400e801913ee 0x3c4ec805f0046 0x13341dc8ba280bf) (w 0x3b4349802509d2 0x143c02f89e30da6 0x3c19989d9098e 0x15f437740258002))))) (q (q (q (q (w 0x643968a3b0732 0x14400e802500ea 0x27dc0078023137e 0x5240f54019801e) (w 0x143c006802f0282 0x644bc89d90dae 0x54488400d801e 0x740288075036e)) (q (w 0x8c4df800d07ea 0x16c4c7803913c6 0x400c800f12f2 0x36693800f13ee) (w 0xdd433786710081 0x7d200ac3f503f6 0x7aa00cc1eb0102 0x418e80ef06ee))) (q (q (w 0x7403e844c803b 0x8f417a838702ca 0x4240068333063a 0x31a00ec0010482) (w 0x11a011c157017a 0x341194025844e 0x10600789cc805f 0x222017c00d005e)) (q (w 0x4015825f0952 0x11e00082f68057 0xbf2028c00105f1 0x4075405b8002) (w 0x18e000806c80bf 0xb52032c0010665 0x416b40678002 0x1b6000836880d7)))) (q (q (q (w 0xde2037c0010175 0x41be40718002 0x1ee000838080ef 0xbea03ec0010711) (w 0x4117407f8002 0x216000839e8103 0x3fa043c00104e9 0x41da40898002)) (q (w 0x23600083c28117 0x5ba047c00107ad 0x40f440918002 0x25600080c08127) (w 0xe204bc0010189 0x407140398002 0x7e000801e8133 0x42204dc0010639))) (q (q (w 0x40bf409d8002 0x29e0008172813f 0x4a029c00100a5 0x408f40138002) (w 0x7dc28f80188003 0x2a604e8065014e 0x89c041802b0069 0x25c12c40ab805e)) (q (w 0xc4149806300be 0x17e31e81dd00d2 0x33245f683ef0489 0xecc088866f067e) (w 0x211c3f483090616 0x8c43d287a913fa 0x70c45782ab00e6 0x146c00789bf0bce)))))) (q (q (q (q (q (w 0x7ec364838d00be 0xbc11380030302 0x60401e80ab0106 0x89c04181c50006) (w 0x309401d405f805e 0x3402f833b00c7 0x604027405f8106 0x20c46b82270006)) (q (w 0x2ea2001c05f005e 0x2a4047844d0d1a 0x74402a801b001a 0x194053801900f2) (w 0x124602401b813a 0xa2400d80350256 0x59402b806b008e 0x714053801900f2))) (q (q (w 0x2742dc800d00ca 0x365c01d40198482 0xc00c824100ca 0x2ddc047401b805e) (w 0x232c02488d300b2 0x27412080190036 0x66001802f001a 0x36340e2800f15e1)) (q (w 0xd4c1d583b28037 0x27f43f181bb03da 0x6c4488838b169a 0xd60068531177e) (w 0x11e2f3898d0029 0x1563648bbf137e 0x1360fd86c90099 0x15429980471465)))) (q (q (q (w 0x1140fd86c9006a 0xc00c801b001e 0xd45e0812a806b 0xc00681c50036) (w 0x234a01ac0630037 0x1d6a022c049177e 0x543a288d70e5a 0x1240228a350bce)) (q (w 0x6400d80351196 0xe00186c9005e 0x3400f870d0131 0x5400789e2802b) (w 0x18940ad8031184a 0xbc3968083044e 0x3c5e0800313ee 0x7140078bc1131e))) (q (q (w 0x23345e8803a8033 0x27d2001c0030032 0x66612802b001e 0x6e612804f0e5a) (w 0x77431e80710e39 0x154c5d8401f8062 0x57c15385c70a9e 0x8c4331866f059e)) (q (w 0x1ea408e8ad107e6 0x29544fe8847009a 0x1dd43b987771986 0x26fc11680750bce) (w 0x22c4798021003e 0x3c4e689e913ea 0x30941bf800d03f6 0x7e1c686c5029e))))) (q (q (q (q (w 0x27d431280310029 0x309400f800f13c6 0x6c3968c25009e 0x56612804f0006) (w 0x3409480f108c1 0x3404780588037 0x271200fc241013a 0x1cb400d402b814a)) (q (w 0x27da017c015001e 0x7c4fb403596ee 0x3440504035806a 0x10ac21b8a5501be) (w 0xfbc1fd83ff0fa6 0x12f4090821b0612 0x6b448a403b8d3a 0x5ec47b803b0716))) (q (q (w 0x383c34e89f103f6 0x14bc5dc82f313a2 0x342ff84b313ee 0xee01a801b03b2) (w 0x30bc66181bf1149 0x1a740bd88e9035a 0x340fd802b034e 0x154407c402b8242)) (q (w 0x4540cd84d709ba 0x29544fe827b03f2 0x1dcc661857b0aee 0x1e8c1c580a30eea) (w 0x89447781ad121a 0xb7c4dc869d00ea 0x484015804b17de 0xec4fb8bd113ba)))) (q (q (q (w 0x3c00d802f006a 0xdfc006801503b2 0xe6462440158006 0x23cc01085551476) (w 0x1a74001814f0382 0x544c7800713ea 0x3094006800f139a 0x6e612800f13ee)) (q (w 0x8a00fcb77003d 0x39bc06d80238aaa 0x48400f81fb049a 0x4ac4c384bd004a) (w 0xae0ec800d130a 0xbe02e855506dd 0x7b4010810f097a 0x27644e6804302ca))) (q (q (w 0x90400f823d003a 0x1c094814f013a 0x93430b4035801a 0x33c4ec89cd097a) (w 0xee006800f083a 0x10e4ec81a7137d 0x6dc06185451215 0x33c04781a703a6)) (q (w 0xec02185fd1616 0x34015803503f6 0xc00a801b001e 0x26245e8812a8057) (w 0x7b4010802e8077 0x27411e801d02ca 0x12f434e814f001a 0x354457401d93b2))))))) (q (q (q (q (q (w 0x1dcc44580d30e52 0x15f47238dd315ea 0x7451d81210732 0x33c4ec8121097a) (w 0x1bac0ec841d0bfe 0xb7c01d80070252 0x7b200ec00f001a 0x27644df82250382)) (q (w 0xb7c00381290d3a 0x32c043402f801a 0x23bc2be809b0312 0x1d41128121121a) (w 0x33c4e981b70d0a 0xbc5e885fd1616 0x4a434e801d006a 0xac16f803b000e))) (q (q (w 0x6c00781d9001a 0x8a003c003002a 0x53c0e081ed0042 0x33c4e6812103b2) (w 0x264c01a81fb034e 0xcc0948003001e 0x6c00a800713ba 0x9c4fb4003801a)) (q (w 0xe00780070006 0x1e36785190315 0xc612800f12f1 0x32c04d8050802b) (w 0x15f4378818911c2 0x1d434288ff006e 0x259c0678b0b036e 0x2f0400f88bf0e5a)))) (q (q (q (w 0x25ec36189790bfa 0x5418b8971015a 0xc006896f00ca 0x1182001c00312fa) (w 0x20e200ac129004a 0x1a740a781ed0042 0x6e4ec84bd002a 0x1dc34082090339)) (q (w 0x344e782410aae 0xc029809d00ce 0x640078014803b 0x3c602800d003a) (w 0x82411c4015803e 0xf200cc23d00de 0x14c36b8001000e 0x4aa000c0150006))) (q (q (w 0x34120801f0032 0x540018053013a 0x3402040018002 0x1efc1228080800f) (w 0x4dc009851b013e 0x13c40338065011a 0x4e01880030dae 0xc00386d716f5)) (q (w 0x18f42ff8010802b 0x46001803903ba 0x191c04a8ba7064d 0x1a1c37c8085053a) (w 0x19c6728a790122 0x2e4a00cc0030dae 0x13640c6848307a6 0xec400c854b04be))))) (q (q (q (q (w 0xaac45784b90cae 0x66415082a3054e 0x18944d4830109e2 0x29543c089bf11e6) (w 0x22c010822d0eea 0x541d7801311a6 0x6600080030022 0x16c00ece59030d)) (q (w 0xcfc0e98a9b17da 0xe4c00c83b308be 0x1894033800d00ca 0xe44f189bf0bce) (w 0x1de43f587770f52 0x234c0458021045a 0x4400a83af0026 0x22ba00cc0010006))) (q (q (w 0x7e00082ab036a 0x25c0408a9b0039 0x74c004824f00da 0x7c5ba845f03e2) (w 0x1ddc3d480191222 0x234c4df822d0bce 0x4c00880210062 0x278c4fa808b0c4a)) (q (w 0xe4033800d001e 0x400a8003075e 0x3c4fb872d009e 0x144fb4009984a) (w 0x4001803913ce 0xb2002c00d0082 0x972008c72d0012 0x2e0c0048011000a)))) (q (q (q (w 0x179400b40058006 0xf2004c989131e 0x107a008c005007e 0x30d4005866d109a) (w 0x8b41b785e700c2 0x71c5ec88a5137e 0xe44f180010022 0x27d42aa869d0006)) (q (w 0x23cc002898f0052 0xcfc604828f0042 0x7c403d821d0112 0xc7c0888149174e) (w 0x24c36086d700fe 0x3c4c789e313b2 0xc040328199000e 0x4001803900ce))) (q (q (w 0x1e008814f000a 0x244408d81c10035 0x13c4095800f139a 0x44002800d000e) (w 0x1f44ec4007809e 0x140018301131e 0x2e0078007032e 0xc01c800d0011)) (w 0x2c27880050002 0x40db80068003 0x31706 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h44 h64 h80 h81 h92 h112 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,Z1788,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z181,Z3879,Z181,Z181⟩,(R u21 Z1133 21),Z1957,(R u121 Z2936 121)⟩,⟨⟨Z503,Z3966,Z503,Z503⟩,Z1341,Z2214,Z3158⟩,⟨⟨Z677,Z4066,Z677,Z677⟩,Z1551,(R Z2406 u48 48),Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,Z989,Z1822,Z2753⟩,⟨⟨Z319,Z3904,Z319,Z319⟩,Z1182,Z2011,(R u57 Z2956 57)⟩,⟨⟨Z522,Z3993,Z522,Z522⟩,(R Z1390 u92 92),Z2259,(R u64 Z3220 64)⟩,⟨⟨(R Z749 u16 16),Z4089,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1582,(R u114 Z2573 114),Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1041 u92 92),Z1870,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z441 65),Z3925,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1227 120),(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨⟨Z554,Z4027,Z554,Z554⟩,Z1501,(R u37 Z2296 37),Z3325⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z4112,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,(R u37 (R u1 Z1666 1) 37),Z2610,Z3559⟩⟩,⟨⟨⟨Z149,Z3835,Z149,Z149⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2917 57)⟩,⟨⟨Z475,Z3945,Z475,Z475⟩,Z1296,Z2156,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u80 Z596 80),Z4047,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1529,(R u112 Z2366 112),Z3399⟩,⟨⟨(R u114 Z922 114),Z4149,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1753,Z2647,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,Z1799,(R u120 Z2690 120)⟩,⟨⟨Z188,Z3883,Z188,Z188⟩,(R u21 Z1144 21),(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨⟨Z507,Z3970,Z507,Z507⟩,(R Z1362 u28 28),Z2220,Z3183⟩,⟨⟨Z690,Z4072,Z690,Z690⟩,Z1558,(R u112 Z2415 112),Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,(R Z1842 u44 44),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z365,Z3908,Z365,Z365⟩,Z1194,(R u120 (R u112 Z2045 112) 120),(R u121 Z2976 121)⟩,⟨⟨Z531,Z4006,Z531,Z531⟩,Z1447,Z2263,Z3237⟩,⟨⟨(R u80 Z805 80),Z4097,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1591,(R u114 Z2583 114),Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3786,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),(R u37 Z1879 37),Z2851⟩,⟨⟨Z455,Z3929,Z455,Z455⟩,(R u57 Z1239 57),(R u121 Z2096 121),(R u57 Z3014 57)⟩,⟨⟨Z558,Z4032,Z558,Z558⟩,Z1510,Z2325,Z3331⟩,⟨⟨(R u80 Z824 80),Z4118,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2618,Z3566⟩⟩,⟨⟨⟨Z155,Z3859,Z155,Z155⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨⟨Z480,Z3949,Z480,Z480⟩,(R Z1311 u28 28),Z2166,Z3105⟩,⟨⟨Z621,Z4051,Z621,Z621⟩,Z1537,(R u112 Z2370 112),Z3412⟩,⟨⟨(R u114 Z927 114),Z4156,(R u114 Z927 114),(R u114 Z927 114)⟩,(R u114 Z1757 114),Z2667,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,Z1809,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z262,Z3895,Z262,Z262⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,(R Z1366 u28 28),Z2251,(R Z3205 u128 128)⟩,⟨⟨(R Z697 u16 16),Z4077,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1562,(R u112 (R u80 Z2468 80) 112),Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1014 u28 28),Z1851,(R u114 Z2796 114)⟩,⟨⟨(R u80 Z397 80),Z3916,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u120 Z1215 120),(R u120 (R u112 Z2051 112) 120),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z542,Z4017,Z542,Z542⟩,(R u21 Z1467 21),(R u112 Z2267 112),(R u64 Z3277 64)⟩,⟨⟨(R u112 (R u80 Z810 80) 112),(R Z4101 u127 127),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,(R u64 Z1621 64),(R u114 Z2590 114),Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z463,Z3935,Z463,Z463⟩,(R u57 Z1251 57),Z2112,(R u121 Z3029 121)⟩,⟨⟨Z567,Z4036,Z567,Z567⟩,Z1514,Z2346,Z3341⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4123 u127 127),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1712,Z2630,Z3572⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,(R u85 Z1109 85),(R u37 Z1914 37),(R u57 Z2928 57)⟩,⟨⟨Z492,Z3955,Z492,Z492⟩,Z1331,Z2170,(R u57 Z3117 57)⟩,⟨⟨Z654,Z4055,Z654,Z654⟩,Z1541,Z2380,Z3428⟩,⟨⟨Z936,(R Z4160 u127 127),Z936,Z936⟩,Z1770,(R u114 Z2676 114),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,Z982,Z1815,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z297 u69 69),Z3900,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u57 Z2949 57)⟩,⟨⟨Z518,Z3983,Z518,Z518⟩,Z1384,(R u112 Z2255 112),Z3209⟩,⟨⟨Z736,Z4081,Z736,Z736⟩,Z1572,(R (R u112 Z2482 112) u128 128),Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u92 92),Z1866,Z2823⟩,⟨⟨(R u1 Z421 1),Z3920,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1221 120),(R u120 (R u112 Z2057 112) 120),(R u57 Z3000 57)⟩,⟨⟨Z547,Z4021,Z547,Z547⟩,(R u85 Z1482 85),(R u37 Z2278 37),Z3319⟩,⟨⟨(R u80 Z815 80),Z4107,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u80 Z1640 80),Z2594,Z3531⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1895 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z471,Z3940,Z471,Z471⟩,(R u121 Z1271 121),(R Z2139 u44 44),Z3052⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4040,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1519,(R u112 Z2356 112),Z3352⟩,⟨⟨(R Z906 u50 50),Z4130,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1749,Z2643,Z3579⟩⟩,⟨⟨⟨Z175,Z3872,Z175,Z175⟩,Z1128,(R u101 Z1936 101),(R u121 Z2932 121)⟩,⟨⟨Z499,Z3961,Z499,Z499⟩,(R Z1337 u92 92),(R Z2193 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z663,Z4062,Z663,Z663⟩,Z1545,Z2399,Z3437⟩,⟨⟨Z944,(R Z4167 u127 127),Z944,Z944⟩,Z1775,(R u120 Z2680 120),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R u1 Z5 1),(R u1 Z5 1)⟩,Z957,Z1796,(R u114 Z2687 114)⟩,⟨⟨Z182,Z3880,Z182,Z182⟩,(R u21 Z1140 21),Z1958,(R u121 Z2937 121)⟩,⟨⟨Z504,Z3967,Z504,Z504⟩,Z1353,Z2217,(R u64 Z3161 64)⟩,⟨⟨Z678,Z4067,Z678,Z678⟩,Z1553,(R u112 Z2409 112),Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,Z1828,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R Z323 u5 5),Z3905,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1187,(R (R Z2035 u48 48) u56 56),(R u121 Z2973 121)⟩,⟨⟨Z525,Z3995,Z525,Z525⟩,(R Z1391 u92 92),(R u112 Z2260 112),(R u64 Z3221 64)⟩,⟨⟨Z750,Z4090,Z750,Z750⟩,Z1584,(R u114 Z2577 114),Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u37 Z1873 37),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z446 65),Z3926,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1228 120),(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨⟨Z555,Z4028,Z555,Z555⟩,Z1503,(R u101 Z2304 101),Z3326⟩,⟨⟨(R u112 (R u80 Z821 80) 112),(R Z4113 u127 127),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,(R u37 (R u1 Z1672 1) 37),Z2613,Z3560⟩⟩,⟨⟨⟨Z150,Z3840,Z150,Z150⟩,(R u21 Z1082 21),Z1905,(R u57 Z2918 57)⟩,⟨⟨Z477,Z3946,Z477,Z477⟩,Z1305,Z2158,(R Z3102 u92 92)⟩,⟨⟨(R u80 Z602 80),Z4048,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1530,(R u112 Z2367 112),Z3403⟩,⟨⟨Z923,Z4151,Z923,Z923⟩,(R u114 Z1754 114),Z2655,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z1800,(R u120 Z2691 120)⟩,⟨⟨Z189,Z3885,Z189,Z189⟩,(R u21 Z1145 21),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z508,Z3971,Z508,Z508⟩,(R Z1363 u28 28),Z2221,Z3192⟩,⟨⟨(R Z692 u16 16),Z4073,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1559,(R u112 Z2417 112),Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1005,(R Z1843 u44 44),(R u120 Z2793 120)⟩,⟨⟨(R Z375 u16 16),Z3912,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1199,(R u112 Z2048 112),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z532,Z4011,Z532,Z532⟩,(R u21 Z1452 21),Z2264,(R u64 Z3265 64)⟩,⟨⟨(R u80 Z806 80),Z4098,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1596,(R u114 Z2586 114),Z3514⟩⟩,⟨⟨⟨Z113,Z3789,Z113,Z113⟩,(R u21 Z1057 21),(R u37 Z1885 37),(R Z2858 u127 127)⟩,⟨⟨Z459,Z3930,Z459,Z459⟩,(R u57 Z1242 57),(R u121 Z2100 121),(R u57 Z3015 57)⟩,⟨⟨Z559,(R Z4033 u127 127),Z559,Z559⟩,Z1511,Z2329,Z3335⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4119,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1698 65) 101),Z2619,Z3568⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨Z488,Z3950,Z488,Z488⟩,(R Z1312 u28 28),Z2167,(R u57 Z3106 57)⟩,⟨⟨Z622,Z4052,Z622,Z622⟩,Z1538,(R u112 Z2371 112),Z3424⟩,⟨⟨(R u114 Z928 114),Z4157,(R u114 Z928 114),(R u114 Z928 114)⟩,(R u114 Z1758 114),(R (R Z2670 u50 50) u56 56),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,Z1811,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z270 u5 5),Z3896,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u121 Z2945 121)⟩,⟨⟨Z513,Z3979,Z513,Z513⟩,Z1367,Z2252,(R Z3206 u128 128)⟩,⟨⟨(R u80 Z709 80),(R Z4078 u127 127),(R u80 Z709 80),(R u80 Z709 80)⟩,Z1563,(R u112 (R u80 Z2470 80) 112),Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3743,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1015 u28 28),Z1855,(R u114 Z2797 114)⟩,⟨⟨(R u1 Z408 1),(R Z3917 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1217 120),(R u120 (R u112 Z2054 112) 120),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z544,Z4018,Z544,Z544⟩,(R u85 Z1475 85),(R u112 Z2268 112),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨(R u80 Z811 80),(R Z4102 u127 127),(R u80 Z811 80),(R u80 Z811 80)⟩,(R (R Z1627 u16 16) u28 28),(R u114 Z2591 114),Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z466,Z3937,Z466,Z466⟩,Z1256,Z2117,(R u121 Z3039 121)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4037,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1516,Z2347,Z3345⟩,⟨⟨Z883,Z4126,Z883,Z883⟩,Z1723,Z2639,Z3574⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,(R u85 Z1110 85),(R u101 Z1932 101),(R u57 Z2929 57)⟩,⟨⟨Z495,Z3958,Z495,Z495⟩,Z1334,Z2188,(R u57 Z3118 57)⟩,⟨⟨Z656,Z4058,Z656,Z656⟩,Z1542,Z2382,Z3432⟩,⟨⟨Z941,(R Z4161 u127 127),Z941,Z941⟩,Z1771,(R u114 Z2677 114),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z983 u81 81),Z1817,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z305,Z3901,Z305,Z305⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u57 Z2950 57)⟩,⟨⟨Z519,Z3985,Z519,Z519⟩,Z1387,(R u112 Z2256 112),(R Z3210 u128 128)⟩,⟨⟨Z741,Z4082,Z741,Z741⟩,Z1573,Z2488,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,Z1867,Z2824⟩,⟨⟨Z429,Z3922,Z429,Z429⟩,(R u120 Z1223 120),Z2064,(R u57 Z3001 57)⟩,⟨⟨Z548,Z4022,Z548,Z548⟩,(R u85 Z1488 85),(R u37 Z2284 37),Z3321⟩,⟨⟨(R u112 (R u80 Z816 80) 112),Z4108,(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,(R u80 Z1646 80),Z2598,Z3540⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,Z1076,(R u101 Z1896 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z472,Z3941,Z472,Z472⟩,(R u121 Z1274 121),(R Z2140 u44 44),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4043,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1523,(R u112 Z2358 112),Z3375⟩,⟨⟨(R Z908 u50 50),Z4131,(R Z908 u50 50),(R Z908 u50 50)⟩,(R u114 Z1750 114),Z2644,Z3598⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,Z1129,(R u101 Z1937 101),(R u121 Z2933 121)⟩,⟨⟨Z500,Z3963,Z500,Z500⟩,(R Z1338 u92 92),(R Z2194 u44 44),(R u121 Z3138 121)⟩,⟨⟨(R Z666 u69 69),Z4063,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1546,Z2400,Z3439⟩,⟨Z945,Z1782,Z2682,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,Z1797,(R u114 Z2688 114)⟩,⟨⟨Z183,Z3881,Z183,Z183⟩,(R u21 Z1141 21),(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨⟨Z505,Z3968,Z505,Z505⟩,Z1355,Z2218,(R u64 Z3162 64)⟩,⟨⟨Z681,Z4068,Z681,Z681⟩,Z1554,(R u112 Z2412 112),Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,Z1834,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R Z326 u5 5),Z3906,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1188,(R u112 Z2042 112),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z528,Z3997,Z528,Z528⟩,(R Z1392 u92 92),(R u112 Z2261 112),Z3227⟩,⟨⟨Z776,Z4092,Z776,Z776⟩,Z1585,(R u114 Z2579 114),Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R u37 Z1875 37),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z447 65),Z3927,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1229,(R u57 Z2080 57),(R u57 Z3012 57)⟩,⟨⟨Z556,Z4029,Z556,Z556⟩,Z1506,(R u101 Z2310 101),Z3327⟩,⟨⟨(R u112 (R u80 Z822 80) 112),Z4114,(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,(R u37 (R u1 Z1677 1) 37),Z2615,Z3563⟩⟩,⟨⟨⟨Z151,Z3854,Z151,Z151⟩,Z1102,(R u37 Z1906 37),(R u57 Z2921 57)⟩,⟨⟨Z478,Z3947,Z478,Z478⟩,(R Z1309 u28 28),Z2164,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z615 u92 92),(R Z4049 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1533,(R u112 Z2368 112),Z3408⟩,⟨⟨(R u114 Z924 114),Z4152,(R u114 Z924 114),(R u114 Z924 114)⟩,(R u114 Z1755 114),Z2656,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,Z1801,(R u120 Z2692 120)⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,Z1154,(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨Z510,Z3974,Z510,Z510⟩,(R Z1364 u28 28),Z2222,Z3194⟩,⟨⟨(R Z694 u16 16),Z4074,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1560,(R Z2434 u127 127),Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1011 u28 28),(R Z1844 u44 44),(R u120 Z2794 120)⟩,⟨⟨(R Z377 u16 16),Z3913,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1206 u56 56),(R u120 Z2049 120),(R u121 Z2978 121)⟩,⟨⟨Z533,Z4013,Z533,Z533⟩,(R u21 Z1456 21),Z2265,(R u64 Z3268 64)⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z4099,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,(R Z1603 u127 127),(R u114 Z2588 114),Z3515⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120)⟩,⟨⟨Z460,Z3933,Z460,Z460⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R u121 Z3027 121)⟩,⟨⟨Z560,Z4034,Z560,Z560⟩,Z1512,Z2335,Z3337⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4121,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 (R u65 Z1703 65) 101),Z2626,Z3569⟩⟩,⟨⟨⟨Z157,Z3862,Z157,Z157⟩,(R u85 Z1107 85),(R u37 Z1912 37),(R u57 Z2926 57)⟩,⟨⟨Z489,Z3951,Z489,Z489⟩,Z1313,Z2168,(R u57 Z3111 57)⟩,⟨⟨(R Z643 u5 5),Z4053,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1539,Z2374,Z3425⟩,⟨⟨(R u114 Z929 114),Z4158,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1760,(R u120 (R u114 Z2674 114) 120),Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3670,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z979,Z1813,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z293,Z3897,Z293,Z293⟩,(R u85 Z1166 85),(R u101 Z1996 101),Z2946⟩,⟨⟨Z515,(R Z3980 u127 127),Z515,Z515⟩,Z1378,Z2253,(R Z3207 u128 128)⟩,⟨⟨(R u80 Z711 80),Z4079,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1566,(R u112 (R u80 Z2474 80) 112),Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1027,Z1857,Z2799⟩,⟨⟨(R u1 Z414 1),Z3918,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1218 120),(R u112 Z2055 112),(R u121 Z2982 121)⟩,⟨⟨Z545,Z4019,Z545,Z545⟩,(R u85 Z1478 85),Z2269,Z3317⟩,⟨⟨(R u112 (R u80 Z812 80) 112),Z4103,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,Z1634,(R u114 Z2592 114),Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u101 Z1892 101),(R u120 Z2908 120)⟩,⟨⟨Z469,Z3938,Z469,Z469⟩,(R u121 Z1265 121),Z2135,(R u121 Z3040 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4038,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1517,Z2348,Z3347⟩,⟨⟨Z894,Z4127,Z894,Z894⟩,Z1727,Z2641,Z3577⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,(R u85 Z1111 85),(R u101 Z1933 101),(R u121 Z2930 121)⟩,⟨⟨Z497,Z3959,Z497,Z497⟩,(R Z1335 u92 92),(R Z2191 u44 44),(R u57 Z3124 57)⟩,⟨⟨Z657,Z4059,Z657,Z657⟩,Z1543,Z2394,Z3433⟩,⟨⟨Z942,Z4165,Z942,Z942⟩,Z1773,(R u120 Z2678 120),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z985 u81 81),Z1818,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z308,Z3902,Z308,Z308⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u57 Z2952 57)⟩,⟨⟨Z520,Z3987,Z520,Z520⟩,(R Z1388 u92 92),Z2257,(R u64 Z3214 64)⟩,⟨⟨(R Z747 u16 16),Z4083,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1579,(R Z2511 u50 50),Z3501⟩⟩,⟨⟨⟨Z87,Z3757,Z87,Z87⟩,(R Z1039 u92 92),Z1868,(R Z2827 u56 56)⟩,⟨⟨(R u65 Z434 65),Z3923,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1224 120),(R u57 Z2067 57),(R u57 Z3002 57)⟩,⟨⟨Z550,Z4023,Z550,Z550⟩,Z1496,(R u37 Z2287 37),Z3322⟩,⟨⟨(R u80 Z817 80),Z4109,(R u80 Z817 80),(R u80 Z817 80)⟩,(R (R Z1654 u92 92) u128 128),Z2604,Z3543⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R u21 Z1077 21),(R u101 Z1898 101),(R u57 Z2914 57)⟩,⟨⟨Z473,Z3943,Z473,Z473⟩,(R u121 Z1277 121),(R Z2141 u44 44),(R Z3099 u128 128)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4044,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1524,Z2361,Z3384⟩,⟨⟨Z920,(R Z4132 u127 127),Z920,Z920⟩,Z1751,Z2645,Z3604⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,(R u21 Z1130 21),(R u101 Z1938 101),(R u121 Z2934 121)⟩,⟨⟨Z501,Z3964,Z501,Z501⟩,Z1339,(R Z2195 u44 44),(R u121 Z3150 121)⟩,⟨⟨(R Z668 u69 69),(R Z4064 u127 127),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1547,Z2401,Z3445⟩,⟨Z946,Z1783,(R u120 (R u114 Z2684 114) 120),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3658,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z962,Z1798,(R u114 Z2689 114)⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,(R u21 Z1143 21),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨Z506,Z3969,Z506,Z506⟩,Z1358,Z2219,(R u64 Z3174 64)⟩,⟨⟨Z689,Z4069,Z689,Z689⟩,Z1556,(R u112 Z2413 112),Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,Z999,(R Z1840 u44 44),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R Z347 u69 69),Z3907,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1193,(R u120 Z2043 120),(R u121 Z2975 121)⟩,⟨⟨Z530,Z4003,Z530,Z530⟩,Z1393,(R u112 Z2262 112),Z3231⟩,⟨⟨(R u80 Z804 80),Z4093,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1587,(R u114 Z2580 114),Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1048 21),(R u37 Z1876 37),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z450 65),Z3928,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R u121 Z2093 121),(R u57 Z3013 57)⟩,⟨⟨Z557,Z4031,Z557,Z557⟩,Z1507,(R u101 Z2320 101),Z3328⟩,⟨⟨(R u112 (R u80 Z823 80) 112),Z4117,(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,(R u37 (R u1 Z1678 1) 37),Z2616,Z3564⟩⟩,⟨⟨⟨Z152,Z3858,Z152,Z152⟩,(R u85 Z1103 85),(R u37 Z1907 37),(R u57 Z2922 57)⟩,⟨⟨Z479,Z3948,Z479,Z479⟩,(R Z1310 u28 28),Z2165,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z619,Z4050,Z619,Z619⟩,Z1536,(R u112 Z2369 112),Z3410⟩,⟨⟨(R u114 Z925 114),(R Z4153 u127 127),(R u114 Z925 114),(R u114 Z925 114)⟩,Z1756,Z2657,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1808,Z2693⟩,⟨⟨Z261,Z3892,Z261,Z261⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨⟨Z511,Z3975,Z511,Z511⟩,(R Z1365 u28 28),(R u112 Z2250 112),Z3204⟩,⟨⟨(R Z695 u16 16),Z4076,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1561,(R u112 (R u80 Z2465 80) 112),Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1013 u28 28),Z1845,(R u120 Z2795 120)⟩,⟨⟨(R u80 Z396 80),Z3915,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1213,Z2050,(R u121 Z2979 121)⟩,⟨⟨Z541,(R Z4015 u127 127),Z541,Z541⟩,(R u21 Z1464 21),(R u112 Z2266 112),(R u64 Z3271 64)⟩,⟨⟨(R u80 Z809 80),Z4100,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1606,(R u114 Z2589 114),Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R u120 Z2889 120)⟩,⟨⟨Z462,Z3934,Z462,Z462⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R u121 Z3028 121)⟩,⟨⟨Z565,Z4035,Z565,Z565⟩,Z1513,Z2336,Z3339⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4122,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),Z2627,Z3570⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,(R u85 Z1108 85),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨Z491,Z3954,Z491,Z491⟩,(R Z1314 u28 28),Z2169,(R u57 Z3112 57)⟩,⟨⟨(R Z644 u5 5),Z4054,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1540,Z2375,Z3427⟩,⟨⟨(R Z930 u81 81),Z4159,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1765,(R u114 Z2675 114),Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3690,Z35,Z35⟩,Z980,Z1814,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z294 u69 69),Z3898,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u57 Z2947 57)⟩,⟨⟨Z516,Z3981,Z516,Z516⟩,Z1379,(R u112 Z2254 112),(R Z3208 u128 128)⟩,⟨⟨Z724,Z4080,Z724,Z724⟩,Z1571,(R u112 (R u80 Z2476 80) 112),Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3749,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1036 u92 92),Z1865,Z2806⟩,⟨⟨(R u1 Z420 1),Z3919,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1219,(R u120 Z2056 120),Z2999⟩,⟨⟨Z546,Z4020,Z546,Z546⟩,(R u85 Z1481 85),Z2276,Z3318⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z4104,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,(R u80 Z1635 80),(R u114 Z2593 114),Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z470,(R Z3939 u127 127),Z470,Z470⟩,(R u121 Z1268 121),(R Z2138 u44 44),(R u121 Z3041 121)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4039,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1518,(R Z2353 u48 48),Z3351⟩,⟨⟨Z897,Z4128,Z897,Z897⟩,(R Z1735 u50 50),Z2642,Z3578⟩⟩,⟨⟨⟨Z163,Z3871,Z163,Z163⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R u121 Z2931 121)⟩,⟨⟨Z498,(R Z3960 u127 127),Z498,Z498⟩,(R Z1336 u92 92),(R Z2192 u44 44),Z3129⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,Z1544,Z2395,Z3436⟩,⟨⟨Z943,(R Z4166 u127 127),Z943,Z943⟩,Z1774,(R u120 Z2679 120),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z988 u81 81),Z1819,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z309,Z3903,Z309,Z309⟩,Z1180,Z2009,(R u57 Z2953 57)⟩,⟨⟨Z521,Z3990,Z521,Z521⟩,(R Z1389 u92 92),Z2258,(R u64 Z3219 64)⟩,⟨⟨(R Z748 u16 16),Z4084,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1580,(R u121 (R u114 Z2516 114) 121),Z3503⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1040 u92 92),Z1869,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z437 65),Z3924,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1226 120),(R u57 Z2070 57),(R u57 Z3003 57)⟩,⟨⟨Z551,Z4024,Z551,Z551⟩,Z1500,(R u37 Z2290 37),Z3323⟩,⟨⟨(R u112 (R u80 Z818 80) 112),Z4111,(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,Z1659,Z2607,Z3545⟩⟩,⟨⟨⟨Z146,Z3833,Z146,Z146⟩,(R u21 Z1078 21),(R u101 Z1901 101),(R u57 Z2916 57)⟩,⟨⟨Z474,Z3944,Z474,Z474⟩,Z1288,(R Z2143 u44 44),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u80 Z592 80),Z4045,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1527,Z2365,Z3390⟩,⟨⟨Z921,Z4148,Z921,Z921⟩,(R u114 Z1752 114),Z2646,Z3608⟩⟩,⟨⟨⟨Z180,Z3876,Z180,Z180⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u121 Z2935 121)⟩,⟨⟨Z502,Z3965,Z502,Z502⟩,(R Z1340 u92 92),Z2196,(R Z3155 u127 127)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,Z1550,Z2402,Z3446⟩,⟨Z954,Z1785,(R u120 (R u114 Z2685 114) 120),Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
