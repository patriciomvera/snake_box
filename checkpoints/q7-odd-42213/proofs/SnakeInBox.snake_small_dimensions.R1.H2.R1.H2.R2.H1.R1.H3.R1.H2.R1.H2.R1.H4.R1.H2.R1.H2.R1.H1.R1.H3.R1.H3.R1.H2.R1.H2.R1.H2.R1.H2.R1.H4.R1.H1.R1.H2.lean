import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2611504 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (lf 29140078370853) (lf 127008023060679) (lf 66527500509225)) (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 5302181903) (lf 1859763)) (node (node (lf 117110136283283) (lf 16643981347) (lf 117110136283283) (lf 117110136283283)) (lf 93091568025196665124454420) (lf 14564384919) (lf 137455464202430)) (node (node (lf 981886983952621714) (lf 138551887888456) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 139103053717661) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 12101532530700077023240) (lf 15906480301)) (node (node (lf 774704907479523460) (lf 10469531676) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228243495) (lf 14027448521) (lf 2007253)) (node (node (lf 47830433718279) (lf 138549740404776) (lf 47830433718279) (lf 47830433718279)) (lf 1499289) (lf 119311307448473) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 136354475212896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819292335) (lf 1794207) (lf 3522871))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 876635) (lf 15973843152)) (node (node (lf 82209907429028706310520840) (lf 13087522846) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879702697) (lf 6107619411) (lf 16577781975)) (node (node (lf 100615985488007) (lf 116560447045686) (lf 100615985488007) (lf 100615985488007)) (lf 4228341787) (lf 14832853147) (lf 3522841)) (node (lf 53328528777233) (lf 1630403) (lf 1013430876934635680) (lf 3375433))) (node (node (node (lf 40133852209157) (lf 109960827043856) (lf 40133852209157) (lf 40133852209157)) (lf 368675) (lf 6241755205) (lf 811059)) (node (node (lf 1220629) (lf 1597475) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 121510599237829) (lf 2056379)) (node (node (lf 14563942553) (lf 15435874371) (lf 14563942553) (lf 14563942553)) (lf 12685107357) (lf 68725718556701) (lf 3227943)) (node (lf 123705863938193) (lf 14295801989) (lf 57731273252903) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 11611218085) (lf 127008023044231) (lf 1007723)) (node (node (lf 110512261243017) (lf 123155503644696) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 1695943) (lf 8121131093)) (node (node (lf 117110136316053) (lf 98967321215016) (lf 117110136316053) (lf 117110136316053)) (lf 9002857884217955877012) (lf 136903762043093) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 15772319828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1432179320012783646) (lf 9298167940976811278492) (lf 3277107))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 114912455614601) (lf 1648378493627121710)) (node (node (lf 9961593105863934074886) (lf 117658213859356) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91277957943850287122137102) (lf 15101206733) (lf 8121147479)) (node (node (lf 47832446984211) (lf 109963242962996) (lf 47832446984211) (lf 47832446984211)) (lf 1482905) (lf 136904298930329) (lf 3178765)) (node (node (lf 10551681742394114621454) (lf 136354877866086) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 1564849) (lf 1695903) (lf 3326269))) (node (node (node (lf 11208302727) (lf 3211649) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929636) (lf 1794253) (lf 15973613744)) (node (node (lf 7674638247921714299016) (lf 123155906297886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702673) (lf 14295916691) (lf 8121147497)) (node (node (lf 1253401) (lf 12214689846) (lf 1253401) (lf 1253401)) (lf 12685107355) (lf 1810525) (lf 3490077)) (node (lf 10625756950164750401552) (lf 46734412161093) (lf 15906660549) (lf 3539273))) (node (node (node (lf 40134926082057) (lf 126453501706256) (lf 40134926082057) (lf 40134926082057)) (lf 876603) (lf 14027432133) (lf 2056437)) (node (node (lf 15944596496389) (lf 13423108168) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 9002984002601856041108) (lf 8389615677)) (node (node (lf 17044376608787) (lf 1925315) (lf 17044376608787) (lf 17044376608787)) (lf 139100906021021) (lf 123709890977949) (lf 3457321)) (node (lf 15100813457) (lf 56630151028807) (lf 108203214782563847118569510) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (lf 11611185285) (lf 1646665) (lf 2056427)) (node (node (lf 86321394720901) (lf 136349643374616) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 1695887) (lf 7852433461)) (node (node (lf 6641530511650192507012) (lf 109962437656616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437512784544503578662) (lf 123709622509721) (lf 3252619)) (node (node (lf 121506572230805) (lf 126458199326806) (lf 121506572230805) (lf 121506572230805)) (lf 12819292319) (lf 15101255887) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 936859236700815496) (lf 1958095)) (node (node (lf 113811198713999) (lf 136349911810076) (lf 113811198713999) (lf 113811198713999)) (lf 11745419407) (lf 123709085524113) (lf 7986667575)) (node (node (lf 84022336846697872777953286) (lf 126455917625396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1384601) (lf 9150593986187843240088) (lf 3522833)) (node (node (lf 1318945) (lf 16912449643) (lf 1318945) (lf 1318945)) (lf 1450145) (lf 6510321697) (lf 3350935))) (node (node (node (lf 11208417415) (lf 86871082516496) (lf 11208417415) (lf 11208417415)) (lf 97318121824421) (lf 1925327) (lf 958547)) (node (node (lf 1543675923) (lf 138549069316126) (lf 1543675923) (lf 1543675923)) (lf 1450157) (lf 12544308438262509879364) (lf 8389615707)) (node (node (lf 10330320810210796666888) (lf 13422362691) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 51133398294557) (lf 3211553)) (node (lf 10805829785) (lf 117111747322053) (lf 134156258132164) (lf 3293515))) (node (node (node (lf 92918464454791) (lf 85772107743256) (lf 92918464454791) (lf 92918464454791)) (lf 1532077) (lf 15906480325) (lf 2056439)) (node (node (lf 46730922074117) (lf 14362632278) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 1540295949585891398) (lf 1139548161054703836)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 12684992669) (lf 123709890928845) (lf 3195179)) (node (lf 319523) (lf 56629748359175) (lf 1108016365720846502) (lf 3490139)))) (node (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 57729259970569) (lf 1941709)) (node (node (lf 112711552868493) (lf 10940022812) (lf 112711552868493) (lf 112711552868493)) (lf 3288719399) (lf 53331750395977) (lf 16712114357)) (node (node (lf 17044108140551) (lf 126455112319016) (lf 17044108140551) (lf 17044108140551)) (lf 9076653868811560468630) (lf 123709622493385) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 138552827412566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1564831) (lf 15101190303) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3342715) (lf 13221666949) (lf 13221666949)) (lf 8486322024707362447522) (lf 647245) (lf 16040911023)) (node (node (lf 1187857) (lf 92369580261406) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 1728595) (lf 16712130743)) (node (node (lf 118207768879239) (lf 138550545711156) (lf 118207768879239) (lf 118207768879239)) (lf 1116992775226982552) (lf 6241869851) (lf 3375385)) (node (lf 53328528793625) (lf 581699) (lf 15101305041) (lf 3293509))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 1679437) (lf 1007715)) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (lf 1450129) (lf 102762974726246480931749908) (lf 2072827)) (node (node (lf 1261025489527668744) (lf 14362001475) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570810925) (lf 68725987057741) (lf 3227941)) (node (lf 15100813471) (lf 117111478853765) (lf 1099008066618687652) (lf 3375445))) (node (node (node (lf 110512261111943) (lf 92369177608216) (lf 110512261111943) (lf 110512261111943)) (lf 1053944579064430754) (lf 8707854109071898083468) (lf 2056419)) (node (node (lf 83417800140907063963435012) (lf 15436374118) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 1540295949585793046) (lf 1139544861982818492)) (node (node (lf 837756402579759250) (lf 126457259802696) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971885) (lf 123709890863261) (lf 3326251)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 9076870067985174806694) (lf 3375457))))) (node (node (node (node (node (lf 286727) (lf 3228003) (lf 286727) (lf 286727)) (lf 29139809902597) (lf 118210990497927) (lf 893035)) (node (node (lf 110511187370117) (lf 109961363914776) (lf 110511187370117) (lf 110511187370117)) (lf 4094009381) (lf 14027448519) (lf 9224480056518695862450)) (node (node (lf 86321931657349) (lf 16644333688) (lf 86321931657349) (lf 86321931657349)) (lf 11363716799950764670996) (lf 9076770979996205891734) (lf 8389599329)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 139103053652125) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (lf 56628540203047) (lf 12101532530700077006856) (lf 16980484301)) (node (node (lf 918828891648401540) (lf 13087506460) (lf 918828891648401540) (lf 918828891648401540)) (lf 3154436111) (lf 15101206735) (lf 2007221)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (lf 2039991) (lf 136903762026649) (lf 3383707)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 12819292319) (lf 1761487) (lf 3178813))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 22542605918217) (lf 12175328519692063703106) (lf 15973843120)) (node (node (lf 82209907429036952849072136) (lf 109961766567966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702697) (lf 5839151123) (lf 16577781943)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 8254906427) (lf 1794259) (lf 3244315)) (node (lf 53328528744465) (lf 1728707) (lf 1859683) (lf 3408201))) (node (node (node (lf 22541666230281) (lf 116557896908816) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 7315497029) (lf 679987)) (node (node (lf 29138736029715) (lf 1335363) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 9003002018649834406084) (lf 16846119099)) (node (node (lf 14563877001) (lf 15436636262) (lf 14563877001) (lf 14563877001)) (lf 16980091067) (lf 105181121531399715726917660) (lf 3326247)) (node (lf 15100813469) (lf 7822338331541218279556) (lf 108203214782563847118798918) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 12148088997) (lf 7896134315035445444742) (lf 1941739)) (node (node (lf 6198790635083801870468) (lf 126454038577176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 16040714439) (lf 8121131061)) (node (node (lf 117108525670533) (lf 100066832859176) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 119311441764505) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 136353669906516) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325111) (lf 15101288663) (lf 3309875))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 119311039013061) (lf 1958119)) (node (node (lf 9961593105864873598982) (lf 123155772080156) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702695) (lf 123709085556881) (lf 8121147447)) (node (node (lf 30238650327047) (lf 116560312827956) (lf 30238650327047) (lf 30238650327047)) (lf 2039989) (lf 136903761928345) (lf 3211535)) (node (node (lf 10551816850933027127318) (lf 138553901154406) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1564833) (lf 1008926177661403294) (lf 3162431))) (node (node (node (lf 13355786375) (lf 3342721) (lf 13355786375) (lf 13355786375)) (lf 10920940888539839889416) (lf 1925325) (lf 15839396016)) (node (node (lf 7674638256168252850316) (lf 126454441230366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686313) (lf 14430134419) (lf 1693419988264583272)) (node (node (lf 18143619768341) (lf 15772074038) (lf 18143619768341) (lf 18143619768341)) (lf 12819325083) (lf 53332555817045) (lf 3522845)) (node (lf 88521357631633) (lf 46734143692805) (lf 15906660517) (lf 3162443))) (node (node (node (lf 79791760533807327459983364) (lf 15771762704) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318609442) (lf 14832771277) (lf 2007267)) (node (node (lf 29139004497941) (lf 14227767331) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 9003002017000365523092) (lf 8389369917)) (node (node (lf 32437673631771) (lf 16643981379) (lf 32437673631771) (lf 32437673631771)) (lf 12685058221) (lf 139103053766869) (lf 3506473)) (node (lf 8264866511433774596240) (lf 43435608825863) (lf 108203214782563297027211302) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 12148056197) (lf 44535120453701) (lf 1941613)) (node (node (lf 112709673787525) (lf 138548666662936) (lf 112709673787525) (lf 112709673787525)) (lf 15906218125) (lf 16040714383) (lf 16980582645)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 11437512784544503578646) (lf 136903762043081) (lf 3260675)) (node (node (lf 103914386186381) (lf 14362173526) (lf 103914386186381) (lf 103914386186381)) (lf 1564855) (lf 1843415) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 972888033719779464) (lf 1958063)) (node (node (lf 927837190414786694) (lf 138548935098396) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 14027399313) (lf 2040055)) (node (node (lf 84023517438318590189256710) (lf 12080472116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 2039977) (lf 9150562459341049888920) (lf 3178773)) (node (node (lf 18144022470681) (lf 16913358972) (lf 18144022470681) (lf 18144022470681)) (lf 104466222547104) (lf 6510223393) (lf 3547567))) (node (node (node (lf 13355901063) (lf 9663963152) (lf 13355901063) (lf 13355901063)) (lf 11342766245) (lf 1794243) (lf 958515)) (node (node (lf 5570224147) (lf 11274616867) (lf 5570224147) (lf 5570224147)) (lf 11879686289) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 1261025489527685140) (lf 13423370312) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33539064504349) (lf 53332555767885) (lf 3244321)) (node (lf 123705863954585) (lf 13758963909) (lf 134156258132132) (lf 3342667))) (node (node (node (lf 110510650499207) (lf 86871619387416) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 13758931085) (lf 2023651)) (node (node (lf 46732801155093) (lf 15033172003) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834773) (lf 1540278906820018198) (lf 1139548161054703804)) (node (node (lf 102815008792731) (lf 116561655005256) (lf 102815008792731) (lf 102815008792731)) (lf 16980091053) (lf 139103322218709) (lf 3244331)) (node (lf 417827) (lf 56630687948871) (lf 1071983720075411622) (lf 3293533)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 12101532530700077023300) (lf 1941677)) (node (node (lf 112710479093893) (lf 92369446043676) (lf 112710479093893) (lf 112710479093893)) (lf 4228259887) (lf 53331750363153) (lf 2072821)) (node (node (lf 30238650343447) (lf 11275165736) (lf 30238650343447) (lf 30238650343447)) (lf 1499317) (lf 136904298930389) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 126458870415456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309471) (lf 1843359) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 745549) (lf 16040960209)) (node (node (lf 44531361898505) (lf 98966650126366) (lf 44531361898505) (lf 44531361898505)) (lf 26941189333009) (lf 5839167571) (lf 2023655)) (node (node (lf 118209782161559) (lf 12214362166) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 12765696388745191374874) (lf 3408153)) (node (lf 53328528793617) (lf 680003) (lf 15101304993) (lf 3342661))) (node (node (node (lf 22541666164743) (lf 100065222246416) (lf 22541666164743) (lf 22541666164743)) (lf 11342749833) (lf 5436448837) (lf 1007699)) (node (node (lf 10403111059) (lf 12214255651) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 12544308438262509764628) (lf 16980599003)) (node (node (lf 10268893321) (lf 14362894422) (lf 10268893321) (lf 10268893321)) (lf 68723570810909) (lf 68725987057693) (lf 3309861)) (node (lf 88521223381137) (lf 13490495621) (lf 134156257886372) (lf 3391829))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 5436465223) (lf 2056403)) (node (node (lf 86321931657363) (lf 1925155) (lf 86321931657363) (lf 86321931657363)) (lf 11363716799950764785700) (lf 12618104419007622332438) (lf 2056431)) (node (node (lf 981871590655615122) (lf 13422649416) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971869) (lf 139103322218653) (lf 3522861)) (node (lf 1466531) (lf 118211393167559) (lf 66527500755017) (lf 3408225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309923) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773096719422698307588) (lf 127007083520135) (lf 909419)) (node (node (lf 110512261111941) (lf 116558433779736) (lf 110512261111941) (lf 110512261111941)) (lf 7315234829) (lf 1712335) (lf 2007157)) (node (node (lf 117108525703317) (lf 16912449571) (lf 117108525703317) (lf 117108525703317)) (lf 12685058213) (lf 123709622509781) (lf 25770819704)) (node (node (lf 51131384602653) (lf 123159530176596) (lf 51131384602653) (lf 51131384602653)) (lf 34638307647519) (lf 9298167940976811344076) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 110514274869385) (lf 16980484269)) (node (node (lf 918828892453707908) (lf 109961632350236) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243471) (lf 123709085556937) (lf 16443416757)) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (lf 16711606425) (lf 136904298930377) (lf 3178761)) (node (node (lf 34636831121431) (lf 15435915366) (lf 34636831121431) (lf 34636831121431)) (lf 12819226783) (lf 14430101663) (lf 3277117))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 57727112241189) (lf 1695949) (lf 130857723101360)) (node (node (lf 82209907429036952849055752) (lf 116558836432926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702673) (lf 14430150867) (lf 16577650871)) (node (node (lf 118209782145159) (lf 123157516910646) (lf 118209782145159) (lf 118209782145159)) (lf 8254873627) (lf 1794203) (lf 3391773)) (node (lf 10625473221738958618640) (lf 1859779) (lf 13060772241828601151522) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (lf 385059) (lf 5167947789) (lf 111830139851395718072385586)) (node (node (lf 46730922074131) (lf 1597603) (lf 46730922074131) (lf 46730922074131)) (lf 92484965266054652776169490) (lf 8117540287063797563540) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 876611) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665309) (lf 123709890978005) (lf 3375401)) (node (lf 10805780625) (lf 1630279) (lf 108203214782563847118798886) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (lf 11342749829) (lf 8486430125394151096454) (lf 1958123)) (node (node (lf 7379454317793297612932) (lf 10201423896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992677) (lf 13893165199) (lf 8389566549)) (node (node (lf 117110136348821) (lf 11274838056) (lf 117110136348821) (lf 117110136348821)) (lf 30239992635415) (lf 123709622509769) (lf 3195139)) (node (node (lf 88521223397525) (lf 138552693194836) (lf 88521223397525) (lf 88521223397525)) (lf 12819325087) (lf 1843419) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 972891882211819716) (lf 16040911055)) (node (node (lf 87420906365063) (lf 126454307012636) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 14027432081) (lf 7986798679)) (node (node (lf 47832447049751) (lf 117659824472116) (lf 47832447049751) (lf 47832447049751)) (lf 16711590057) (lf 9150593986187843240136) (lf 3244303)) (node (node (lf 10551816850933027127310) (lf 16643981419) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 1548465) (lf 1843297) (lf 3244351))) (node (node (node (lf 11208351879) (lf 83572547584016) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929608) (lf 1695939) (lf 974965)) (node (node (lf 7674638256168252850312) (lf 10604077086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686313) (lf 1744981) (lf 136905708437720)) (node (node (lf 13745439023113) (lf 136351656640566) (lf 13745439023113) (lf 13745439023113)) (lf 16845856923) (lf 68725987057755) (lf 3490079)) (node (lf 10805829789) (lf 11953832472922519257092) (lf 16443613381) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 136349106503696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433773) (lf 15906513101) (lf 2007251)) (node (node (lf 46731190542357) (lf 14228414548) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 9003002018649834291348) (lf 114852565098911132447113276)) (node (node (lf 50029859676187) (lf 16644595832) (lf 50029859676187) (lf 50029859676187)) (lf 12685058205) (lf 121510733455517) (lf 3522857)) (node (lf 1335331) (lf 56630687899719) (lf 131407143297191) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 40136939708425) (lf 1639370194860736556)) (node (node (lf 95118293082253) (lf 86871887822876) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 1712209) (lf 2040053)) (node (node (lf 30238247673875) (lf 117659019165736) (lf 30238247673875) (lf 30238247673875)) (lf 11437512780695877238806) (lf 119311441666201) (lf 3293443)) (node (node (lf 103914386137229) (lf 15772336214) (lf 103914386137229) (lf 103914386137229)) (lf 12819226783) (lf 15101255839) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 972891882211819656) (lf 16040714415)) (node (node (lf 927837191354318991) (lf 10603487262) (lf 927837191354318991) (lf 927837191354318991)) (lf 16040452239) (lf 15101206673) (lf 16712130791)) (node (node (lf 118207768879251) (lf 15772057652) (lf 118207768879251) (lf 118207768879251)) (lf 2039961) (lf 9150593986187843141784) (lf 3211543)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 1597507) (lf 1585320401323032608) (lf 3178821))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 1925339) (lf 974931)) (node (node (lf 10134659219) (lf 11275624488) (lf 10134659219) (lf 10134659219)) (lf 1450153) (lf 12544308438262509879316) (lf 8255135803)) (node (node (lf 1261021641035644936) (lf 14227767363) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570860085) (lf 68725987057749) (lf 3178789)) (node (lf 10805829777) (lf 112713432342661) (lf 129757540286628) (lf 3178833))) (node (node (node (lf 92919001325703) (lf 10200834072) (lf 92919001325703) (lf 92919001325703)) (lf 1532079) (lf 15906611405) (lf 2023635)) (node (node (lf 46732801187861) (lf 15033720928) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 1540295949585891350) (lf 1139548161054572732)) (node (node (lf 102814874558611) (lf 117661166649416) (lf 102814874558611) (lf 102814874558611)) (lf 16980091037) (lf 123709890928797) (lf 3260715)) (node (lf 811043) (lf 56630687883271) (lf 1108012517094375590) (lf 3342685)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 12101424440460528091144) (lf 16980484301)) (node (node (lf 112711552835717) (lf 98966515908636) (lf 112711552835717) (lf 112711552835717)) (lf 3288719375) (lf 12396576851988690042896) (lf 16980549845)) (node (node (lf 47830836387863) (lf 15771959336) (lf 47830836387863) (lf 47830836387863)) (lf 16711606453) (lf 123709622493337) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 15033262176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819325111) (lf 1794263) (lf 3473719))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 745551) (lf 16040960177)) (node (node (lf 26940249612297) (lf 100066161770526) (lf 26940249612297) (lf 26940249612297)) (lf 26941055115281) (lf 6107603027) (lf 2023639)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (lf 4228358203) (lf 1810651) (lf 3473689)) (node (lf 18143888220177) (lf 811075) (lf 15101272273) (lf 3211591))) (node (node (node (lf 40133852209159) (lf 9664225296) (lf 40133852209159) (lf 40133852209159)) (lf 792726454291169416) (lf 7315529805) (lf 1007667)) (node (node (lf 14161240211) (lf 12215148598) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 121510599237843) (lf 16980598971)) (node (node (lf 10268876937) (lf 15033172035) (lf 10268876937) (lf 10268876937)) (lf 11658900734477227884572) (lf 68725718556749) (lf 3326245)) (node (lf 10805813401) (lf 14295867589) (lf 1892455) (lf 3424597))) (node (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 7449747535) (lf 2056371)) (node (node (lf 117108257235091) (lf 1335403) (lf 117108257235091) (lf 117108257235091)) (lf 11363716799950764785684) (lf 14564384967) (lf 2023663)) (node (node (lf 981886983952629915) (lf 15772221512) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905906333) (lf 139103053717709) (lf 3359023)) (node (lf 1859747) (lf 127007486189767) (lf 66527500754985) (lf 3490145))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (lf 10773132750418740527108) (lf 127008023109831) (lf 876643)) (node (node (lf 110512261177481) (lf 117657945423896) (lf 110512261177481) (lf 110512261177481)) (lf 90673421238059478307602444) (lf 16040730831) (lf 8389599349)) (node (node (lf 117108257235077) (lf 16912769148) (lf 117108257235077) (lf 117108257235077)) (lf 12148056213) (lf 119311441764553) (lf 25770819680)) (node (node (lf 85835946946058649289785356) (lf 126458065109076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1432179320012849198) (lf 8265136760400524181660) (lf 3326257))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 119311039013063) (lf 1957999)) (node (node (lf 43432789811215) (lf 116558702215196) (lf 43432789811215) (lf 43432789811215)) (lf 7449600047) (lf 14027432137) (lf 8121147495)) (node (node (lf 47830836371475) (lf 13087703092) (lf 47830836371475) (lf 47830836371475)) (lf 1482921) (lf 123709622395033) (lf 3326217)) (node (node (lf 34636696870935) (lf 15772467302) (lf 34636696870935) (lf 34636696870935)) (lf 1564861) (lf 1761439) (lf 3309885))) (node (node (node (lf 10134560903) (lf 3178881) (lf 10134560903) (lf 10134560903)) (lf 10920688686960707141640) (lf 1679555) (lf 130857723101360)) (node (node (lf 6493974569610265067656) (lf 117658348077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450159) (lf 14698586323) (lf 2039929)) (node (node (lf 7895918115861830975622) (lf 126456051843126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107379) (lf 16846119067) (lf 3440925)) (node (lf 10625756950164884652048) (lf 1613893) (lf 1892579) (lf 3490121))) (node (node (node (lf 40134926016521) (lf 123154966773776) (lf 40134926016521) (lf 40134926016521)) (lf 483375) (lf 7315496973) (lf 2023669)) (node (node (lf 46732801122323) (lf 13422362659) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 9003002018649834406036) (lf 8389615709)) (node (node (lf 1269787) (lf 1925187) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 139103322218715) (lf 3408169)) (node (lf 15100813465) (lf 47834058006599) (lf 108203214755541699262988326) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 12148121765) (lf 8486466157489704943750) (lf 1925347)) (node (node (lf 9887797121271134789636) (lf 15771828248) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11611185293) (lf 1958095) (lf 8389566517)) (node (node (lf 117110136283269) (lf 13087604776) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579116744491030) (lf 136904298930391) (lf 3227907)) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (lf 1564859) (lf 15101288607) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 7969930299079227113608) (lf 16040911023)) (node (node (lf 96217938927759) (lf 10469859356) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 15101206729) (lf 7986798647)) (node (node (lf 47832446984199) (lf 123157382692916) (lf 47832446984199) (lf 47832446984199)) (lf 16711590041) (lf 8265118743802991411352) (lf 3490065)) (node (node (lf 7010483411371519295630) (lf 16644923512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1548449) (lf 6510321745) (lf 3277119))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331913224) (lf 1794255) (lf 958563)) (node (node (lf 7674638256168252833928) (lf 136350046027806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 51132995510293) (lf 2056315)) (node (node (lf 10330320810210796666888) (lf 138550679928886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224227824150620029082) (lf 68725718605909) (lf 3522847)) (node (lf 123705863954589) (lf 11953868503918561476612) (lf 15906414757) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 138548129792016) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 14832738501) (lf 2007219)) (node (node (lf 29138736029701) (lf 14362001443) (lf 29138736029701) (lf 29138736029701)) (lf 12550824083) (lf 1761367) (lf 139104127525053)) (node (node (lf 10404369013426366930962) (lf 16912449603) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16980091061) (lf 139103053766813) (lf 3162411)) (node (lf 303139) (lf 47833655336967) (lf 1108016365720846534) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 57729259986953) (lf 2072813)) (node (node (lf 112710479126669) (lf 10469269532) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 53331750412361) (lf 16712114389)) (node (node (lf 47830433718291) (lf 123156577386536) (lf 47830433718291) (lf 47830433718291)) (lf 11437512784544503480342) (lf 136903762043033) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 136353804124246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1564847) (lf 1843407) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3309947) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 972891882211803272) (lf 16040911055)) (node (node (lf 927837191354310790) (lf 10940039198) (lf 927837191354310790) (lf 927837191354310790)) (lf 8781505959783715618958) (lf 8265082710607389065360) (lf 16712130775)) (node (node (lf 118208171548823) (lf 136351522422836) (lf 118208171548823) (lf 118208171548823)) (lf 16711491737) (lf 8255152219) (lf 3277079)) (node (lf 18144022437905) (lf 565315) (lf 15101305049) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653541) (lf 1053962173398220994) (lf 974899)) (node (node (lf 10403094675) (lf 12080021539) (lf 10403094675) (lf 10403094675)) (lf 11879653521) (lf 12544308434414017740820) (lf 13946297033705294348346)) (node (node (lf 1261025489527685128) (lf 14228676692) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661785629) (lf 53332555767837) (lf 3195173)) (node (lf 123705863954577) (lf 14295834821) (lf 134155586797732) (lf 3293521))) (node (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (lf 1532067) (lf 15906480269) (lf 2023603)) (node (node (lf 46732801122309) (lf 15435874339) (lf 46732801122309) (lf 46732801122309)) (lf 33538661720085) (lf 12618104419007622332438) (lf 1139548160517701820)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (lf 103915996946589) (lf 139103322218701) (lf 3309867)) (node (lf 1351843) (lf 98530627489893313900199942) (lf 1108016365720617126) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 12101532526851584983048) (lf 16980484269)) (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 12396644407632502292496) (lf 16980549813)) (node (node (lf 30238247673863) (lf 136350717116456) (lf 30238247673863) (lf 30238247673863)) (lf 1499305) (lf 136903762026697) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 15772418144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12819325087) (lf 14698602655) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 745539) (lf 16040730801)) (node (node (lf 82209907356971112272592904) (lf 10603749406) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1369121227842879504) (lf 5704933395) (lf 2023607)) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (lf 8254890043) (lf 16846135515) (lf 3490073)) (node (lf 53328528777241) (lf 1614019) (lf 123709890961617) (lf 3342663))) (node (node (node (lf 22541666164741) (lf 13087408144) (lf 22541666164741) (lf 22541666164741)) (lf 385069) (lf 5436448781) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 548899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 119311307530389) (lf 2056411)) (node (node (lf 14563877013) (lf 15033983072) (lf 14563877013) (lf 14563877013)) (lf 12685107381) (lf 51132995575837) (lf 3211559)) (node (lf 10805813393) (lf 117111747289221) (lf 57731273482311) (lf 3473749))) (node (node (node (lf 110510650499205) (lf 10201096216) (lf 110510650499205) (lf 110510650499205)) (lf 4094042157) (lf 7449731143) (lf 1859795)) (node (node (lf 117108525670547) (lf 1925283) (lf 117108525670547) (lf 117108525670547)) (lf 11363716796102272647188) (lf 16577667287) (lf 1958079)) (node (node (lf 981886983818403986) (lf 136352864600136) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298010295745849426076) (lf 121510330736797) (lf 3178801)) (node (lf 1351717) (lf 113812943986823) (lf 57731273269289) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c236bc6090dad 0xfcc27849b787da 0x26ee25d84f49373 0x26f61c7839704f1) (w 0x13ce27c865509e5 0x1ce427cc7230fca 0x28a4e0c157137f 0x19a437b40a388e6)) (q (w 0x3cc17e44738df2 0x1be616e86910def 0xc524e1c8450fc9 0x1e7c4e2c5e70cc2) (w 0x1fac38e871f101a 0x17fc10f84f30fd2 0x1e6238ec6b107da 0x272639c89c7908a))) (q (q (w 0x272e16e81530626 0x20fc41e49cd81e6 0x175433585da907b 0x176e09181528bab) (w 0x1b6c4e7c6170de1 0xd240c049d18d3a 0x1ce24e9c1990342 0x275e27a89d59386)) (q (w 0x276632b866309e9 0x1396276866d09c9 0x1a74378867b09cd 0x276e16e831289db) (w 0x1b6437849dd825a 0x13524f0c69d13bf 0x4b427b49e38976 0x43c1ec84e893cb)))) (q (q (q (w 0x27a607582fc93cf 0x277a4f5c11d09e5 0x185c49c49df8d26 0x27be30b898c93db) (w 0x1bc24f8c36f0de5 0xe5413c49f38ce2 0x147c495438d871a 0x25ca4fac9371252)) (q (w 0x262a4fbc5230a56 0x27de4fb897f0a42 0x2244441851f1109 0x14a44bb49f793ee) (w 0x149c4bf49f98a56 0x22224fcc9f91342 0x27e444888830a4a 0x1d1641f874493f3))) (q (q (w 0x1f624fdc6d90de9 0x233a3f2c7e5108a 0x1d1a4fec9a103b2 0x27823a3c7911056) (w 0x244c49089ff8c2e 0xcd4198891e9403 0x244c28e89169407 0xdbc34f89fa940b)) (q (w 0x28263f284d6940f 0x282e25d868909e2 0x208639188210cc9 0x1b32506c6930d99) (w 0x20ac3c84a0f8d2e 0x15e20180568f23 0x2846406881f0fd1 0x1f6a509c9c70f19))))) (q (q (q (q (w 0x185c2e84a15907e 0xc84198890a942f 0x21f418f88789433 0x10042fa4a1b9432) (w 0x1ff63ff87fc943b 0x287e38d878f05fd 0x288643c83331121 0x20ac3ee4a239406)) (q (w 0x20ae1e884e28fbb 0x2502512c6d90de5 0x282a513c93f0a42 0x1cd40984a0b8d52) (w 0x14e629c85b48263 0x226a165c2cb04f1 0x26244de47358662 0xa8c1884a2991da))) (q (q (w 0xf4427242a5854a 0x28b625785c09457 0xbe2517c2dd05fd 0x11ca17cc3030ca6) (w 0x1c7c3a443038c2e 0xca419889088e3f 0x1ddc3fb87d08e93 0x9e2518c26b0886)) (q (w 0xd8c1b9860d0c66 0x190a519c6f30c86 0x28de30b8a358c66 0x136a51cc69d0de9) (w 0x1de2269c4d30ca2 0x59226dc26b0e32 0x20fc4144779820a 0x13142734a3b8f1e)))) (q (q (q (w 0x28fe36e8278947b 0x62520c83f0f1d 0x11ca4b6c90312da 0x1e52521c5830c3a) (w 0x291e3f08a458ffe 0x9e2524c4d705fe 0x1acc506439d873a 0x1f863ff87e0941b)) (q (w 0x24ba525c5551125 0x79c4c74a4d83ce 0x294650a8828949f 0x190a529c8451011) (w 0x198c26b4a558c2e 0x1dde3bb826a94af 0x122429e846f08ad 0x230400c4a598b82))) (q (q (w 0x156c0c548c1916e 0x1e463c8884094b7 0x13a2515c57f1455 0x1ad43664a5d87ae) (w 0x11a423685d094bf 0x2214197892a94c3 0x29961eb85d694c7 0x2972533c66305f9)) (q (w 0x1b32534c6970a3e 0x4b44394a6b8a3e 0x29be033884c94db 0x1dcc538c8250e1d) (w 0xde413c4a73800a 0x29c43e7436786ce 0xbea1bcc443000a 0x20fc3e14a7185ba)))))) (q (q (q (q (q (w 0xb7418847c38fb6 0xda41be827894eb 0xdf638c871686d3 0x1faa38bc2eb0d05) (w 0x1fae3cf87198ffe 0x29de38587b50799 0x135253cc4430f96 0x29ee348855701ea)) (q (w 0x122427e84270815 0xc8c11b82ab0c92 0x1ad41e086cd0666 0x1a542f6805503f2) (w 0x29fe1cc88bc94fb 0x1742540c6950d99 0x1ac42784a838c32 0x2a1e1a883b2950b))) (q (q (w 0x115a542c4bb1509 0x192432184830c42 0xa2c3204a898782 0x14243664a8b8c92) (w 0x1ac44ee4a8d8d2e 0x2a3e36f85aa93bb 0xc52548c6e104f1 0xb7427987eb8fd6)) (q (w 0x120c3244a938246 0x2a5e08e89c0952b 0x1d023e3c7ff0f8d 0x3b444e47418e42) (w 0x1f763ee88409533 0x1c3e388870f0009 0x1352388c6950ba1 0xeca420c2ff0cc6)))) (q (q (q (w 0x192254dc2af0556 0x18c0ab4a9d892a 0x1c2c4098614953f 0x1db2550c4430f96) (w 0x1c843d0476d8e42 0x2a8e0b9819c8f43 0x1e5a552c0f3145d 0x29cc13547218e42)) (q (w 0x1dce3b9826a8f2f 0x107a539c6610621 0x1f3c2214aa780d2 0x2aa61af82788f9f) (w 0xd961bb836504f1 0x1cea555c6170ba5 0xbfa3c7c78f107e 0x1f12556c69101e6))) (q (q (w 0x2abe39e87c5903e 0x174a54cc0f31531 0x285439d4ab18c4a 0x56455ac4d71567) (w 0x1c2c3848004956f 0x1c6c3ed84d48e17 0x1f6e2ab84d48e37 0x1da255cc9c30f19)) (q (w 0x2aee39e8769903e 0x1c260028a770e11 0x13da53bc323129d 0x48c55ec5db13aa) (w 0x13da55fc4bb0d62 0x48c16e8ac18fd6 0xe4c3804ac38d62 0x2a463088a90958b))))) (q (q (q (q (w 0x2b1e26a8ab302a5 0x2b260f781f31559 0x55a565c06310c9 0x6e454b4acd823e) (w 0x2b3e175834e952f 0x1c02568c1ff048d 0x195c1874ad38db2 0xc8c4a1430f862e)) (q (w 0x2b5608e88bc862f 0xc5256bc78f05fd 0x1ac45494ad985ba 0x2b6e1f085d69527) (w 0x56256ec66309ed 0x1e6418a4adf81de 0x1e6608d87238e46 0xbf2570c47509c5))) (q (q (w 0x1934522c73f148a 0x2abe557815695c7 0x10da572c3e109c9 0xf5c2714ae787ae) (w 0x3fc0b880de95d3 0x2bb642287c095d7 0x1b32577c5170d99 0x1ac45604af18a56)) (q (w 0x2ce15880b29583 0x283a1b5c36b1551 0x284c17e4aa98a46 0x2bd62928a8095e7) (w 0x174a57bc5931111 0x190a57cc5d708e2 0x56257dc64908da 0x1a41264afd9576)))) (q (q (q (w 0x54008814695ff 0x2c0e32f85e29603 0x3b4582c56113c5 0x2c262b084d4960f) (w 0x1ad4585c5c70be9 0x2c3e04a81a0961b 0x67a3e1c7c30845 0x9c404e818106e2)) (q (w 0x4fc2658502813b 0x1f9426a419f8d8a 0x18c4304b119376 0x1a345834b1380d2) (w 0xd841b88278960f 0x2c561e385d886c3 0x10da58bc65f0bcd 0x171c2f84b19895e))) (q (q (w 0x278c3f284f69637 0x2c7625d86ad07da 0x15dc58fc4a50b81 0x1f763ee86ec9643) (w 0x1702406c81f1019 0x136240fc4a90af2 0x270c41344d9948e 0x1922592c4f31647)) (q (w 0x5cc1a74b27895e 0x2cae0b9819a9653 0x25e2528ca5109a9 0x2632596c6010bfa) (w 0x1bca597c6870d12 0x4242744b318c2e 0x2c2e35d8b0a8213 0x1223bc4770149))))))) (q (q (q (q (q (q (w 0x87c4d4437d86fa 0x2cd635d85f09667 0x2cde2e386c10be9 0x2b1633486671589) (w 0x192a59cc0ad0199 0x1f9c2784b3b895e 0xe761d0839c967b 0x17621d0c6190c8d)) (q (w 0xfb420f4b3f8c2e 0x2d0e54887009683 0x107a5a2c4af0869 0x2c12404c80915da) (w 0x15cc2734aed8d0e 0x18641e985d0960b 0xdcc1b18278968f 0x2d2e34d86f29693))) (q (q (w 0x2d3634880f51611 0x9d6136827506fd 0x2c425a7c5c70bdd 0xb1c5a44b118976) (w 0x1d3e3d9874e96a3 0x253a5a9c4051689 0x17625aac8d1025a 0x2d663788b578cf2)) (q (w 0x2ca01ac0350145 0x7e411c404d809a 0x2ce1e0840e8147 0x102a11cc3c10819) (w 0xefc1f1440b8782 0x8de0fc823687c7 0x8ea11ec1f90479 0x7dc10a423b83f2)))) (q (q (q (w 0x103635b8a8c842b 0x8a2207c6030c29 0x7c4113422983e2 0xb960f982e4844f) (w 0xf321e7c3b7079d 0xee41fb43cd876e 0xfe61dc83f887ef 0x1712302c6050c51)) (q (w 0x7bc10245c58c0e 0x81e0f78206840b 0x2a9230ac68b145d 0x1a8453246298d22) (w 0x299634d8ab0945f 0x422546c6a115b5 0x1ab44db41098d4a 0x26e635689b8936f))) (q (q (w 0x2c22552c69b16b1 0xefc52c4ab18d1a 0x2a261398a8894b3 0x1204ec4490139) (w 0x1c3400247158e2a 0x1638980048e1b 0x9aa389c76f04d5 0x1dd4135476f8ee2)) (q (w 0xa1e3bd828684d7 0xb92154c77d0551 0x1e2c17247718f12 0x1dd63e5844285cb) (w 0x110a3bdc7cd0885 0x1f4c221477d8fa2 0x1e263f7853a8887 0x171229dc7f10a75))))) (q (q (q (q (w 0x201c2e2478b9006 0x171640285c48f97 0x1b5a332c8230cc9 0x20dc36b47cd9072) (w 0xaa642282a88daf 0x19923c4c83f0f11 0x1ffc3974665907e 0x1cfe3ff873e8e5f)) (q (w 0x14ea3a6c7ff0e99 0x1ecc3a5453b8ffe 0x1cc63d987308e97 0x1eaa143c7b3050d) (w 0x20cc38947ab9066 0x1dd641987748e27 0x1c323abc8350ead 0x20d43b7470d906a))) (q (q (w 0x1dee41a877a8edf 0x1d823acc8250eb1 0x20943db4761904a 0x1e2e412878a8f67) (w 0x9aa002c81b0009 0x1fdc3dc426b9036 0x1ee63fb87d68f6f 0x1c523e8c7f70fe5)) (q (w 0x1fdc3be47158fee 0x1d763d8875c8efb 0x1c9a3b1c7b10ec5 0x1ec43d447278f62) (w 0x1e1e3d887868f53 0x623d8c9690031 0xf0c00c444d889a 0xefe1df80188787)))) (q (q (q (w 0x623e9c8e10031 0xf0400c43b5876a 0xf161e280188783 0x62223c4470031) (w 0x243c00c445388a6 0x1fbe4a980188faf 0x623f8c9570031 0x256c00c47f392e2)) (q (w 0x1ffe49e80188fef 0x62401c9630031 0x257c00c48059102 0x206e4938018900f) (w 0x62411c85f0031 0x5c22b40199146 0x20964728456802f 0x115a006c00d08ad))) (q (q (w 0x23fc41240138026 0x1ec647f87b088af 0xed23e9c1ed0fa5 0x7f41e243b591c6) (w 0x1f2e0fa87ca878b 0x1e2a2e2c1f50b89 0x23543eb478b83ea 0x1fbe47487ee8faf)) (q (w 0x1fca3f8c8ed0fe1 0x23c43fb47f3920e 0x1ffe46e87fe8fef 0x2012401c8f91005) (w 0x23d4403480590ee 0x206e46c881a900f 0x62411c8551045 0x2404e40199132)))))) (q (q (q (q (q (w 0x209603b8b52813b 0x80c17082df0f2d 0x2b9a419c2f905fa 0x5c4b64835895e) (w 0x20de4d7800d0026 0x20e625783db086d 0x20fe30c84a90c81 0x21162c685970025)) (q (w 0x24c242aca3b05f9 0x190a42fc92907da 0xfbc38748818c56 0x228e27a84f30986) (w 0x2a42470c6a91375 0x1c042f8861b045e 0x171c35d862b1102 0x18ac11885f0845f))) (q (q (w 0xde2118c6bf0b8e 0x134a1bcc4bf097a 0x23fe0ac88e59566 0xbf2487c55701da) (w 0x249e5208a1514ae 0x11cc37a828b147d 0x86c11087968517 0xb3c16282788443)) (q (w 0x1e5e08a870e859f 0x2ca2074c0e902b1 0x11d42c3493d85ce 0x7c40f7824892a7) (w 0x256e18d894c92af 0x13424afc7691059 0xe4c53f49638a96 0x25c62ce883692d3)))) (q (q (q (w 0x28fe35e8ad3091e 0x135433186550625 0x1cec39c8a15138e 0xc4a52bc11b02a6) (w 0x46c0ab4a7f8cc6 0x2c2610f85e695b7 0x2d4e080810f0769 0x20aa5acc3ff085d)) (q (w 0x87418a482b8afa 0x24403f80ce96b7 0x2460398b3880ff 0x1e5a59cc3990765) (w 0x1a40ab4797823e 0x77c0e6885096bb 0x2d8608d831296bf 0x1eba5b1c74f0355))) (q (q (w 0x1ebe19e838904d6 0x25b25b2c3810765 0x279a048c07f0122 0xedc26849e78d4a) (w 0x73459c4b678776 0xafc389877e96d3 0x1f563ba87d48eff 0x92a5b5c29b0621)) (q (w 0x2ce25b6c1f103de 0x10c2f34b6f83aa 0x17c078815896e3 0xdbc1b688b296e7) (w 0x1060208b7096eb 0x20c25b8c6550d95 0x1b2c0ab8b778e82 0x2dee2d388d096f3))))) (q (q (q (q (w 0x92a5bec62b0c91 0x10042f74b7f80d2 0x13142754b818c56 0x2e1603484209707) (w 0xefa5c3c4970841 0x1a40ac4b898076 0x2e3624d84229717 0x92a566c05b1599)) (q (w 0x34c26a4b8f804a 0x90c18a40d381ca 0x2e4e39f81529723 0x2e225cac7c7105d) (w 0xb6442d4b8983ee 0x2e6608d8314972f 0x2e6e274846f0b11 0xc625cec3bf09d1))) (q (q (w 0x5c1e04b9f842e 0x18bc11a85f09743 0x3400987f69747 0x2424cac995002e) (w 0xf4421740918396 0x16740238837094e 0x131435e85a30a06 0x12f4268442f8806)) (q (w 0x160c2b78836974b 0xb1c4de8b42974f 0x87c1254b4385a2 0xb640ea83b29753) (w 0x2eb63158afa9757 0x16d25d7c62b1686 0x129c41b4bb1892a 0x1b743794bb38942)))) (q (q (q (w 0x2ede0098b88976b 0xc3a5dcc7a11021 0x258a5ddc1571392 0x169c4624963897a) (w 0x131428484e6977b 0x2f062d388be977f 0x55a0a7c73f029d 0x9e255dc24d1576)) (q (w 0x1ce25e1c2d1058e 0x15544a74bc58f32 0xfec2018ba0978f 0x2e863578b088807) (w 0x8da5e4c1010781 0x2f2e2fa85ef0566 0x20425e6c10109d1 0x25c0d04bcf8e82))) (q (q (w 0x2f4e319870097a3 0x2f5630e857d13c1 0xb2616480af0195 0xe9631983a50e01) (w 0x231a5ebc6b30d99 0x1945c64bd98236 0x2f6e5b38954971b 0x1e5c5eec2250629)) (q (w 0x2f7e3bb87730e2a 0x2f8623e847b0bc5 0x32a5f1c8170c09 0x2e025f2c0cd0056) (w 0x1abc5ef4b818d7a 0x2f9e3448b1097bf 0x29f62f78a7d0be1 0xac0524be98d66)))))))) (q (q (q (q (q (q (q (w 0x2ca015c0cb019a 0x1afc56940a58912 0x2fb634d89ce97d7 0x26f25f7c65b0dd9) (w 0x18ac5a14bf18c36 0x12c11c4bf38d76 0x2fde30c864a97eb 0x8ea5fcc7031241)) (q (w 0xace02a82b30bda 0xf0a2f6c0af035d 0x122411c4bfb80ee 0x28925fec5030473) (w 0x1a7c1b78bff8c2e 0x300e09688e09803 0x301648885fb1231 0x175a603c703123d))) (q (q (w 0x13aa604c6670ce6 0x2c5c4db4c0b898e 0x186c10785d2962f 0x303e2e385d2981b) (w 0x140a608c9c309e9 0x1ab44dd4c13898a 0x305e24a8646982b 0x30661ba858113f5)) (q (w 0x29f635a85c714f9 0x228c08b812106f9 0x179a60dc7cf0886 0x14645744c1d9422) (w 0x28f62828a3c95d3 0x304a60fc7c10841 0x7cc1884c21828a 0x48c27b4c2383e2)))) (q (q (q (w 0x1074032885c984b 0xedc1dc8495096a 0x18c0db8ada883b 0xb640b9885d117e) (w 0x2b6e4b388e31786 0x1a0a613c9c7104d 0xe42734c298b8e 0x6fc4874c2b89c6)) (q (w 0x23964728152921f 0x30b607681bf0aae 0x2d9a617c74102a5 0x2492618c5550d1a) (w 0x30ce19583510df2 0x54a61ac32d1219 0x155c2694c3781d6 0x35c1da4c3981da))) (q (q (w 0xeec1dc8c249877 0x249261fc6b1187b 0x291c17e4c418656 0x1a2c07a8a7b148f) (w 0x30ee0838c3a9887 0x139a622c3311219 0x18046224c478d42 0x312e19489249893)) (q (w 0x31362fd851912a1 0x1392627c8270d95 0x2542628c10b07b2 0x151c4e74c5387ae) (w 0x12bc4a849cf8a82 0xeec1dc89e498ab 0x18dc1fe85ee98af 0x1fb262dc6bb18b3))))) (q (q (q (q (w 0x26c4e94b6396c6 0x259c1da817b001a 0xee45b184fa8137 0x5c04d44fb8776) (w 0x107c300890c93a7 0xedc1dc80590102 0x166c25489d28103 0x274e4b385c10b2e)) (q (w 0x17c25b1c6d917d9 0x18ac44085d304a2 0x258434d85c70d76 0x1b2c30085fb121a) (w 0x2d9c50a88290c2e 0x1f945b34c5d8d12 0x317e34486ab18ae 0x317c630c59312b1))) (q (q (w 0xed262fc59b117e 0x128c631c017001a 0x25bc2b9895498cb 0x2cc2633c6870d12) (w 0x31243654c698d36 0x317e2a48c5e98d7 0x2552636c0f505f9 0x8641544c6f98be)) (q (w 0x136c48682a5070a 0x1f3415c82d50c4e 0xcec1ab864b0c82 0x5f4621847508d6) (w 0x7444508587117e 0x10fc4b288df03ba 0xb7441087e30f42 0x1c0c3ec83bd0776)))) (q (q (q (w 0x2554344854916ce 0x2582154c95d0d56 0x224200890d0bfa 0x145435e81650a06) (w 0x237e2788958887f 0x31744a882a9087e 0x249438186cb12de 0x35c06e80db0652)) (q (w 0x270c35583bb0772 0x2d9c50a88290fb2 0x1a242a48c6f12ba 0xee4278443f92aa) (w 0x160c00649658776 0x59409b817b0b46 0x259c4b289590a2a 0x10da638c0830d56))) (q (q (w 0xe42c3846b02be 0x25440418c710322 0xaa4381896f18ba 0x2d9c3ec89c30d56) (w 0x2554344854912ba 0xd241b6817e82bf 0xed40af8c4a8323 0x17520afcc6f087e)) (q (w 0x140c00b842508ea 0xaa64b386bd0b46 0x10964ae870312dd 0x10fe0ee81d102f5) (w 0x18040408b950d95 0x10fc0b2808312a2 0x180420f4081876a 0x5a62ec3b70772)))))) (q (q (q (q (q (w 0x31be4b3857f0b46 0x5f413882150551 0x169c6378009098a 0x243402c8c5d12a2) (w 0x3172004c82f0f8e 0x13a41eb895100ce 0x5940f2885d0d42 0x243441787c70012)) (q (w 0x171c5e54009898a 0x25444b086c10802 0x79648686010bfa 0x1a2c35580090d95) (w 0x2572004c0db124a 0x241da42a98b26 0x30ec35084e907c2 0x7940af84c50652))) (q (q (w 0x26198893b0a8a 0x20c5e5c2910429 0xf5c41a8a2f0ba2 0x17f44b085c70d42) (w 0x31746294c6f921a 0x59406e805909d2 0x44c35081d10102 0x1f1c62b84f7117e)) (q (w 0xee4413882f1386 0x1a2c61d86ab0776 0x25ba629c329124a 0x25742e887030c2e) (w 0x31bc1eb85c70d42 0x18042fe895112c2 0x244ac8c530d96 0xca4492868b0d56)))) (q (q (q (w 0x243449d854502be 0x270c27840098662 0x1804365882718df 0x142c290895912a2) (w 0x1a2c198890d0012 0xee40af8329124a 0x24ec35585450776 0xee428588de8013)) (q (w 0x209c4e186ab0776 0x1aac1dc88de82bf 0x237e1dd88271386 0x185c638c37508e5) (w 0x25bc63ac8a118e7 0x14444ae8c310aae 0x57c5ed895511be 0x31120afc829142a))) (q (q (w 0x131462348df98a6 0x57c61d88df12b2 0x22842ab8bda91bf 0x25540f381dd12ba) (w 0x101c31b85f8988f 0x36c09b86c10136 0x26c27b89588137 0x85c10f89610b8e)) (q (w 0xeec1dc8113062a 0x5c4450409b8d56 0x135c04088bf01ea 0x1aac1db83bb18ae) (w 0xef41dc8b088103 0x1a6c1ba86f481b7 0x30c453d896f1142 0x1b3c1dd859312ba))))) (q (q (q (q (w 0x199404d808112b2 0xcc4492890d05ba 0x1aac1de83bb0652 0x209c4e188310f42) (w 0x237c623895502be 0x285449d85450012 0x38426b40819052 0x285446f89550102)) (q (w 0x24ec1db83bb1052 0x792040c0090a8a 0x24ec35586cb0662 0x1214631409b8102) (w 0x14742e084e508d2 0x5a09bc96703ce 0xd240bf817d0b52 0x27844fd8c190c3a))) (q (q (w 0x2574381896f0d3a 0x4de61d8967026e 0xcc4486860118a9 0x31922fcc1e70b82) (w 0x31244a848df8952 0x282a2fcc5f90a4e 0x31d2584c3b70772 0x281c4928b0901ea)) (q (w 0x17e44ae870312de 0x2564365813712aa 0x1aac2a280810136 0x25ba004c0091276) (w 0x312a040c703140e 0x2ffa004c0090d16 0x1a1c4b7836f0d0a 0x12bc5f98b7c8137)))) (q (q (q (w 0x17f44a88961026f 0x270c41386cb0c02 0x25742c98959184a 0xee4105890d0e06) (w 0x1aac1dd896711c6 0x24ec004887f0136 0x5f22fccc0112de 0xc241a4836d0b36)) (q (w 0x2f0c0c88b688d0b 0xb9c174817f0302 0x1a8c381895d0d0a 0x238c600896f0bf2) (w 0x7920c8c54512ce 0x30943658959064e 0x1f6450a89c31052 0x3845a9895509ae))) (q (q (w 0xeec1dc809b0322 0x2443f86ab076e 0xe940be409b9276 0x2ffc1a483751692) (w 0x25bc34d86d90d7a 0x6464b388e30e06 0x1b640f2c3730de5 0x64415445f98d36)) (q (w 0x18942fc46858a8a 0x274c62689608bf3 0x78c2ba82d5045e 0x3ac12288a1121a) (w 0x2f6c17e82fb01c2 0x1c0c37386e912ba 0x2282122c68b11c6 0xbf44aa80eb1832))))))) (q (q (q (q (q (q (w 0x2ffa4e9c2dd0df2 0x25bc34d89d306a2 0xc4c3658381048a 0x1c8450a8665104e) (w 0x1fb43f389c30f42 0x25645618c250246 0xef41dd83b90d0a 0x2443f86ab0a8a)) (q (w 0x2494345893b05ba 0x15f437a40098136 0x42c1da409b8692 0x107462a424581ae) (w 0x13ee09684fa883b 0x1a163ec89c31509 0x25ac349837517fd 0x1a4c59849d38012))) (q (q (w 0x5fc1a4834d1663 0x244b5854513a6 0x2d4e244850293a7 0xeec1dc86b109ed) (w 0xbf43a3818897ff 0x13ee35884fa8e8f 0x2d825dfc57d177d 0x1b645984c3b85ba)) (q (w 0x3d426c82fc9663 0x13661db83bb0d22 0x2efa623c1a31781 0x6fc55e4bbf8d26) (w 0x48c35883bb0772 0x1a4c28d8b04957b 0x1a4449387e6960b 0x25745828955187e)))) (q (q (q (w 0x249e07583b7157a 0x5a55ec55709b1 0x2af44aa8bbf0b4a 0x249c4ac859512ba) (w 0x22840be892505ba 0xcd443f837506de 0x37459883510692 0x24ec4b389d301ae)) (q (w 0x35e004896b0a8a 0x1a3c1ad80eb0e8d 0x11bc274474785ba 0x2e6c273492789ce) (w 0x6fc3a38c4093a7 0x25bc450895d0ab6 0xcd443f474782ce 0x25aa3a3c747160b))) (q (q (w 0x1c02598c009066a 0xc4c1c08b9b891e 0x309416e87ed0f42 0x343588123124a) (w 0x13142bf89590656 0x13a427286750cf6 0x1a5c1dd89670772 0x1ac42d18958977f)) (q (w 0x9141f08bbe9893 0x1d1c598887f076a 0x1514004896b01ae 0x2c344b043b59276) (w 0x123c486840b043e 0x1b3c35987010666 0xc4c33282170702 0xef416e868f1586))))) (q (q (q (q (w 0x1fb43d087e70246 0x21fc1dc83bb184a 0x147c62089590d62 0x2cc41da8509177f) (w 0x244b580d712de 0x148c5df43b59276 0x1b3c5cd4bbf8a12 0x13ec3f383810cca)) (q (w 0x1acc2d18959184a 0xef41dd83b90372 0x59c582868f05ba 0x249c00b8c411892) (w 0x3740b888bf177e 0x1a5c3a38245076a 0x25ac2a2893b12ce 0x257406b896f0012))) (q (q (w 0x1abc2ff80da81bb 0x9160dc8b0481b7 0x55a1dacc330765 0xed40ef885d0176) (w 0x46c0d581a90702 0x16d45e18b0502ce 0x259c471817d048a 0x1c843a787410aaa)) (q (w 0x30c450a87fb0fc6 0x3cc49240bb917e 0x87c48688e5065a 0x18ac4b086af0bd6) (w 0x21fc313811b0372 0xd341a583350e02 0xedc1dc88bf0176 0x294c35b8555077a)))) (q (q (q (w 0x25bc4ae8c310fb2 0x2ee4ac8955188e 0x24ea0bec4a7086d 0x244b585450176) (w 0x243205dc0d701ba 0x1a545eb4245866e 0x25bc3428c30866f 0x255406b895d0772)) (q (w 0x2ee49d80bb01ba 0x30fa06ec96711bd 0x164c4ac834d9412 0x1b3434b895501e6) (w 0x21fc49d83b70776 0x25ac05d86b31662 0x35c4b7868f0012 0x30fc0798a08876b))) (q (q (w 0x143c28d895912aa 0x1a3c1da83b70776 0x35c4b7893b124a 0x25ac05d8b3110fe) (w 0x143c36640bb8012 0x25ac19580ba81af 0x202406d40098012 0xed6199890c8177)) (q (w 0x30c43ec8a5301b6 0x1adc57744fb92a2 0x1d1e3a6879e8d0b 0x2a02342c6950d09) (w 0x13ec4aa474d8d6e 0x143c284851312ba 0xb5c12e44fb8e9a 0x243410b885d00b2)))))) (q (q (q (q (q (w 0x179c5c6841f03fe 0x294c3e2862901b6 0x1f8c3ec87df0e42 0x25544a880f309ae) (w 0x143c284851312ba 0xef41db83bb0772 0x202634986b70d9a 0x237e34986b70d99)) (q (w 0x144c4a885ff0769 0x24ec492880911be 0x1a4420689549013 0x30d2404c9251012) (w 0x144c36648df8bfe 0x1adc46f89511663 0x1a405d48df8d26 0xcb4289890d12a2))) (q (q (w 0xee440488df0d9a 0x1a4c35b893b076e 0x2ec577887e8177 0x24ec27d896f0d26) (w 0x18ac2f740bb8d6e 0x102620486b70b8e 0x258206bc6b701ad 0x2405d84098812)) (q (w 0x14602885028177 0x24ec05d86af0811 0x1ad454040bb8012 0x13ee2c08c728813) (w 0xeec34880f309ad 0x18ac53e4809876e 0x1c0433c8be891bf 0x2efe032815695df)))) (q (q (q (w 0x21fc486821f1585 0xcac19a8333124a 0x2f6a561c3bb0772 0x2b0c4ac4c338a92) (w 0x237c4b0893b0176 0xb7434782fc8177 0x29763508a5c9587 0x1314283869d1055)) (q (w 0x1b742a3817e9057 0x30d61ad82fc8a8f 0x2d9c2a4855718e9 0x1c0c4b78689142a) (w 0x31262508436988f 0x22820c8c5410321 0xd441ba82dd1886 0x6440408303124a))) (q (q (w 0x6461dd870312de 0x151421f877902f5 0x169c28585030096 0x1af40c88955098a) (w 0x25ac0048139001e 0x2cf20c8c93b0176 0x1aac1dd83b9188e 0xeca21fc96b12b2)) (q (w 0x26c00947798c7a 0x26e2a285a902fe 0x25bc34e86d91832 0x255400789670e06) (w 0x1b64007809a967b 0x311e30086ca8137 0x5ec1a4854113f5 0x25bc34e8c1902f2))))) (q (q (q (q (w 0x255459e81798e06 0x240078191087e 0x64649d80bb12d6 0x5e44b78c190135) (w 0x1a8400789670e06 0x2d9c2a489fa8137 0x1f9c4508a1506ea 0xedc0918c3f185a)) (q (w 0x5e6381896f0d12 0x27ec2a085a30025 0x25bc1ba89671486 0x5e60bc89590e06) (w 0x1bd4379854112a5 0x1f8c3a5818906a2 0x30e40df855701da 0xedc0bc88a10a8e))) (q (q (w 0x25bc2d6800f02ce 0x25bc34d89550e06 0x26e43f809b0e06 0x26a0bcca151865) (w 0x2ec4b580090322 0x273c0bf409b9276 0x15cc2a386f50692 0x2574004800f0d3a)) (q (w 0x3b41a6417f8136 0x312a0c8c3b70776 0x64443f8b0901ea 0x5fc4aa88a10d12) (w 0x5fe49d80bb12d6 0x5fc1a6c57b16c5 0xaa20bfc09b12ba 0x5fe0bf89590136)))) (q (q (q (w 0x6ae0d587470625 0x3172154c2dd05f9 0x10fe30086cb172a 0x1aac02c8075121a) (w 0x4141ad88a080eb 0x24944aa82dd05fa 0x594070832909ae 0x25622a3c3b70776)) (q (w 0x1d1e089813917fe 0x151c28e8c3302bd 0x1c8450a89c30e8e 0x1b2c4188829104e) (w 0x79c34386ab0c02 0x1d63438075188a 0x254429380771069 0x1294422454780ea))) (q (q (w 0x79c4b38c5f0b82 0x255403a89510a4e 0x2b6c48640758a8e 0xecc3f682d50e82) (w 0x1aac1dd83b9184a 0x604630834b0692 0x5ee2a2817a8693 0xd2e2a4857517b5)) (q (w 0x5ec0f185450691 0x1d443f800f0b36 0x26c4ae817f12de 0x24ec05d896b0012) (w 0x78c1b6819a8013 0x2024070892500eb 0x228450a834b09ae 0x309434481910fce))))))))) (q (q (q (q (q (q (q (q (w 0x143428c895912aa 0x241db83bb0772 0x228204dc93b0d56 0x384076892500ea) (w 0x2f6c26b88090a92 0x2ee4aa83b70776 0x185c0bdc2d50c95 0x64616a8b7c82ff)) (q (w 0x18042fd890d12c2 0x209c1a4c41d0d96 0x30943f489c30f8a 0xeec1dc850512b2) (w 0xd22252c9510d56 0x1f7c50a87c51052 0x1aac00484a50176 0x26e04d89511276))) (q (q (w 0x319c4b78a071249 0x26e04d86870d16 0x1a24414817902bd 0x1aac635415f92aa) (w 0x2554344852712a2 0x26c43f851d02be 0x384276409b9276 0x25bc3a0861702b2)) (q (w 0x10fc20f86870f92 0xedc1dc860100d2 0x132402583c282bf 0x2ba4517802f085a) (w 0x2544257883507ae 0x54a0afc8e302be 0x5e61db83bb156a 0x21740768063156d)))) (q (q (q (w 0xeec0e781d71142 0x22820e7c1b1076e 0x46c0bc80ed03c6 0x255434481cf117e) (w 0x57e0d886ab02be 0x57c0bcc3271219 0x24ec04d81e710fe 0x4c06e415f8d46)) (q (w 0x270c6128c6081bb 0xee42e0841d0f82 0x3720e7c6ab0776 0x170425484a30b1a) (w 0x26c0af81d792ce 0x26c0f381d682bf 0x20a450a80ba83af 0xd2634484cd0012))) (q (q (w 0xd2436585fd02f1 0x171c4b086ab0d12 0x24ec0eb887f02be 0x20c408d8c2e82f3) (w 0x1a1c0ec86cb117e 0x17242fd86f112de 0x139c271895101c2 0x6c40bc895515d2)) (q (w 0x25840eb887f039e 0x57c33c867f0b8e 0x1a8c04d893b0d56 0x21fc0e988be82bf) (w 0xeec1dc8c2518ae 0x73e26484e682f3 0xb9c54889bd069d 0xb1c1688bc306d6))))) (q (q (q (q (w 0x75e004896711c6 0x123c1a4c01318c5 0x259c325864908ea 0x57c2dc81d70a7a) (w 0x75e30b8bb482bf 0x376251896701b9 0x22fa20ec62b0c81 0x16442cc895913ca)) (q (w 0xd2221fc3bb0772 0x10fe21f834992ce 0x1b2a252c0831071 0x132452e44ed8d12) (w 0x16e636c8c688a8f 0xedc1dd8a4709ad 0x3d41ba88a08e8f 0xb742dc83510e8e))) (q (q (w 0x57c492868b1276 0x163406e47c992aa 0x10fa3efc5c101bb 0xd2c2b487d91386) (w 0x22840f3881f0fbe 0x1aac07980f510fe 0x1ba4410434b8d16 0xd2c26b87470fb2)) (q (w 0xedc1dd87c912de 0xb7404d86ab077a 0x57c492868b1276 0x207c3ef434b92aa) (w 0xd2c04d857503c6 0x1fb40758c2e887f 0x79c0bc812d10fe 0x164c2cd8959117e)))) (q (q (q (w 0xd2425485c10362 0x26c355858d0b2e 0x228449d815f124a 0x165c1a4409b887e) (w 0x26c2b2857102bf 0xf5c216409b8696 0xd2e332879a82f3 0x170221fc35b09b1)) (q (w 0xb7421f44d988d2 0x25bc450832f124a 0x15c42bb857912aa 0x79c2e0443f8a92) (w 0x27ea21fc43f0ad3 0x1a4c2bb85c1075e 0x2ea3a3c09b12d6 0x1f9c3668a150d2e))) (q (q (w 0x164c4ac86b1187a 0x26c4b580090d66 0x1d1c4b7868f1276 0x26c4b5843f10fe) (w 0x36c4b040099276 0x25ac0048c408177 0x16340af40098136 0x12a406e80098012)) (q (w 0x202462040098012 0xeec61287e7142a 0x143c4ac86b10772 0x2554294887f1276) (w 0x26c4b580090a36 0x30c43f28c3e8013 0x1d3204dc95510fe 0x147c04d40dd8a26)))))) (q (q (q (q (q (w 0x244ae893b0a56 0x26e19b80dd12b2 0xcac4aa88091249 0x1f9c50a8a0d0a3e) (w 0x24ec06e8959187e 0x57c04d896e82bf 0x294c05d409b960a 0x30c43ec80bb91be)) (q (w 0x255404d895102bf 0xcdc004895d0a46 0x2ec4a8443f9276 0x2d8a05dc93b0136) (w 0x2ec3ec8bdb0a92 0x2494348843f12de 0xcdc2918955065e 0x25c06740bb848a))) (q (q (w 0x258221fc4ad048b 0xccc48680db11be 0x24ec61f87e9101a 0x26c4a880bb10fe) (w 0x2024559815481b7 0xdec634474781e6 0x57c4b7437b8db2 0xedc48788a106f6)) (q (w 0x1a4004895d1276 0x26c4a880bb10fe 0x1d1c08d8bc082bf 0x10344aa815f124a) (w 0x254403480db12b2 0x24ec05d887f0136 0xd44634409b876a 0x36e25086488177)))) (q (q (q (w 0x57e32584870c85 0x5e61fd84a102f1 0x191a1dac6350c85 0x2d241638747890a) (w 0x18c44b388e30dde 0x15ac2be83490b72 0x244ae870312de 0x25ba1a4c09b12d6)) (q (w 0x244ae87030b72 0x2af23e4c09b12d6 0xdbc450892505ba 0x25bc3e4835106ea) (w 0x244ae893b0e06 0xd244aa809b12d6 0x25ac00484248693 0x27fc4aa44258136))) (q (q (w 0xd441ba88a11886 0x20449282dd0f92 0x25ac004895d0776 0x10941a4893b0136) (w 0x20635084e28013 0x2204dc67f0ba1 0x2f2c2e843498642 0x1096336867f0bae)) (q (w 0x285a07ec0fd0a8d 0x15cc4f045478d36 0x186c1668b3a8cdb 0x1f7e14782148f93) (w 0x190a3f2c5c71701 0x207e30b8c6916a2 0x1fc241cc9d90629 0x2624009800d002e))))) (q (q (q (q (w 0xe7e1cf893c90bb 0x3ee07d81030fe1 0x2ca160c2c10595 0x10b421b848b0096) (w 0x228635d85ee8597 0x17c42f986c10815 0x1c5e36187168be7 0x283a2fbc6bb0bed)) (q (w 0xec10a48bf8a36 0x194c32683129277 0x39c07b837c8c9b 0x4c00b8804927b) (w 0x2faa447c88f001a 0x1a2c3654951873a 0x25564ec831292a7 0x270c4e381230d62))) (q (q (w 0x259e0d98c3692c3 0x1d640978b5b0409 0x1d663bb87730e2a 0x1e7c4c4c7191375) (w 0x1ac44ee812d139f 0x54c5bb86ca93cb 0x1a41f68a9693ff 0x7bc0f88b7e940f)) (q (w 0x283e5bb8158941b 0x23ca11ac2351635 0x4dc4794a178e06 0x2ad60318158826f) (w 0x179255bc61d1449 0xc5255ec79d101a 0x7c43658adb984e 0x5c3e94b0583e6)))) (q (q (q (w 0x234a3e9c00d0026 0x1db45068b09864e 0xc5258dc6cb1062 0x1adc5984b3d8246) (w 0x13142838a5c9663 0x2d6e1b78c6896a3 0x18ac5b3c6bb15a5 0x2c160918b0496ef)) (q (w 0x7cc34684bb0cc9 0x15544f14b7f83ea 0x24043008b08972b 0x1a1c58d4b098656) (w 0x236c3558c01120a 0x2c2419488750636 0x239a58dc32b1202 0x2c6e2e38b1b1702))) (q (q (w 0xc6c46d86ab1609 0x241419589010d0e 0xca443a4bb59802 0x2c6c4778b09176a) (w 0x7b438181369613 0x2414195890111f6 0x2c2658488e71802 0x23ca58dc1bd02b1)) (q (w 0x1aac3654bc18b26 0x3004482868717b7 0x234c2fe831b11b6 0x240458488f7064e) (w 0x1e1c15f4beb8656 0x18c23f83f70f7e 0x255c5b685e50bce 0x20c4413876d14a6))))))) (q (q (q (q (q (q (w 0x7d400181f117d6 0x2ed4355826504c2 0xc6c46d832910ea 0x23dc19388d30bfa) (w 0xe19589011612 0xc506895f0d95 0x234c2fe832910ea 0xc6c46d86ab064e)) (q (w 0x241419589010d0e 0xe58488f71802 0x414180835b112d 0x1a3c0f781f301c2) (w 0x2972130c00311ae 0x98447382658a42 0xeca130c8eb1482 0x255c180c3810572))) (q (q (w 0x20c43d0876d1846 0x240446986010d96 0x235c34783350662 0x236a3c3c1dd0006) (w 0x225c3c389578642 0x98417d835106b6 0x199425c8a4103de 0x7d400188d70d1e)) (q (w 0x146450b426183e6 0x285e25c878794ba 0x23ec2bf856d0fa5 0xf5c35084ea8fa7) (w 0x18043c388e69613 0x283450b88e68f0f 0x1e1c36588310eda 0xc8c48082ff01c2)))) (q (q (q (w 0x235c34786650972 0x23ac0f981f50006 0x21d418f88d303de 0x234a50bca4104c2) (w 0x29a44738a0d0666 0x1da43478b051202 0x235c09183150f3a 0x2c160f981f10006)) (q (w 0xb541178bf11101 0xccc48085fb11ee 0x2c3a5b6c8fb03da 0x214c316838d0fa6) (w 0x6e40e18a7d116a 0x1ad41d988bf11e6 0x240447b82b90362 0x18042ff824702ae))) (q (q (w 0x7c45b688d300d2 0x91e0f788fb03da 0x1ad63c38a691201 0x14642ba81e30b81) (w 0x1c0c4798787895e 0x1ad446983331202 0x1cfc582824711ce 0x1e743cf88970ed2)) (q (w 0xc5407080eb06a2 0x236c09182ff05f6 0x12e41308875142e 0x7bc0f981f10cca) (w 0xc46b868f03ea 0x36a123ca4111d6 0x147c5eb40db8c62 0x1ba417d42618d2e))))) (q (q (q (q (w 0x7cc52082470d6b 0xc46b868f03de 0x239c09b88f6848f 0x254c30085fd0e06) (w 0xc7c19188d31202 0xc46b88fb03da 0x236a09bc2471052 0x7cc0f88137167a)) (q (w 0x23ca09bc2470f36 0xcd448087030b36 0x1f4e18a812d116a 0x1e6c0f981f111b6) (w 0xc8409b8875048e 0x1f4a09bc13710ea 0x2dfa0f8c1f303e2 0x7c43cd8a410d6a))) (q (q (w 0x235c34781ef03e6 0x7c64ab81370006 0x20843f086e709a9 0x3cc564878d0f2a) (w 0x4dc25d81f110ea 0x235c0fa81f30d1e 0x149c51641378006 0x7ce1a885b883e3)) (q (w 0x236a0fac57b0de9 0x1acc45f42478646 0x1f4e33d84ea8d6b 0x31a4429c6331691) (w 0x23ec0f686d9103e 0x4de09b81ed920a 0x79c40fc4850b81 0x12bc28c85c0912f)))) (q (q (q (w 0x8d63618234916b 0x1aa448086b1048d 0x10344754137826e 0x17fc46f88f6848f) (w 0x23bc28988e7141a 0x1da419988d3026e 0xc8c46d86290f26 0x235c19a887503de)) (q (w 0x23bc35b8a810006 0x4dc4778247026e 0x7be01d83e28007 0x91e30e84a90c95) (w 0x290a43ac37518d1 0x1c0c5e048d386ea 0x23bc0f680031202 0xd2443f4003826e))) (q (q (w 0x7b61de85c4826f 0x1f2a1a4c3bd0f15 0x1a4c51243bd877a 0x1e2e40481368b8b) (w 0x20d207ec52101f9 0x149c41247cb8a32 0x209616c8b6e9013 0x2ba241ac6a909d9)) (q (w 0x1a6c0eb487f8d42 0x235e3628c2083af 0x5e2252c5270949 0x15ac4e841798a0e) (w 0x239e3588c2491b7 0x10ba475c6bb175d 0x1aa45f3442f8a0e 0x20e6358883891df)))))) (q (q (q (q (q (w 0x25b2475c44b11d5 0x110a479c91f00f2 0x2eda47bc54b0aa6 0x2cb460248fb802e) (w 0x2c4c53788829203 0x1a2c42a8952920b 0x1c26001870890ab 0x11ca3dcc7b91029)) (q (w 0x270c41c481588e2 0x11bc0f74839938e 0x27464ea89ba92af 0x29cc2f24a0d82a6) (w 0x26a250bc29f0536 0x178a516c6a90d5a 0x48c0aa4a6987da 0x1b6435f868294df))) (q (q (w 0x29f608b84f494e7 0x2b2635683ed09ed 0x1342574c10f1791 0x1c24582c4430a9e) (w 0xc52587c00306fa 0x3e2589c12905c6 0x3e6001870b0e66 0x209a399c27d040d)) (q (w 0x2c8c41a4b3d9072 0x1aac4a14b2391c2 0x1ac44cb4b6d8d52 0x22525b7cb6d129a) (w 0x213a5bfc8510382 0x213e5bf81b50376 0x4c00680171045 0x47427a486b90d6)))) (q (q (q (w 0xfe63df83f896ff 0x13aa37bc2df0ded 0x20ca335c66b0cfe 0xc11047bf8006) (w 0x1c2e001870a8443 0x1c32002c0030009 0xc1bc470d8006 0xdf6001837c86f3)) (q (w 0x1c52387c0030e1d 0xc3bb47158006 0x136e00184da8eef 0x1c4a3b9c0030ee5) (w 0xc3b747138006 0x9ae001826a8edf 0x28c2419c0031145 0xc3bf48a38006))) (q (q (w 0x1ebe00187ae8eff 0x2f7a3cbc0030f2d 0xc60d4a318006 0x24f6001893c975f) (w 0x16aa001c0030eb1 0x142c4cb47598a7a 0x148c4434bb59122 0x2212291cbb50a12)) (q (w 0x6b228bc9830a2e 0x148c28b40a98152 0x126c43745178d8e 0xa243224bb59302) (w 0x1c2c3924bb78522 0x2f0638a875a8e4b 0x48c5064bc9840a 0x2f9e0768bdf8d62))))) (q (q (q (q (w 0x5c0068013100d 0x129c3204beb933e 0xdf42214bf18c3a 0x160c2b7888e97ff) (w 0x30160ef83b28b07 0x294c18a86610bc9 0x306641888270f42 0xe6443e89dd10e5)) (q (w 0x192a60dc3810726 0x11bc40a4c218c2e 0x214e4298ad2902b 0x3cc611c0eb114d) (w 0xfbc49e83bc984b 0x1c3409843ef87da 0x30b608e8a0c8263 0x2ffa07cc0d101f1))) (q (q (w 0x14842724c2f8792 0x30ce1ec81071863 0x30de33c8681069d 0xb7435881230625) (w 0x1c8450a88409873 0x2472420c8311052 0x12bc3204c3d85aa 0x2d2a61fc60b0c1a)) (q (w 0x174a5a5c60b0c22 0x182c22585d103de 0x1c0c4d94c418c1e 0xd261a487ce988b) (w 0x257e365895f0499 0x29d2509ca1305fd 0x17f461e4c4b843e 0x87c08d830e987b)))) (q (q (q (w 0x314e08d8152989b 0x1c442e9832b1275 0x183c30582730d2a 0x161c3788c4498ab) (w 0x11445f5860b0c22 0x2c52622c4550896 0x1f1c127842303fe 0x311c418882f0eda)) (q (w 0x19c24d860f0c16 0x27c449a4b15935e 0x1844343868b1366 0x6dc0ab49358c16) (w 0xf5c58a897c9367 0x31142c281a093e3 0x310449d8307187e 0x115422582730ba6))) (q (q (w 0xd45a5860f0c16 0x183c30585d104e6 0x183c30585d0806b 0x235c0cf87b084e7) (w 0xfb44a589950a0a 0x93420f821f07ca 0x20c4417876d0f8e 0x1154228844b0d96)) (q (w 0x267c4be80670d4e 0xf1c4f883d707c2 0xeb449a803504e6 0x21ac48e82b90762) (w 0x112c22a845105b2 0x31544d78c3d0d4e 0x67e0798154806b 0x199c30686110e01)))))))) (q (q (q (q (q (q (q (w 0x55201ac3a9006a 0x1acc38042738e82 0xec610f824c860f 0xd220fc73f12cd) (w 0x7a42e0403585aa 0x114635d87008897 0x18341d48035134e 0x48c41c40358c22)) (q (w 0xfe61be83f888ab 0x174201cc03907c5 0x13d2307c5d31276 0x29fc47346118252) (w 0x674018819a8f63 0xb7c1708220833b 0x235e101824e90d7 0x1aa48ec3ed162d))) (q (q (w 0x2fd40b2406b8e4a 0x15402847258a06 0x270c529891c80a3 0x182c3068642923b) (w 0x270c5644035806a 0x18360ff82f88c17 0xf3a49ac2df05f5 0x1c4c409494b8f76)) (q (w 0x127e3ea849e92fb 0x1324176813d15d5 0x1dcc10e870e8fab 0x45c090837c933f) (w 0x89c3b7875e934f 0x15ee2bd8c70844f 0x2d124d7c10b15c9 0x4bc38749f18112)))) (q (q (q (w 0xa8415385e494ff 0x92416d8b9e95cb 0x2bae390876d05f6 0x90653a824105f5) (w 0x2c5602d812102a9 0x2c8c278804301f1 0x209c4e184bb0d52 0x208207cc137106a)) (q (w 0x9a630482690ee2 0x1dc63dd83cd1609 0x2ca582c5371041 0x10c4066848d015a) (w 0x10c42578530891b 0x181c1344b178866 0x2d1618d894e84d3 0x8a25a5c31b113d))) (q (q (w 0x2e7e125824f0532 0x2084103826305c9 0x1d7c3ad8537173e 0xef403483e7175e) (w 0x269c384870d0e2a 0xee409081170246 0x9a423089c309e2 0x48408b8123000a)) (q (w 0xb964e184f10772 0x8a25fac5490605 0x1ccc103824d04be 0xdbc5fa4207973e) (w 0x12ec34484d5187b 0x30fe41a8829142a 0x45c17283ed0e11 0x270c27883b90242))))) (q (q (q (q (w 0xdb41d942e588c2 0x2d145768b4b12d2 0x2dcc12781b10572 0x30fc17280210052) (w 0xbc434484d509ae 0x2854418876d0e82 0x2c8c08e81231052 0x20d441384bb0d52)) (q (w 0x185c2bd8944987f 0x1344384845b0b6a 0x285418d889f187a 0x1a2441787fd1052) (w 0x1c543ad820707da 0x1db41dc870d0ebe 0x1aa427882f11062 0x20d441389c30976))) (q (q (w 0x216c41288bc987b 0xbc439980c50636 0x2fc5af83b2818b 0x93c14c82b90156) (w 0x25a41b680c50496 0x134422d84651696 0x30f45a28b0f0aba 0x9a410383ed07e6)) (q (w 0x14395875f0eb6 0x52c0a6870d0e2a 0xee461f80ed01e2 0x48c08b8121023a) (w 0x1aa43448b2309e2 0x1cc43b682f10976 0x270c4148a151062 0x2322055c835104e)))) (q (q (q (w 0x208205fc1cd03c6 0x1d6c10340c58dae 0x9a638687150ebe 0x87c1d887330495) (w 0x1b5e38a83f90eb6 0x1cae12587330499 0x1c22399c59b1171 0x242a5a5c021082a)) (q (w 0x26ec05581230636 0x1aa441a88271386 0x2d7e16c83b28157 0x24ba61ec6171549) (w 0x1e9261fc8bb0b36 0xbe2135c35d04d6 0x5c40d47a58dd6 0x93415180c09883))) (q (q (w 0x208416f87770576 0x23c0e384410a6e 0x166c466408f8ac6 0x1544060cbaf133a) (w 0x7b45cf8201011e 0x5641f6841307ce 0x1d041728b4b0e12 0x48c41887310eda)) (q (w 0x269c3fa8715023a 0x1ca4386875f0ea2 0x13c41dc81170e16 0x48441389c30d52) (w 0x135426b84611646 0x20a450a84bb0d12 0xf9c060408f906a 0x1184047854f0e12)))))) (q (q (q (q (q (w 0x285434484d509ae 0x47409081171052 0x1aa427883b91646 0x20d441389c30976) (w 0x23c0798c3e811f 0x3102047cb23023a 0xac24880ad0b1e 0x2a9442c86230962)) (q (w 0xdcc44e8215037a 0x24e41c883b306ea 0x248c45d892f1252 0x158a015c0350362) (w 0x1e9c38987d10882 0x61413f835d0f46 0xac55682f905be 0x30fa015c2b90a92))) (q (q (w 0x93c14c802b0f4a 0x11841e580290496 0x2dcc26a84d7078e 0x23c00d80f100be) (w 0x1a245918123023a 0x1c843b687410976 0x20d44148a151062 0x1db4172401b8156)) (q (w 0x2c8c41386a91062 0x12ec34484d509ae 0xae41a8829142a 0x135401585b116e5) (w 0x285441887410d12 0xae41a84bb1052 0x13442da845b0e11 0x81c1f683f311ee)))) (q (q (q (w 0x1c3438a875f0eb6 0x3c40a5814d134e 0x1db434489330056 0x1ff44148a151062) (w 0x48408b8123105e 0x1aa427883b91646 0x20d441389c30976 0x1c241f384428057)) (q (w 0xee40908117134e 0x2d2c2d88158811f 0x135426b85530183 0x4841dc802b01e6) (w 0x1a2459184f1022e 0x20c43a084bb0d52 0x209c4e18829142a 0x1c0c49c402b906a))) (q (q (w 0x2ac015801a829b 0x226c1a689208037 0x246c04785510a9e 0xc62015c91708c2) (w 0xecc338828b1536 0x23e01a869b0dea 0xd4404786eb1241 0xa455682f905b6)) (q (w 0x22e40ec83910056 0x44c091811d1216 0x1c843548b2309e2 0x235441389c31062) (w 0x3cc26a84d70a92 0x285425d86891212 0x245c05588351052 0x484060402b8036))))) (q (q (q (q (w 0xac59184f1022e 0x3cc26a84d708c2 0x270c00d8909121a 0x20a44138741142a) (w 0x1a2405588351062 0x21ca00dc4bb0d52 0x12bc216402b8b36 0x1dc3f9408f8a4e)) (q (w 0x21f4601802a8157 0x30643d88890636 0x30208bc58d111d 0x61641a88271386) (w 0x2ffa0e3cb631271 0x248a103c3cb07ce 0xb96194828b8642 0x300c1a6c329187d))) (q (q (w 0x20d441389c305ca 0x228a0c2c01b030a 0x2082172c3f30436 0x2c2c4d54563867e) (w 0x21ec60088928e53 0x24e4639889c8e63 0x152400d87310652 0x13540c285570aaa)) (q (w 0x1a2441a8829142a 0x745c741858976 0x23442cd89a28f4b 0x182430388208f4f) (w 0x1fd619488928fa3 0x2e3e18d832910f9 0xbe215dc2bb0ee5 0x93a600c20104fe)))) (q (q (q (w 0xfbc41042818502 0x9a60138268987f 0x2522145c28b10f5 0xfb45cf4c418642) (w 0xc844a24c45882a 0x315e190894e98ab 0x2e7a62ec55106b9 0x92c3b982e50ec2)) (q (w 0x26e44db8a7885cb 0x29e61e38c3c8ec3 0x228631585c71141 0x81c2a78a791356) (w 0x15240ff870907da 0x1c2253cc3e508c2 0x1c343af8a79188a 0x1184418876d026e))) (q (q (w 0x20a450a84d509ae 0x270c27880430d12 0x12ec3548835104e 0xc0c3d34a799646) (w 0x49c17e83510dd6 0x3172093c54905c2 0xa6438982e50f46 0x93c16f86eb1802)) (q (w 0x8417f82f90496 0x118409b8a790406 0x270c27881270086 0x135426b86a9104e) (w 0x1c8425d8829142a 0x2c8c41a88310eda 0x310444641278d12 0xd22093c1270f47))))))) (q (q (q (q (q (q (w 0x3121a4c3e707da 0x3161f383490efa 0x49e00d81270309 0xfbc41086e70e0d) (w 0x1df617a884b0976 0x1dc441083f303d9 0x1b9e25d855d0dce 0x227a3d3c6bf0631)) (q (w 0xe4c5694a7986ea 0x1b9c3834c3d8d7e 0x1a2417a877d0dcf 0x20a450a88270d52) (w 0x3dc0738715106a 0x317609b893d1096 0x317e2ae854f0f9d 0x212c38783e70e0e))) (q (q (w 0x318607380f7127a 0x2baa631c3930f4d 0xaea575c6bf0726 0x2c2c4a342bb857a) (w 0xaec1248aeb042e 0x1dc41f98b9f00d6 0xb7c17987070aba 0xf944148a150976)) (q (w 0x1d7c49e884b0e1e 0x318407380f70e1a 0x20d4418876d18ba 0x31843738689026e) (w 0x285441386a90d12 0x39c38a88351052 0x4dc49e884b01ee 0xbce02181130f46)))) (q (q (q (w 0x7f42e383691159 0x1a6c30b8c690bb2 0x185c2ea4369806a 0x208436887068ee3) (w 0xf9c1f783c90f9e 0x24fa575c2f50976 0x3152585c8830642 0x13343638b17011e)) (q (w 0x270c27883e509de 0x13441e386a9104e 0x1a2425d8829142a 0xa7c1268b0b00b2) (w 0x19643b982210bca 0x1db438386ed0da6 0x1c3c529883d1062 0x10e41fc84630f46))) (q (q (w 0x20a450a84d10e12 0x4dc59180430d12 0x20d441389c309e2 0x2bac047c4bb0d52) (w 0x39c387820105ee 0x10c49e884b01ee 0x13c417984d1026e 0x2c8c35488271386)) (q (w 0x12ec41a8829142a 0x882585c7a30d12 0xfe43d1808f06aa 0x285426887090872) (w 0x2c8c02186891052 0x209c4e184f1026e 0x1c1c25d86a9106a 0x2c5c1ac8286962f))))) (q (q (q (q (w 0x1c2423284630492 0x1db4386875f188a 0x270c27880431062 0x4dc59186a9104e) (w 0x20d44148a1509a2 0xa1e38386890976 0xd5412582bb00d5 0x1e8c387808f162e)) (q (w 0x4dc386875f188a 0x1a244148a1509a2 0x270c2788b230086 0x1db425d86a9104e) (w 0xa1c38388351062 0xe1c0e480a8811f 0x98c12f82bd02de 0x4c43a78287011e))) (q (q (w 0x1d4c3a1872d0f5a 0x1c2421d84390e1e 0x1db4386875f188a 0x270c27880431062) (w 0x134459186a9104e 0x12ec41a8829142a 0x212c58581370d12 0x39c07b8043127a)) (q (w 0x270c27882f3026e 0x20d459186a9104e 0x92a047c0f50976 0x1dcc15d829900d6) (w 0x24d2054c1370e1e 0x1ac5cf41c986aa 0x49c00d808e84bf 0xfb420a8268811f)))) (q (q (q (w 0x9a65c7828a824f 0xa1e1be884b0e0d 0x23e047801b04d1 0x9a615082a30359) (w 0x92414e829b0359 0x9a63a7876d04d2 0x4dc11080a90491 0x110c3b182288153)) (q (w 0x2c12145c3e707da 0x135c230820703da 0x12ec16e87d109aa 0xa761f686890d52) (w 0x135426b84610e11 0x14dc19f87cc8547 0x1df417d8c3f057b 0x1c8400d813718be))) (q (q (w 0x209c16e87d11062 0x1a2435484bb106a 0xcfc3b942f387ce 0xbec410821904fe) (w 0x2bac0f6824b049e 0xa7417984d1082a 0x20c4390876d07da 0xb743e88829142a)) (q (w 0x1aa425d8835104e 0x212c38a870f0d12 0xa7600d813706fa 0xc0a179c6890545) (w 0xd443b88931692 0xb743e886e6870f 0x1c5434486a9104e 0x285414e837d1096)))))) (q (q (q (q (w 0x6c09b88351052 0x1bbc2ec45378976 0x4dc14346e78d36 0x179415380028e5b) (w 0x1cb437686590da6 0x118c1fc821f1896 0x14dc26887090872 0x20f43d0820105ee)) (q (w 0x209c16e87d114a6 0xa7417986890d52 0x20d44188829142a 0x6c09b8129025e) (w 0x2a40f640038976 0x1ba41aa83591042 0x1c5416e87d1050e 0xa7400182fb026e))) (q (q (w 0x1db409781290036 0x209c16e88310e42 0x1a2435484bb106a 0x3dc10186148007) (w 0x20c439080030153 0x1dc43944003906a 0xd34060428787ca 0x13c4001812d0036)) (q (w 0x2c8c35488271386 0xe25d808f106a 0xa2c17082670189 0x1e8c1e484bb040e) (w 0x1f44103408f826e 0x12ec04782dd0252 0x23e1e48043026e 0x224a060c369129d)))) (q (q (q (w 0x306060832106d2 0x1b543b982970432 0xbd438788210d9e 0x152c26a80d107de) (w 0x7fc100808f0882 0xf2c20a824d049e 0x1db409b8689078e 0x20a450a8a7b1062)) (q (w 0x2c8c35484f10086 0x20d441389c3136e 0x31cc4d8408f8976 0x24f447b828b915e) (w 0x23c26884d70a92 0x285453d81370d12 0xf9c59180431052 0x20d441389c309e2))) (w 0xbf2047c4bb0d52 0x81c17080c50ac6 0x3102062c4bb0692 0xa7644687d105ba)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,50779349004307406692982825),(2,1805979735667294212),(4,1491011),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(13,6198651001501764984857),(21,123705258917912),(26,235),(28,954875284611965077),(32,108203214755541699262603271),(38,113260906021007),(40,9076770979996205637767),(43,64987179143083960426365063),(53,178283313818643190094904737796),(58,8302025724603659403412),(63,62871559003799854209179781),(64,990910679573217476),(71,168800160675832510175079415134416588316696),(72,5030552625516973389041000359534712),(77,134156258009284),(78,66498484023084433015996549),(81,1035927981531660455),(82,126458200121478),(84,93091752605228492617228293),(85,76169742915970285777748092),(89,1035945575865442438),(93,16980590653),(95,88521222914078),(96,5071087726002641718849551621914648),(98,169913813082296613583373449721308992807152995433802497989749669894),(105,102762974726246477106176019),(107,136905574064343),(109,13893181616),(110,16711868617),(116,10330320812410021150725),(124,2454429079867296237708086993920004),(125,7822126636516986896468),(126,117111478493331),(132,7969952822025031950489),(139,1013423179547475992),(147,27038940047802421913341589439154512993368414502918),(152,163424406791147737239764647940),(155,548888),(166,1135006070264832052),(167,15827450544176243048456),(175,15839387824),(188,118211795869897),(189,15839396009),(190,972890232944361608),(191,16980246697),(194,50779349004302458756169748),(200,15503851689),(206,8117414157133615939717),(207,10330559516384411435016),(213,292172589650920817312087097366),(227,120958359666740),(228,11363757363134139375652),(231,9003002018649833898131),(235,16980082875),(242,1139548161054703789),(246,27112816739),(247,954875284611965093),(248,1013430875927609497),(249,2072637),(250,9335178535359395365021),(258,1315075283132653572),(259,144294679154210597108698960016868626284550),(266,810742502202318980),(272,2150190453584585897409895756611588),(275,262474118076930293647676858374),(276,10847144912193109417990),(279,1040435979339767970),(280,15503646889),(282,130857387352239),(283,819750800968704134),(284,126457260597382),(285,1035923583082487942),(286,1035927981531652230),(288,422001312653412968016266689079482897539113),(290,62871706577752443885592712),(291,139103322087600),(303,221520352393136551894413717537570620040962320332013572),(304,16711852233),(306,959382182840967316),(308,1072087507826627908727961018394),(309,37480611392548597035008028),(313,1950072384023330824),(314,1135011022027219100),(320,89464532510089730620424200),(323,7231871364600563548231),(325,120954601431068),(334,124825944829288243893018648),(337,56494542790847540506626119759902588932),(338,11437512780695877312527),(340,11363716799950899027988),(345,131404995559591),(349,14610298719827592028177),(350,1837536825943236669),(352,1053944579265732770),(356,7674633752569565028492),(357,72241804197143180798927044),(359,1053944579265675409),(370,14864826765335248287130871984583288696117645338179551306514438),(380,1387141674136010772),(384,103364830945329),(385,16980345020),(387,137455665529022),(391,1396149973036613654),(395,136903559659574),(411,2040024),(421,93998484012079937745469490),(432,1053946228331790493),(434,8633927506343123763357),(435,9335106447525834768546),(437,1053946228801650850),(444,262468981064678267941168398340),(445,16980025501),(446,1842008532686258180),(451,990887585734688792),(454,1053947327709200543),(462,1053947328447479970),(463,9224218816401206665373),(464,130855844028592),(466,137455463686303),(472,89464348038150891925479432),(474,129756265054383),(478,27381252195),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(486,1459208065542299652),(487,1459212463857246212),(497,954875284611965060),(503,245138425051357206955090681877),(507,12027664488512367419398),(508,252563344724350999821138575364),(513,579421832775745762476176982148),(516,16711999704),(517,963883583378350214),(518,16711868629),(519,200118431744044),(526,15839584464),(527,15827545123067422515222),(530,950367285595668612),(535,9150553451591300604024),(543,7563957791726800871560),(545,15053020595190753755202),(547,923326993851793540),(549,1013430876934635665),(550,932334193106534532),(552,137454927274174),(553,986377388634980484),(554,1860034478551121945),(555,119860593524899),(569,139104060407996),(571,1067447680156934276),(582,38219645829515324900525405569062936712),(591,262472305868950137102397882384),(594,123708548259973),(617,1531274456545656852),(620,8302025743848334467232),(621,1842030525603495980),(626,990910679573102740),(630,1693419988264484949),(633,188022327394326),(636,227054990180374),(637,16980287645),(651,1121515609998917656),(657,977398225181523992),(668,12986944727088527310875),(669,15827855904980976943130),(675,16980394180),(692,1013430876934635673),(701,139104060448925),(705,9335047910074916995096),(732,2072764),(738,139104932954300),(746,15839297700),(749,10330568524683647590420),(758,57430433512784046031290513),(761,71939609680759268614389894),(763,130857387475110),(764,2072749),(770,201218077605934),(773,15237474523479968129046),(774,1387199398966370324),(775,9003074081739215569064),(776,12618104419007622209555),(778,11363739315200122454036),(788,11363577185613537116185),(806,1396180210076278806),(818,126035018231867610875183154),(821,1022438075987951764),(822,139104060448981),(834,16711868569),(858,16711950549),(875,27038940035552090550680900675133361399526603145220),(883,9335070436322008604836),(891,93091568137790504703533081),(892,11363577188362450542617),(900,22972247214609227875139588),(901,1751936540138848260),(902,1769950938648330244),(903,1787965337157812228),(904,136905037201604),(905,1751958533056086060),(906,1823994134176776196),(907,75566866777478066511241399),(908,3514711),(909,15385107025613780828180),(910,3800421132487614603286),(911,3514653),(912,3547445),(913,15237542059880044871702),(914,334876068736615116461166612390952561721492),(915,3350793),(916,1135015968889602150),(917,732948758678933967724783665156),(919,3514641),(920,83571205636120),(921,123706332741662),(922,85772174950428),(927,3514649),(928,3547417),(930,3416349),(931,130857723093168),(932,10268082216),(933,3547421),(934,16711876823),(935,3547423),(939,3219749),(940,1008927826928844958),(942,3350821),(944,56826647010265992777535161802250797060),(948,3481897),(950,3547433),(951,1769972931565568044),(952,16980148388),(953,1783483730447679532),(954,14352044320389790793794),(955,1819512527466643500),(956,1076490615821664416),(957,14499618272979467206722),(959,3910970979345934680080),(963,123709353959581),(964,15385134047211947704346),(965,186922681524277),(967,2531609),(968,3121461),(971,14647012062339038109700),(972,124825944554537327589056537),(976,3547447),(978,10920940888539839766533),(979,855784546461073558),(980,3350845),(981,3187007),(983,3910993503941141299230),(984,6937351642939749948146845980237846),(985,3252549),(987,3318085),(988,2990417),(991,419247152002633912475140212974033521770502),(993,12581147876616525348872),(994,3481929),(995,3514697),(996,123708548423849),(997,123709353959560),(998,1837536825943212090),(999,14610298737421724516418),(1000,15237542093418975084594),(1001,9261364524271848161428),(1002,959367336615452819),(1003,756685010740740136),(1005,102762974748764479068282900),(1006,103065538357668497993728060),(1007,810740302977540228),(1008,3514709),(1010,15503909065),(1013,12654997889560707645462),(1015,900800198816596040),(1016,954843394345042004),(1017,1134987379439861884),(1018,138550612819992),(1019,963850593599782998),(1022,3514721),(1023,819735405523927094),(1025,1035908187637710950),(1026,684627416702812184),(1027,1008886589873487968),(1028,1040455222470844551),(1030,3481959),(1034,139101979844796),(1037,810728206269186100),(1039,1013430876934627488),(1040,124826092412252981700476978),(1041,657604719426961424),(1042,12617769105),(1045,1139528917520589001),(1049,983027758703992443763981205508),(1050,1693419987324821589),(1051,1117012568181407864),(1052,1860034478551121942),(1054,3416445),(1055,15973753037),(1056,113945538557681798851362836),(1058,128657961615495),(1063,711654512695975969),(1065,9335160515460978942114),(1066,36574359943351278141587476),(1070,981901280825409620),(1071,8486403092793753395252),(1077,2150190453584401461496005454520324),(1082,16980590749),(1087,1013430876733325513),(1088,15839584432),(1095,981897982155882520),(1099,1013430876934627481),(1104,1892550),(1105,262470492037476332793191841836),(1114,1013430876733251744),(1119,136905708282069),(1120,711649014467035166),(1129,16980222109),(1131,89464347812967061796225029),(1133,16980336853),(1135,2040039),(1136,1540297598853357590),(1138,27808430103891370167156756),(1139,12617964804669589348377),(1141,15503827106),(1143,4464526444837889818644),(1145,74960817064825511073480744),(1147,123314344747336099095494722),(1149,8634058124478226407589),(1151,27808430103891370167140360),(1152,1035937876733272169),(1154,900803498021822473),(1159,3579051193653321211912),(1166,124825944775242849677025318),(1171,9002984002601856114836),(1181,887308094182588581),(1182,15089819494550180372486),(1189,1837514832556367876),(1192,9335124486663490076834),(1193,1693419988264484917),(1194,103374595089849083306106902),(1195,995412079304810661),(1197,136351589531702),(1199,299617157098853683939135242248),(1200,1860034479021023257),(1201,12544308441011691626564),(1202,188024407908419),(1203,10330415389101976133654),(1204,12818235422),(1206,1116972980930379896),(1208,1117010918913966200),(1214,1643872141999194156),(1220,1932109117167149078),(1226,981902380337037398),(1231,17613609726801645310645872814238875652),(1235,15089828501747556081668),(1239,990910679572783237),(1241,10330316306611169271816),(1243,1540287703248683081),(1244,1540287703248683087),(1245,1540295949585915926),(1246,128655679652002),(1247,154487222747158),(1248,3210048738393241862152),(1249,3383639),(1250,7261870196598804012851693875413014),(1251,3383607),(1252,2547993),(1253,292172589650934328110566522900),(1254,292179541232660548004851425302),(1255,1400684361137430550),(1256,1265576372316315670),(1257,5111771402567281864138860839272596),(1258,2810137),(1259,1265576372316291094),(1260,188022327238678),(1261,11437512784544503603222),(1262,11437373172956055117855),(1263,139104932954332),(1264,139104060408021),(1265,12544308438262644121620),(1266,3210116308882340356127),(1267,7969952822025367494789),(1268,93091568025196665124397081),(1269,1540278906014392345),(1270,130304208502836),(1271,130306355986516),(1272,8302007721203017785497),(1273,1139546511787262172),(1274,8006697641899207491636),(1275,977347095474798616),(1276,977347096280104984),(1277,139104597278908),(1278,1116981226327769118),(1279,299617157098853675141968347156),(1280,990884285320429608),(1281,10268639272),(1282,8006643616846426308648),(1283,31133418915280303409061913),(1284,12654988898856275050516),(1285,4464503925739235082260),(1286,35666521794923948306251796),(1287,1697874653382606856),(1288,2941271),(1289,11474397260544529956884),(1290,3416405),(1291,7261870196598804012843447135625254),(1292,10268098600),(1293,3624206360),(1294,9076838540038265970854),(1295,15385107004170954899476),(1296,83570937102360),(1297,8053391384),(1298,139104597409980),(1299,8006706667240404090934),(1300,116561051746388),(1301,7969952819276588228756),(1302,136354877857879),(1303,124259109773476),(1304,3456759802610970293228846808983953707041439748),(1305,9335178535360133464226),(1306,15839133871),(1307,16979984559),(1308,1139548159443902652),(1309,3088693),(1310,9003024538847128756372),(1311,9335169512215812751480),(1312,3416373),(1313,139101979771037),(1314,10367592619970448998420),(1315,12581201908815595192340),(1316,287227781813447336650000859156),(1317,9297843613625530097688),(1318,810736453881167924),(1319,963858841211764822),(1320,13909367499717016698900),(1321,3383655),(1322,16980492464),(1323,2352987320682783589940046306942996),(1324,70730462455180858096132256),(1325,703187724824897537175839735820),(1326,972894631594893460),(1327,136905574113496),(1328,134155586904269),(1329,1121512861085368344),(1330,139103388934308),(1331,11363716812595618291732),(1332,886400735498763035597200875593),(1333,1121531563521777865),(1334,5829855722268025618455),(1335,10330568524683177787400),(1336,11363716799950899028004),(1337,9335151503865019818162),(1338,11437512784544503603238),(1339,138555176222774),(1340,1139514621787815964),(1341,12544222866021097578525),(1342,12618104419007621963795),(1343,119989097627488584571437060),(1344,16712122584),(1345,134155586871492),(1346,1540278907021344823),(1347,104465417109565),(1348,1071976571437711533),(1349,15973613741),(1350,124259109470341),(1351,1130526666135290014),(1352,138000387637410),(1353,3210048751039504760857),(1354,130855776870576),(1355,3579060201952221798408),(1356,810733700538114069),(1357,103365838430368),(1358,15973351505),(1359,10330361346455935041553),(1360,32947139699609123953328172),(1361,66497856896837421320347788),(1362,1139540462862368932),(1363,99135754459968184181399577),(1364,136905708183705),(1365,139104597328036),(1366,11363577184513824161817),(1367,1481701871268839432),(1368,12544348966810663755796),(1369,2793753),(1370,10330361346455935025169),(1371,139104597156028),(1372,2810165),(1373,257506036793998641153001570312),(1374,93998336402091954316001318),(1375,26297272838392927807021076),(1376,26297162157928486757777430),(1377,11363757332347545362452),(1378,16443621559),(1379,287229897544375165541547163668),(1380,12618036865013211799574),(1381,7895855029175781105673),(1382,10330424401798990340103),(1383,9224227824150620070042),(1384,10921215611965601529864),(1385,139104731644094),(1386,6715326459403781218327),(1387,10367592616121956859924),(1388,11437512780696078565398),(1389,13909376486572957155350),(1390,12618104419006816870422),(1391,10330415389651463372805),(1392,73753219726077949579468996),(1393,10367606130769331109908),(1394,108203214755541699262930991),(1395,972894631460675720),(1396,7859209291242790887558),(1398,102763306898245296610058260),(1399,1121531563119272126),(1400,1121531563521679513),(1401,11474397264393022095380),(1402,136905708282057),(1403,118207701319704),(1404,134155586871460),(1405,15973589168),(1406,1337586683192967176),(1407,89464347903039054343880729),(1408,963859941059395735),(1409,108203214782563847118676038),(1411,12544348967910376710169),(1412,990909030104375444),(1414,136904701427878),(1415,31058303747765227422242107913627348262702691696644),(1416,35667591737635661448134676),(1417,11437512798288398827539),(1418,10330568516986596392967),(1420,1013428676904648840),(1421,10330307299411780313096),(1422,287233222348656069942127542292),(1423,8302025743848334500000),(1424,9335065929974206242976),(1425,544992735355641878),(1426,207263780880406),(1427,130856984846512),(1428,75564874335441879278280861),(1429,66497856896837421320347796),(1430,1035937873579024425),(1431,138552693170293),(1432,136905573982409),(1433,9150620954448621805607),(1434,130857387704486),(1435,127008023036070),(1436,103365905481887),(1437,129757473218736),(1438,1697904891965784086),(1439,1139544861311533220),(1440,99135754595085519187116040),(1441,1108016365921771682),(1442,138550612820022),(1443,134155586871497),(1444,1139539361270186146),(1445,22972210321121080456060934),(1446,12544348966810663952413),(1447,135255904018630),(1448,118211795820692),(1449,9076770979996205965462),(1450,9297978755151536250903),(1451,1130537662727880868),(1452,65289669037080275546341511),(1453,16980590773),(1454,10330505466592283009046),(1455,104466222416017),(1456,93696104730988573316341785),(1457,2072796),(1458,103365905481791),(1459,139104194715838),(1460,103365905473693),(1461,93696104699460627078701094),(1462,117659958976631),(1463,136353804632183),(1464,1693419988130267219),(1465,10330559509787811454981),(1466,103915996545052),(1467,16980435134),(1468,299617157098853675141968347144),(1469,138552894521374),(1470,15503851696),(1471,12618104419007622012953),(1472,127008761372873),(1473,9003002018100078477460),(1474,99135754491495030974652441),(1475,99135754568059523376398344),(1476,108312969494662),(1477,10330505466592283009044),(1478,99135754568056224505602065),(1480,767558489697981452630001631241),(1481,1932061834005889044),(1482,102763306875732796166021140),(1483,100067436838928),(1484,93696104699460626340372505),(1485,137455463948478),(1486,4949442797771027124376360593703044),(1487,6004321182859828938078344638955526),(1488,108202698242201285109932073),(1489,1108012517094252719),(1490,12544308438262912557124),(1491,9335169515514481582200),(1492,89464348038150891455676424),(1493,104466222407825),(1494,15503827120),(1495,465525886210939919018184838516080050905092),(1496,1585381974309830688),(1497,1117012568382709880),(1498,9298059812248247607377),(1499,130855843766437),(1500,2941239),(1501,18740379517029239962648584),(1502,118211727753246),(1503,10330505461644010897425),(1504,1319590975911280644),(1505,128655344148642),(1506,84931392507254564823752729),(1507,9297978721614351212598),(1508,19948899517284195091136516),(1509,1067452079008948356),(1510,73752444949314404689027219),(1511,2941209),(1512,66498484090639526938181777),(1513,137455463809199),(1514,16980287693),(1515,16712106200),(1516,7895918079571503816727),(1517,1693419988130267191),(1518,93696104915636158038458375),(1519,3210116305032505925652),(1520,108203214755541699263078479),(1521,215511728767022),(1522,7674638256168252850309),(1523,3210116305032505958425),(1524,136905171460322),(1525,1008926177124515936),(1526,16980590812),(1527,114852565071885135562563644),(1528,139104194502857),(1529,128658364047522),(1530,16980082781),(1531,13960323248),(1532,1134999473195065384),(1533,63778253305456582278062212),(1534,609136020532996765652469596294),(1535,262470492037476332790507159556),(1536,11363433067126389547028),(1537,12618117929806705647647),(1538,855787295105851537),(1539,1116985074954018856),(1540,16577495204),(1541,9003002020299101733012),(1542,134155586674861),(1543,134156258173092),(1544,1860051523129196566),(1545,9076770979996407218326),(1546,1540287703248707606),(1547,130857722839121),(1548,933442456991607486040481513494),(1549,11437841596797472383000),(1550,103669742931986839857840166),(1551,15200585535083281694728),(1552,16980246704),(1553,7822122094977765023765),(1554,954848886466486293),(1555,3088695),(1556,9224480056519031406770),(1557,9003002018649834406021),(1558,35666521794923948708929556),(1559,17614096571487847391846150224063021060),(1560,8117526769666905809044),(1561,990909029500002437),(1562,93091900318791571029073940),(1563,1022421581635739802),(1564,11437373172956055117849),(1565,93696104730988573517668377),(1566,16980492471),(1569,299610809094503501972048855069),(1571,13872496543863465910313),(1572,972891332455989384),(1573,93696104915640006664953897),(1574,93695551328666361425813529),(1575,1855549574849921128),(1576,8117540287063193264261),(1577,10330424396851120906260),(1578,123155570753590),(1579,138548733771830),(1580,1108012517094449353),(1581,127008761307337),(1585,100617260679318),(1588,16980590780),(1590,93091568137790504300855325),(1591,1860051523129196614),(1593,16980344989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611504,get4 s2611504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23dc49e80c509ad 0xf9c25d854b0aa6 0x1b3c14b80c0818b 0xbd40dd8821057e) (w 0x2e7c09881ff0402 0x34438687810ebe 0x1b5415d40c1826e 0xb740968821038a)) (q (w 0x1c3c2da87510182 0x104c1e482070e1a 0x3dc1f783c7082a 0x31426a84d101a2) (w 0x4dc344808f053a 0x1ff441887210eda 0x20a450a8a7b105e 0x2c8c35484f10086))) (q (q (w 0x20d441389c3136e 0x235a047c7030976 0x7b2060c7091696 0xcfc3e888210ec2) (w 0x1edc10087a906ba 0xf3417e82ff0f76 0x64e1800105c2 0xa641728c631291)) (q (w 0x92c16d82df042e 0x80c0548c0105fe 0x43848b4b0182 0x44c09b8689099e) (w 0x29ec41887210eda 0x13c40218829142a 0x1aa441a88271386 0x152c0478b230976)))) (q (q (q (w 0x9a411440018aa6 0xb7c17a816f0492 0xd0c0d640c18eda 0x30441087cd068a) (w 0x1d0c09885b10e9e 0x344386875f0e1e 0x2fb439440c1826e 0x1f341a18a75042e)) (q (w 0x30416e88210d9e 0x1e844dc848103da 0x34438a854907ca 0x1aa44e184f10086) (w 0xaec12f40c1826e 0x1d7c38782df05ea 0x6b2062c1370e1a 0x1f341a283430b62))) (q (q (w 0x7b409880c51042 0x31609b80d10e2a 0x1f3415e83430481 0x7b406282dd1042) (w 0x23dc4dc84810182 0x3dc49e87150516 0x152c00084d701a2 0x1e8409b86890a92)) (q (w 0x20c4390874f0eda 0x10c4148a1514f6 0x20d441389c309e2 0x23c59184bb0d52) (w 0x2d5419088928003 0x93c0ff87710183 0x4c40d181bb00d6 0x20d4418876d026e))))) (q (q (q (q (w 0x31607b80d10086 0x3400b80130fe5 0x260421884a10b42 0x9240ff877116aa) (w 0xc2c1d8821f00b2 0xf94418876d018a 0x10e41fc8459078e 0x3dc384845b0b6a)) (q (w 0x209c4e184f10086 0x1354068808f0d52 0x285426881371646 0x1ff434484bb1052) (w 0xc0008835105e 0x31a2062c0350036 0xbec16d8c6314f2 0x85c14c82bf04fe))) (q (q (w 0x1b643b881ff0496 0x68c0dd806b0182 0x1db408986890262 0x285453d88310e42) (w 0x1e0c25d88351052 0x115a060c1370e1e 0x19a41d282790b42 0xdc406d85d70cce)) (q (w 0x2d544c088b30766 0x92c2e181ff0ee2 0xe2405e85e50676 0x285c0e283810c0a) (w 0xc2c096821f1896 0x6c406282b90182 0x116422d83f90b6a 0x20743d687530872)))) (q (q (q (w 0x24f41e3870f0e12 0x135426880d101ee 0x1e8409b86890002 0x1ff452988310eda) (w 0x20a450a8a7b105e 0x209c4e184f10086 0x2c8c25d86a9106a 0xd400d8003011e)) (q (w 0x1cc2000c0030e06 0x400d81c70652 0x23e00185550a92 0x1c240da845b0b69) (w 0x34409b81270262 0x85205ec043004e 0x1cc40b2802f0652 0x30608980e1050e))) (q (q (w 0x302062c7f51271 0x81c36a877304f6 0xc340d887d11042 0x1cac2da82170432) (w 0x104c1e4852d077a 0x1b1c20889b7082a 0xf1c2d684ef099a 0x1c543ad870f06fa)) (q (w 0x2f4021813701a2 0x270c278802701f2 0x285426886a9104e 0x1ff434484bb1052) (w 0x20d4418876d105e 0x40c2808f1646 0x1aa060c01b0006 0x116c36b85b50382)))))) (q (q (q (q (q (w 0x1ae09b87090872 0x2f403587030181 0x13c4013804301f2 0x28544e187fd09a2) (w 0x209c41780d10eda 0x20d459188311052 0x6c25d86a90d12 0x23c00081850006)) (q (w 0xd443068aa48003 0x1f7a001c6170606 0x23e2ec806b8066 0xb8416f82210bc9) (w 0x8041ab82f8817b 0x3e631584508183 0x1aec2e3862b0be1 0x4c610f85e8824f))) (q (q (w 0x17420b7c48b0c81 0x49c49841858cf2 0x87c09389aa835b 0x189410a41c1842e) (w 0x7b610b8126838b 0x26f2103c5c70ba1 0xd413c4229806a 0x93e01a8a588483)) (q (w 0xd9212fc0350719 0xd41b54269806a 0x9ee01a836084f3 0x2d2213fc0350739) (w 0xd41b34287806a 0x3601a800c8517 0x4a14cc035059d 0xd400b4013806a)))) (q (q (q (w 0xa7601a8844802f 0x2f0a15dc0351685 0xd45f942bd806a 0xb7e01a8402859f) (w 0xb02172c03512a1 0xd447d42c1806a 0xd601a885285e7 0x26c2000c23f0001)) (q (w 0x49c47c42f58e06 0x3440d430d83f2 0xcfe19087fe8677 0xd0e00680170ffd) (w 0x200a1a2c0170fe5 0xd2600680170026 0x6e000801b10f1 0x254a1a6c7031125))) (q (q (w 0x2c621b0c0f314a2 0x76444a43658112 0x8a21b3c0bf1156 0x4c19d43698c36) (w 0x1c0c468436b802e 0xe7630d85d4871b 0x4419f43a58412 0x1f5a1dec0150016)) (q (w 0x21f21f7c00d002e 0x4c1a243f981e6 0x3cc4974345801a 0x149c4f844039112) (w 0x118e311888e8883 0x21ea1b2c52706c9 0x120654c887101ea 0x26ea063c0af018d))))) (q (q (q (q (w 0x259a267c6a90246 0xc7c43e4537823a 0x4740d989fe8a97 0xc7c49145538d52) (w 0xd822b1c01b064e 0x1aa425d8a1b0d12 0x31cc4a743618002 0x15542ab831f113e)) (q (w 0x158c00d83610a92 0x158e381873086c3 0xeca306c1231645 0x1c0c449837505aa) (w 0x21c443981cd0036 0x2ca2367c4bb14f6 0x306c36746d38cde 0x2c8c3d08a15025a))) (q (q (w 0x158c5ed88311052 0xd861b0860d0d12 0x16aa2b1cb451271 0x226a367cad3091e) (w 0xca44848a7b10ea 0x12ec38189210db2 0x441a8829142a 0xcc41b046d586c2)) (q (w 0x18cc32443618daa 0x192c156828a8dab 0x18742538bf10de6 0x4c00c42ad8d3e) (w 0x22f234fc00d002e 0x1b443c446d78b36 0x2c8c096802a8dd3 0x16842d48bea8057)))) (q (q (q (w 0x1cb618f89168e53 0x222430689450002 0xcc448b474386c2 0xd861b087430002) (w 0x152c08e831f0dad 0x6e1b0801b1646 0xd8400d860d0055 0x4b419887328037)) (q (w 0xd840008a191646 0x4c1f740018036 0xae00983428037 0x2c9a1a1c0ed15d9) (w 0x30ba1b0c2d50596 0x1a6c0c243ef8796 0x21520c2cbed0c2e 0xa0c102454b86a2))) (q (q (w 0x1b5e15e83b28c1b 0x2d342b0835b0fb9 0x50409e896c8e87 0x22c40768890827b) (w 0x1d4e5088ac88ea3 0xe7a3adc20914c9 0x20da1cfc2411522 0x165c3afc58d0af2)) (q (w 0x7860f084b50b82 0x17023b0cc1d11cd 0x18d43234763896a 0x1e0e2d088368efb) (w 0x9023c4c1c310d9 0x9cc3f647a38c4a 0x1a342aa8ac684e7 0x1ede3e284208f5b))))))) (q (q (q (q (q (q (w 0x1f3631982c3164d 0x1f7630c83d30ba9 0x1f7e2c68597106d 0x161a3c1c5a90f05) (w 0x120c05945878a7a 0x30e23fac433086e 0x26ea40ec123139e 0x1be4410c78d1386)) (q (w 0x153c45148358246 0x25f420748458aba 0x21d62cd88ce90a7 0x12bc220824f06c9) (w 0x22be2cd89a086cb 0x1be246bc4a90b81 0x129c32548fb86a2 0x1641f28430926b))) (q (q (w 0x25f62a4871a92a3 0x26f635686b1128d 0x192a4f8c52f066d 0xfcc5ff4a118c36) (w 0x27e45904a1987ea 0x20da528c9a112fe 0x294452cc5990b1e 0x74e4d0889103a6)) (q (w 0x9aa528c381150d 0x6fc563426b8506 0x7fc5564a658aae 0x21e043848c954b) (w 0xaa575c73902a5 0x1f72576c5a10b52 0x1c8447d4b0583fe 0x13d42a487ed0dea)))) (q (q (q (w 0x3cc34884bb1622 0x1a4c36c88fb8d62 0x1fae3f584f49617 0x21f20fac37503e9) (w 0x27944394b178646 0x1b6438083810732 0x2c862fc822893cb 0xc8c43e848f13c9)) (q (w 0x12041ba89fb0b06 0x160e35982f10d26 0x1524438837513f5 0x2c8e34884d514f6) (w 0x1b6439080bb05f9 0x27e45eb4b4385ba 0x21f45a187e31646 0x1a4c36384bb0646))) (q (q (w 0x16dc2974b238d22 0x1acc31c86cd070e 0xfb43f684f09693 0x27945a4888b1686) (w 0x1334191887d0d62 0x1a4c37284bb09de 0x2c8c20886b30d22 0x2e6a2c1c3350b06)) (q (w 0x31bc3c649e58db2 0x21ea591c2dd05fa 0x160e2c183350656 0x283254fc1c3153d) (w 0x192a5a1c11d0372 0x2a7c42c4b4985a2 0x2ad60e18ab49697 0x18a43a0824302a9))))) (q (q (q (q (w 0x26ec41087eb0fda 0x3cc25d812305ba 0x26ee13989ba96ab 0xfba139c2731591) (w 0xcac48443ef876e 0x2e6e0d98a0c971f 0x18a410c82010f5d 0x208418a8313106a)) (q (w 0x48c16e8b43139e 0xaa3d7c0f30d62 0x1a4c37a8ab70a7a 0x3043df48218db2) (w 0x4843f187211687 0x299453d8297173f 0x20841a88a79050e 0x23742fc822913ca))) (q (q (w 0x3cc34884bb0012 0x1ebe2c183230f5e 0x242a410c1231615 0x1ebc4108b0b8646) (w 0x2a623d7c5830666 0xdaa410c37506de 0x2a64114856f13ca 0x11d4312832b11b2)) (q (w 0x1b6434986f50de6 0x14f41b5456f9042 0x27ec2fc822913ca 0x1a4c19588d9156e) (w 0x22740df8bde8de7 0x15bc379837506de 0x248a2b7c7af0b06 0x1bcc1b788218646)))) (q (q (q (w 0x15be35987af0ade 0x160c379c6b116a9 0x159c4f2802a8f5f 0xc8c46e89450452) (w 0x2d563498ab713f6 0x22f44de811d1735 0x1c04143859b0c72 0xe9c46e894514f2)) (q (w 0x2d5453cc6d90646 0x160c07987af0bf2 0x1a4c0fa47af8ade 0x22740d98be683eb) (w 0x24bc2cd81f51176 0x15bc2c1832b0db2 0xcac4104b558f5e 0x1ebe3d78b551737))) (q (q (w 0x48c16e89cf0629 0x1ebe35987ae96ab 0x27ec1a886f914f1 0x12ec34884d50a92) (w 0x1cec50a8a410d26 0x226c07681b302a6 0x166c45c811d03ea 0x2e3c48b86d90d66)) (q (w 0x160c199856f0f5e 0x15be191894883eb 0x160e19a888d0246 0x18a23d7c6ad14d1) (w 0x1e343cd81551722 0xb743e886650e72 0xccc191891b1292 0x3cc34886070c12)))))) (q (q (q (q (q (w 0x181e19a888d0976 0x24cc30386b10add 0x7d60fa85830656 0x5522b7c61f0451) (w 0x76445c45838f1e 0x182614682148c0f 0x19965bb856f1449 0xaf4534c62d0c91)) (q (w 0x1b6c36e88371766 0xf4c49d81e51206 0x1a6c30b85d10ba6 0x14f441b41e58b8e) (w 0x28944fd847514f3 0x2d9c4f28639050e 0x1a6c48185f90452 0x7d400089a9171f))) (q (q (w 0xf8c1b988149723 0x17442e9803b1276 0x24ee2e3869b0c2e 0x44d486bb1721) (w 0x1aec5c74b9183ea 0xbc40f289a8971f 0x7d4448833112fe 0x17440e285d683cb)) (q (w 0x15bc32141c58d36 0x15be167862b16ee 0x104444883311275 0x79417881f5099a) (w 0x22420f2c1f51352 0x84c2eb4bc38652 0x2f0c49b4be787b6 0xf8a0f2c1f503ca)))) (q (q (q (w 0x2fc61098bc3902a 0x21b45f9c49b0b69 0x14f42318a249803 0x279431c8387050e) (w 0x1a6c2fc822916ce 0x1b9443b888b0d76 0xbcc250864a870f 0x174436d82bd07a6)) (q (w 0x18bc52a42f38ba6 0x75c15e4463850e 0x306e34d8aaa94ab 0xbca60ec1f703fa) (w 0x1a6c63481d70cf2 0xbce60e81d78c2e 0xaf42314c2f9276 0x31061b18c1d187f))) (q (q (w 0x2c84143863916cd 0xcc46208c2e96cf 0x28d2617c2f1099a 0x31a41b18287057a) (w 0x1b6447c8a358c2e 0xe1e1c38c2f1883 0x174c2e88bf11251 0x1a6c2e3861703ae)) (q (w 0x30be1c384cd183a 0xd8c1b788d9187d 0x21da617c387185e 0x23e40eb4c3f8662) (w 0x30bc4bc893106de 0xdbc5f84387870e 0x185c49d85d30ba2 0x24ee480869b0b8e))))) (q (q (q (q (w 0x185c1068bc30ba1 0x2aae34d85c71556 0xcc44454bc3899a 0x104449d8bc317e3) (w 0x30fc2314bc3899a 0x24ec5e18bf105aa 0x2e4426683870822 0x240c0eb41e583ca)) (q (w 0x220a1c3c1f512fe 0x75a231c87703ae 0x230a5c8c91111aa 0xcc45c84bc383ae) (w 0xe1c00085fd08c6 0x74c467446383ca 0x1f8418a8a7b025a 0xbf43c68795138e))) (q (q (w 0xc844a6821f05ba 0x3d444886ad0976 0xd440f28a230d22 0xdbc49b83751162) (w 0x21c20e9c1f508c6 0xfcc54247358e6a 0x154438388490ef6 0x1f443f084d50abe)) (q (w 0xbf43c687951386 0x1cd416e80f51886 0x4dc37284bb1436 0x118c1ba83510d5a) (w 0x74c00085fd0d12 0x1d2443d43f383ca 0x17f4231836f07e6 0x74e0f281d30002)))) (q (q (q (w 0x1ab41908b231299 0x1a4407a83ed0976 0xdd41b788b1126e 0x74c0f285b906a2) (w 0x21f9c1f51122 0x7940e983f30bf6 0x79608e88ce83a7 0xfce18f88351299)) (q (w 0x26a44818b67070d 0x2fd4588446383ea 0x2ada2a8c6910d5a 0x47446787830d36) (w 0x2d522a8c0f30aa2 0x2af418a455f843e 0x1d42327c6530c9e 0x1a6c47d470786f6))) (q (q (w 0x1ab42af47358246 0x29945cf8a7a8abf 0x30823a4c6910976 0xd8c48182bd095e) (w 0xa1c14b87491342 0x2a6445889371206 0x25ac1a8836f06ea 0x25fc1c381d3135a)) (q (w 0xd441f9477b83ea 0x7d41b7893703a6 0x118c356877b123e 0xa8a1c3c1f5070e) (w 0x24fa151c78b05c2 0x31021f9c8dd03ae 0x97c36b44638ade 0x30742fe84628ef7)))))))) (q (q (q (q (q (q (q (w 0x4c3f744638002 0x2d923c5c017001a 0x183437c47d18362 0xfca306c7550c52) (w 0xc9c46a43f3863e 0x23ee3c782f8906b 0x1be43c689c3099d 0x29943e6892e899f)) (q (w 0x133c4848929113a 0xa1c34484bb0246 0xd441b783751532 0x242c3198c3c94cb) (w 0x2a141608a36950b 0xd8c231828714ca 0x29960e983870b72 0x2364267831f11b9))) (q (q (w 0xd441b78a6511aa 0xe1c0e984630b72 0x106420b8a0a870f 0x105e09180011376) (w 0x1066321862f050d 0x27b416a84639556 0x26ee37288d91262 0xb544a3861708c5)) (q (w 0xc9c48f4463863e 0xa5c3a489a09417 0xdd4143859b1162 0x4742a888cf06a2) (w 0x1a45c789a904e6 0x240c4b589ad0976 0x25322a8c93701e6 0x154448f831f0e6a)))) (q (q (q (w 0x9ca2a8c6d9126e 0x48c5c789a90e0e 0x154403481490976 0x154418d894d1416) (w 0x7d61c381d303ea 0x26ec07986a9082d 0x7d4000893b0bf6 0x74c26683870822)) (q (w 0x24ec2fd830d08c6 0x7d400083870822 0x449d8327099a 0x13341c3841103ea) (w 0x7d62508a6883a7 0xb94139c63114f1 0x289437a861f0c3a 0x192a1c3c6d91206))) (q (q (w 0xa242e944178512 0xc9429744638c1e 0x7ba192c6b90d9a 0x19e438885d3102a) (w 0x7be30b869318d2 0x15463ec89c3136d 0x1e8a35cc2971145 0x1cec55a47078dba)) (q (w 0x16842d4878a8e6b 0x1bc433c860e8e93 0x205602d81568f47 0x171249dc5a10691) (w 0x1c1c23946258c4a 0x18e411a47078dea 0x18e604b8478846b 0x2ada4ddc20105f5))))) (q (q (q (q (w 0x41407d4a0b8d26 0x29963588b1281f7 0x2f9a534c68b17b5 0x1a2c1544a798d46) (w 0x2a163618ba28553 0x2dfa1bcc3bb06f1 0xedc38443bb8982 0x1bde34886f6876f)) (q (w 0x311a384c5fd0761 0x1abc6254aab8d16 0x2af635484f0956f 0xe7a098c6af0261) (w 0x149c1b2426984d2 0xe7e2cd872886cb 0x2472394c6911081 0x1a3c3a148418d5a))) (q (q (w 0xee61dc8a188e87 0x285a327c6af0c9d 0x3ac2a9491d8446 0x1fae35887ea8aa7) (w 0x247250bc379161d 0x1a3450b491d8d5e 0x28660348a6e942f 0x223a587caf51289)) (q (w 0x1922589c5a90b42 0x1902591c4a10c6a 0x19f418c4b558596 0x2ee42f34b658ce2) (w 0x2e3e391873896ff 0x10c25c8c20305fd 0x19845604b9f8092 0x1d8609186b10ec2)))) (q (q (q (w 0xdec5f682ad0b0d 0x1ec0b242ad8db2 0x171c31b8be880f7 0x21e4076889a86f7) (w 0x18de2548a588b0f 0x163414e80170675 0x17f44cd433b8b2e 0x18cc3204ba3922e)) (q (w 0xab463484af0516 0x183a145c6170db2 0x2ee62e38c0f051a 0x2cd25edc5970691) (w 0x2cd60fc81fd0c56 0x4c00b800d0789 0x2fa6031886c97cf 0x54a4ebc9d702a5))) (q (q (w 0x1b6c37849bf937e 0x15ac2be801a8de3 0x2fd61c989e497e3 0x1392617cb6713f5) (w 0x2a361f08a8d006e 0x217261ec2db0631 0x28ba621c5670aee 0x15f441b4c458b8e)) (q (w 0x1edc39e4c4b8ad6 0x15ac2be869e8f6f 0x317e31189e098bb 0x13ca630c0ff12d9) (w 0x1ac40978315008a 0x4c00b83be808b 0xf861f083dd08ae 0x13aa40ac1211029)))))) (q (q (q (q (q (w 0x48c56a4c6587a2 0x1846261861095ab 0x11cc36e861f0ef5 0x1a6c607477b8dea) (w 0x319e2638a72981f 0x1e8a635cb231895 0x31ac30b81d706e6 0xd8c15e82870d3a)) (q (w 0x2d623d1c90303ae 0x2974083896d00ee 0xf5c24289e50cea 0x131c0094b5981fa) (w 0x2784271896d0c46 0x3f45ac8c4b1866 0x2972311cb2107ae 0x1a7430b83d70136))) (q (q (w 0x240c34e86228137 0x15ac26384e28c47 0x312c62f49e18d3a 0x20e25acc5a90f06) (w 0x2e3c0a94c33843e 0x317e09182dd043e 0x247c38e862312fd 0x233c4d4812d0662)) (q (w 0x188e190894d16b2 0x194426d835705f9 0x258427a83850706 0x1cec39c8a411386) (w 0x47407582dd0a6e 0xe1c1c9803489b7 0x8121c3c9030d7e 0xd0417c81870046)))) (q (q (q (w 0x136c1c48263067a 0x271c61c83150542 0x1cec39c87451482 0x48c16e8c5f02a6) (w 0x3ac0df8387129a 0x1d5c3d586231122 0x22c442488471096 0x1a7437284fb0e0a)) (q (w 0x8e51689a9135a 0x8c0c3cb670cc9 0x312a011c9030d3a 0x27ac5e1420582be) (w 0xaa418a83510bc2 0x17ec52089c71386 0x54c4ff873b0e72 0x1a2c35480eb037e))) (q (q (w 0x98e1858ad505ba 0xe260a9878f0551 0x2d8c30b815f18b9 0xb5427d82630c47) (w 0x1141c282268ccb 0x258441c835706a6 0x1ce41c489c71386 0x22b40da853701d6)) (q (w 0x2b5416e89a51196 0x199444d40458616 0x11627d804504c6 0x22544a98c271731) (w 0x1aa413185fd043e 0x13ec0228c4105ba 0x13cc2f08a68808b 0x29044e188391052))))) (q (q (q (q (w 0x1d1c44742278f1a 0x384273856b0dde 0x18cc01a86750552 0xd441b982870452) (w 0x2f5434e82d50b72 0x1b2a131c88b044e 0x21e42fe821f167a 0x222c439812d04c6)) (q (w 0x307434586a9008a 0x6fc05d838884c7 0x188a332c12301d6 0x254a311c4fb05aa) (w 0xb742fe821f15b6 0x1d5c311889a8eaf 0x1b640918665115a 0x27ea311c4fb0d52))) (q (q (w 0x188c58947ab8ad6 0x2442131cbd504c6 0x13cc10f83ed0136 0x1b2c41389c31072) (w 0x188e096868b0d52 0x384311809b1201 0x89c19881f30552 0x210446141f3825a)) (q (w 0x2ec15480e10136 0x1b2c41888270e42 0xcc445c85fd043e 0x1a2c35486d903e6) (w 0x168400d40bb9882 0x188e2d48bd503e7 0xaa4070809b0e91 0x1c845ea85b906a2)))) (q (q (q (w 0x1a2c2fe86cb1062 0x1b2c41388410d52 0x1a2c35485fd043e 0x2f5419886231276) (w 0x235205dc0bb0b52 0x236c22b4847987e 0x2ee05d82629093 0x98e1a880e10711)) (q (w 0x1afc43e80eb113d 0xe261a8803505fa 0x286c46dc553113d 0x258611f868b063e) (w 0xfcc50dca37050d 0xfce4b082d50bf6 0x7e446e8b0118c5 0x2b5443e496183f6))) (q (q (w 0x18cc1c482e513b2 0x1c841b982870452 0xe2641389c31062 0x1b3c35f88db10f9) (w 0x28942b5861f0452 0x13bc365838913f6 0x13ec34586a90d3a 0x1afc5fa8bf08713)) (q (w 0xe242fe890b1402 0x16b40e986e507e6 0xe26277896109f6 0xfce36780350f55) (w 0xe244b488bd0d7e 0x16b434e84ef12c2 0x1bbc60b85b48713 0x20bc3fe8b630a92))))))) (q (q (q (q (q (q (w 0x1d1c2d547ab8d96 0x2d8c377c56b0dde 0x18cc3d547478c66 0x31a41b18287057a) (w 0x6d4198890b0bfa 0xef419088bd113e 0x1a2c35486d90712 0xe4c1f947ab89f6)) (q (w 0x1eac4a388f90d7e 0x2ec2d6869d09de 0xd435f8aec87e7 0x4445ce47ab8732) (w 0x3400b83210786 0x27ec2b5802b0026 0x13ec5ea869d0f56 0x319c22b48db8b52))) (q (q (w 0x236c0fd81fd11ba 0xbc434e83f30b52 0x102a05dc0bb17aa 0x2cd40c343f38912) (w 0x1a7401180bb11b7 0x1c743d1897e8047 0xce205dc2f1123e 0x194417e471d85e2)) (q (w 0x29044e184f513b2 0x1e8e0a9873b0e72 0x2ee239ac73510d9 0x7343bd4a018c2e) (w 0x30ca3bdc69d0b02 0x136c5114a37825a 0x2dbc27d88b1135a 0x1a741c3894d09de)))) (q (q (q (w 0x233c09680bb047e 0x25344d4884b16b2 0x1b941c381870e0a 0x1e7a05dc9030d3a) (w 0x61e0968c39083e 0xe1e07581bf18bd 0x222c439812d044d 0x251a022c0450552)) (q (w 0x13ac07080450712 0xb9432486750856 0x8a431980350dde 0x16b434e84ef050e) (w 0x1d1a022c37306a2 0xb0414385ad09de 0x1b646348c1d06c6 0xd8c15e8044844f))) (q (q (w 0x1b3c35f8338808b 0x28942b5861f0452 0xbc434e804513f6 0x30742d684ef0a6a) (w 0xaf43a34045844e 0x13bc1b182e5850e 0x5841d943898b5a 0x586512861f0452)) (q (w 0x13cc51b83ed1221 0x25e220fc9c3025a 0x230a215c8690936 0x289a367c8510936) (w 0x1b3c20f885b0936 0xb6442785b50856 0xe244fd854902c2 0x13ec34e81d30642))))) (q (q (q (q (w 0x1b2c41787fd104e 0x1a2c35485211202 0x22dc20f83bc82c3 0x1b2c413816111f2) (w 0x89c02285211202 0x1a7446d868b0d52 0x58610f8840808b 0x1eac2d087490692)) (q (w 0x1b2c41385b90b52 0x2f5434586a91202 0xe1c44742278c46 0x1eac2d083490d3e) (w 0x89c29085b90b52 0x2f5435484fb0c46 0x89e2d48bd51092 0x1a7c1c3c665111d))) (q (q (w 0x16a436c87ab0b42 0x31741c3802a8713 0xe244fd831f0ad6 0x13ec36c869d0662) (w 0x30fa1c3c5a917aa 0x131c53988dd0cca 0x7ec0fe889908ae 0x2f542d48227070e)) (q (w 0x236c27d86d90d3a 0x8c34e80bb008a 0x4b45928a688047 0x2ee0918756808b) (w 0xdbc1b188d905c9 0x1b6463484ef0b5a 0xb9651b8826844f 0x2552113c023044d)))) (q (q (q (w 0x20c441387a11386 0xdaa1c3c6a90d96 0x16e42d4836f0b42 0x3064365438997aa) (w 0x48c54f43bd8c9e 0x89c0118388883f 0x21b4032897e8047 0xdcc1148034844f)) (q (w 0x115c26386828713 0x16aa215c1fb03fa 0x10ac1c489fb0ad6 0x2f5435986d90d3a) (w 0x258426d88768857 0x13bc47e88b71132 0xe24312822889b7 0x136c46c45ab8d66))) (q (q (w 0x2fd44f289bd0b56 0x1c1442583350856 0x13bc37288db09f6 0x1acc36385ad0d3a) (w 0x1acc554442b8046 0x4b4091887289b7 0x189619989088c47 0x1e8c0a9865715c5)) (q (w 0x19961c485b88c9f 0x1acc2d485a108ae 0x10ae215802317aa 0x562367c7b702b1) (w 0x20e4575470591f6 0x1d2655784208e8f 0x2fb40c286db07c1 0xc5432f8b7e8f47)))))) (q (q (q (q (q (w 0x13842ea47ab9582 0x185c6348bd7060a 0xc1636c869d16c6 0x13863b086630f55) (w 0x8e01183050855 0x2fac31885a90ddd 0x2894336856b075a 0x185c34e8bd516c6)) (q (w 0x1df2011c02309de 0xc161b18287057a 0x9021b1c1bd02ad 0xa1c38343b5876a) (w 0x1d6c16083b48857 0xb0630b86790dba 0x1e8a1dac0eb0551 0x15cc60e8bed0582))) (q (q (w 0x26dc32f87ae8583 0x1382377c6270dbb 0x14742b444e18246 0x87c1f684e08ad3) (w 0x1c1e28e889689c3 0x30e23adc0d50221 0x2b5c50c476195e6 0x1ede22b83c28f47)) (q (w 0x14ba424c8390e71 0x1382425ca5f066a 0xf943d844e18d62 0x1ce42fb89c71386) (w 0x1ac45dd8157042e 0x210441347b18246 0x24ac4a08aab043e 0x261c1c4836f0d7e)))) (q (q (q (w 0x180436c88db18d2 0x25cc34d88ed0d52 0x1382420c1d30046 0x261c44284e18bfe) (w 0x25cc277884b066a 0x13bc192894103a6 0x244c420898b0d36 0x28ca192c1d30046)) (q (w 0x1b944f782d50db2 0x8c420c69b11da 0x2104192484b83a6 0x310a192c02303a6) (w 0xc94420cb630b2e 0x2102192c02303a6 0x2172427c1d30046 0x192c2518c430de2))) (q (q (w 0x1a6c30b82d5048e 0x1bc60918b24848f 0x75c30786730069 0x27bc2fc8b21055a) (w 0xc9434d88ed0dca 0x213c425802303a6 0xab60f383648047 0x1dea192c5a91275)) (q (w 0xdbc307436586ea 0x2fb4181867906e6 0x6fc2ed45f98c2e 0xf5c29084e28c1f) (w 0x212e02f89a68ef7 0x2b7a074c05f01d1 0xf5c618484f80be 0x236e0948a7e912f))))) (q (q (q (q (w 0x108420d8021079d 0x24ee1f686f091f7 0xdf607780e306f9 0x1eba4aac3d70861) (w 0x178427947af8c4e 0x24a24b0c9c31072 0xc624d3c9310bf6 0x27be340867304a6)) (q (w 0x2a9a0a0c1410789 0x3ac5a14a2787da 0x10dc025842c9467 0x297e42f86f0946f) (w 0x32539c0eb13fd 0x29f253fc4a1094e 0x1d4c2f34a7d8986 0x2a9e0d981568ea7))) (q (q (w 0x16121c5c38b159d 0x65c23585bf0a82 0x9022c2c0cf0342 0x1b8454285ef1512) (w 0xb3c22886790dbe 0x26722dfc3930c56 0x1a5c5354a898b26 0xc8c17a89ac94d7)) (q (w 0xe2463442f59292 0x23f433282f4955f 0x2a244a489930d8a 0x283c36542f59326) (w 0x2a263168b4e941f 0x54a533ca6709a9 0x8644cf4acf81e6 0x2f8432f84f0933f)))) (q (q (q (w 0x267c3cb831495af 0x2b7e16e80e301de 0x8da369c6690da5 0x17be2f885ef00aa) (w 0x19c633886771651 0x158417e87910dd9 0x19de1ad868f01ea 0x1a3407a8a471699)) (q (w 0x80c1e58a488f23 0x292608d89fe948f 0x2b8e0fd81fd0d05 0x11ca575c0550631) (w 0x154a1b9c61f06e6 0x1a6c2fc45538d16 0xb0430fc8410ae6 0x24b2123c61f048e))) (q (q (w 0xb060e980f30636 0x26442a4869b185d 0x23c432a86a709aa 0x187e50a869103a6) (w 0x264434d8a0103ad 0x1b2c55585fd12ea 0x1cec39f882f0c3e 0x24b4348891511e2)) (q (w 0xb64610461f83a6 0x219403489750962 0xc6c30f815900c6 0x221c1608323132e) (w 0x91c0e9831f122a 0x6cc2cd88c68583 0x221c2bd88a90963 0x185c160824703a6))))))))) (q (q (q (q (q (q (q (q (w 0x20b45b884d4848f 0x1a243b38769142a 0x91e2c982468583 0x26ca2bdc31b1531) (w 0xc84123461f80c6 0x28066138a74848f 0x27ca576c4a906d5 0x1a2c49549f38cce)) (q (w 0xd6c1da4af38d12 0x2c061f988a0876b 0x760ab801d02a5 0x33e25982d3019d) (w 0x24da169c1e90199 0x1540934b13866a 0x15c427140559142 0x2c96350878b07c2))) (q (q (w 0x28f24ddc3591375 0x250251ec6a5021a 0x51a59ec94303a6 0x77c4534b4f81aa) (w 0xb743b04b5990c6 0x158425d8ac68ec3 0x168c2ce836a96cf 0x2dfe011892c96e3)) (q (w 0x1a542eb8bcb0e21 0x2ee634a80d6973b 0xf8a578c69515e1 0x11c40058af11552) (w 0x1a540fb85d70ba6 0x174e48186b303fa 0x185c6074aa990ee 0x131434e8ae295e3)))) (q (q (q (w 0x4ec5fe4ae38db2 0x4ee28584c50d8a 0x2b8a20dc3e90835 0x28bc47446c58d7a) (w 0x2f0e0fe81f70bf6 0x115a3edc6890fb5 0x2cfa5e5c59d0b46 0x2cfe0fe81f70d36)) (q (w 0x7dc2fd87dd11d1 0x8941f885e897eb 0x12fc26a4bfd8d5e 0x12f457288a2981f) (w 0x2b9647e88e30cbe 0x155447b87a906b9 0xa0c5728a7b09aa 0x238c15482ff067a))) (q (q (w 0x20c439082dd11fa 0x209c5298829142a 0xa0e35786910d96 0x22644698703120d) (w 0x11645fa828301ea 0x5400587f71796 0x165447a85d30022 0x4400a87f7116e)) (q (w 0x235219ec8770016 0x1ea655b835d8662 0x21da19ec877067a 0x17f43654ae5866a) (w 0x30fc3eb8aa9182f 0x1a4419e89c7104e 0x2c00880150d5e 0x167c2d28456867b))))) (q (q (q (q (w 0x7f40fb8a2e9553 0xf8457085d89833 0x1a842cf85a51552 0x142c26281fd03ee) (w 0x1fdc19e87f110ee 0x22dc008800b002a 0x3ec61a8018867b 0x44005801501c2)) (q (w 0x2adc180870881f7 0xcc40b287d700b2 0xdfc38188f50a3a 0x44005801504de) (w 0x1e840e882f104ee 0x20c439080fb0eda 0x241c3578bc30d96 0x9be43b82dd099a))) (q (q (w 0x1641e38b410fdd 0x15d40b284e5112e 0x4400580150a3a 0xc0638188f484ef) (w 0x1f1c07d826f04ee 0x1b2c418882f0e42 0x1abc0118bc3120e 0x21dc45b81d105ba)) (q (w 0x3ee43b85d3099a 0x9be43b868b0ba5 0x87c56d40fb81f6 0x25b43eb8bc30d96) (w 0x2c00a83350662 0x9de35788770022 0xb7413780fb0226 0x17f442340fb867a)))) (q (q (q (w 0x23b42e9826f8002 0x3ee43b833d01f6 0xb74478812d04ed 0x4400a800b0fe2) (w 0x164c18042778d16 0x9dc35e8ae3120e 0x4400a800b0fe2 0x2c572896d01f6)) (q (w 0x2f2a13bc011002a 0x9bc3fb81f70fba 0x2c572896d04ee 0x241a180c011002a) (w 0x23dc22188d30dd2 0x3dc49e889906f2 0x23d422c828301ea 0x4ac0d385931796))) (q (q (w 0x1b2c41488fd11c6 0x1abc34587ef0bf6 0xa0e0058011002a 0xa0c18a821f06b9) (w 0x1fdc07d82dd10ee 0x20c43d0827704de 0xc043f785fb0d96 0x2c572896d0d16)) (q (w 0x1ea43578011002a 0x1b2c41887a110ee 0x1a2c18087ef0bf6 0x540058ae512da) (w 0x2c7a07dc6af0022 0x3ec19f42778ae2 0x21dc008800b002a 0x3ec19488d881f7)))))) (q (q (q (q (q (w 0x9bc47840fb90ee 0x1f7460c8bcb11da 0x21dc19a896d03ee 0x23a40058011002a) (w 0xb6425683a084df 0x19c3fb88231796 0x11f432f8421157a 0x1f1c2f485e70c4e)) (q (w 0x209c41789c314a6 0x1a2c13783e9182e 0x1ffc353821f0bfa 0xc844b687d71036) (w 0x3ec19a83310652 0x21dc008800b002a 0x7f40fb8af881f7 0xa0e55c88e684df))) (q (q (w 0x28f2180c91d1461 0x159422b433d8aea 0x3c438a433f8ae2 0x1a40cf435d81ca) (w 0x108628284e28743 0x26d223ec6a509c5 0x26d22cfc1d30d1a 0x1a9460545a58046)) (q (w 0x112e25a844a8ba7 0x224a374cc471105 0x1aa401186e90d0e 0x171c60485f48dd3) (w 0x1ea608d8a9e8beb 0x1be2083c10709d1 0x1e42141c4bb0506 0x101c544479186b6)))) (q (q (q (w 0x206e10f8ad88faf 0x10923d1c2dd0f45 0x5cc61b484787ae 0x211e4238a5c912f) (w 0x1ac410f83ed0f55 0x8945c781568f57 0x1a45d448e380ba 0x15fc2b6800c91fb)) (q (w 0x28f60348a0e927b 0x2f32544c4690c8d 0x15c446b4aa98d4a 0x3ac1ad82f891af) (w 0x6062a081809573 0x267a2a0c4c91551 0x1acc57a4aa986aa 0x41e1ec8106957b))) (q (q (w 0x1d0a1ecc56d09cd 0x19da3a1c65d0cc6 0x19de3a187910cb6 0x16c0348465076d) (w 0x5640c584d301a6 0x1c7c3f0815301d2 0xf02069c0ed0e7e 0x24d206cc03701b2)) (q (w 0x12a45fb40e98c42 0x111422785888c43 0xb7c1fd800c889f 0xfee294833685bf) (w 0x2da49ac10302c9 0x1b1c58940b7856a 0x2994261834a95b7 0x1a4487434b85c6))))) (q (q (q (q (w 0x1acc46c83888987 0x243e4f689390b8a 0xb22570c593125d 0x1c08842c9895a) (w 0xae41d88b9a95c7 0x128c57643b18766 0x2bb62bc836a95cb 0xe041cc8c4d1175)) (q (w 0x2d06033870895f3 0xeca577c6b315dd 0x2bb42e04ba984f6 0x149425785970b1a) (w 0x10242de864895db 0x1384498862b059e 0x23640f18aed1252 0xccc4848b9b125a))) (q (q (w 0x102649b833510f6 0x12cc42c8849153d 0x18cc5d445bd8246 0x2be442c870105b2) (w 0x1fb439c87a1153e 0x48c46c8c151072 0x24ac10f892f0d66 0x24c4270892904c2)) (q (w 0x2e6c496840911be 0xccc484833510f6 0x3a45484849926e 0x36c324836b0c66) (w 0x236437086df057a 0x77c39c8b4a95db 0x16f457688491072 0x24c4270821f1252)))) (q (q (q (w 0x48c204892f11be 0xcd45cd890910f6 0x102649b892d0666 0x1b342ff85131251) (w 0x2e6433086950bca 0x189c31589310d5e 0xe044e38a530e02 0x18c54f8bbb0e72)) (q (w 0x77c45d88590236 0x24bc35981b1039a 0x16f649b84091772 0x18ac49885ff0761) (w 0x1da4380863304f6 0x2d745dd873d0702 0x2ee449781b900d2 0x10242d388bb0236))) (q (q (w 0x16f446c89370d66 0xec406e89288763 0x2dc21d8c9370812 0x236431582cf15f6) (w 0xfc401487148b7b 0x1dfc2f38777171a 0x93433082e304fa 0x1da43e2831511fa)) (q (w 0xe0c1c289c714a6 0x17fc5dd87390e7a 0x2cc4494806916ba 0x87c35783b10cd2) (w 0x24c449989250236 0x169c45d81b90b7a 0x24dc2048bb9125e 0x24dc31289371736))))))) (q (q (q (q (q (q (w 0x1026589887a8763 0x8745c743b18762 0x19543318acd023e 0x2bb619b89369093) (w 0x1cac25f88491781 0x1cf450a87691562 0x12040ac83cb0e76 0x24ac03484c30bfe)) (q (w 0x2bb428985091252 0x6fc2de8931043e 0xcd45cd890910f6 0x24945dc892f0666) (w 0xec444e8937121e 0x24dc50c88209093 0x1d043128849125a 0x243c54c8b070fc6))) (q (q (w 0x24b41d8889d126e 0x1024494892b1092 0x2d9c0918b9a8813 0x24bc43d8481037e) (w 0x1a3420485250a56 0x227449b890f1256 0x1026424892d0762 0x18ac3d8838115dd)) (q (w 0x242403484e11262 0x212449683331736 0x24bc0df84cd13ea 0x21ec1d8889d0a36) (w 0x2bb449b840915b6 0x286455989e28763 0x16fe36185be8813 0x17f4498862591b2)))) (q (q (q (w 0x1c023d8c3b10002 0xdac410c3970dbe 0x316c5d6862b046e 0x6b435d82cf00aa) (w 0x24a449885c70f62 0x236400086010bfa 0x2fda3d8c23f0762 0x2dc44964849894e)) (q (w 0x2c14124490f8f62 0x243c4f1c8490572 0x17f436588310eda 0x1a242de8931043e) (w 0x248c35587b1125a 0x2d0442c490f8762 0xae416782d91262 0x71a4fac3b111b2))) (q (q (w 0x71e1d8846b0e06 0x1dd447b83410a75 0x1d7448e827d0e26 0x1cac384824b0eaa) (w 0x24cc49283cb082a 0x20c43b687a1105e 0x1aac365882714a6 0xfa410f86890c02)) (q (w 0x1e94068870e8683 0xd044b184d70f9e 0x196432f83e90622 0xef42f48bfd0cc2) (w 0x18ac498821f0bca 0x249430c86470c4e 0x20c43b687a11266 0x209c5298829142a))))) (q (q (q (q (w 0x1a2430086ab0d96 0x24b457081c708b2 0x20c43b689f50f62 0x1a2430086ab0d96) (w 0x248c48789290762 0xc843d8892d16e2 0xde45f085b481a3 0x1f6c2a4805b0cbe)) (q (w 0x15ec239889d141e 0x24e401a861d11a6 0x11640dc8b730e06 0x169c5b8892f1176) (w 0x1af446c89330b26 0x1d042fe87b1125a 0x294c4148a151062 0x305c41787fd104e))) (q (q (w 0x1a9c068887b0d12 0xce449883930762 0xec4363823f01a2 0xd63d8892d0b7a) (w 0x295202dc3930671 0x37a068c2c7050e 0x1b043eb40df85de 0xbbe30c8206838f)) (q (w 0x124c05b434187c2 0x24b4000892a816f 0x28ba20ac5110a3a 0x1542054473841a) (w 0x14ee4d384939142 0xfbe1f883e907dd 0x2f722bdc61b040d 0x20c5fd40418082)))) (q (q (q (w 0x17a616c8c048b7b 0x5362778b7f0299 0x1cae26480ff1611 0x1d5603c83ff12a9) (w 0x1c0c49c8bd516e1 0xdaa3aec3b115c2 0x3c57147758ae2 0x1f5e0e18bbe8f63)) (q (w 0x2e0a3edc3dd1705 0x2b406548f78d42 0xa6413d8aa2815b 0x15943ba4299858a) (w 0x139e29184e6858b 0x6ba23dc47b15ad 0xbac0b98319009a 0x1a840478478809b))) (q (q (w 0x3ac454408f8c32 0x19223bac92d110e 0x85c241824d0572 0x154093862b0816) (w 0x24c23c440b9142 0x11841db409387be 0x3032230c4d709aa 0x74c443490f8d46)) (q (w 0x74c48a491d910a 0xf842e849259226 0x258e25d879092ab 0x24b220ac415126d) (w 0x269e49589370002 0x265a4aac6a112a9 0x11e24fac98b03a6 0x15b43d8406b80d6)))))) (q (q (q (q (q (w 0x13a626384e909c6 0x28662b285710035 0x15ee35083d70af5 0x29561e083bf0865) (w 0x2bc2551c0eb1635 0x81e30b820712ae 0x23624abc0fb0619 0x20d64ed8c4d106a)) (q (w 0x17ec36588310f42 0x1aac59a88f91567 0x20d256bc11b0d12 0x2fd45e548358236) (w 0x20d44e388270d96 0x2b5c3f78b8111f2 0x541c0868912ae 0x22dc0fe80110016))) (q (q (w 0xe4c46e86ab0732 0x46c3558ab283fb 0x23a4559c687061a 0x1b163628c19120e) (w 0x2ace0118ab3120d 0x23c45598c190fdd 0x4400580150d8a 0x22dc1c08a2912ae)) (q (w 0xe4c11488dd0732 0x3ec4e788348d8b 0x23c40968b3511f2 0x22dc1c086c503fa) (w 0x8a446e86ab0732 0x17ec18641fd8726 0x20d63508c288d8b 0x22de2b28571106d)))) (q (q (q (w 0x3622cfc6890b3d 0x1ac430840d983ee 0x1dee350877a8c23 0x10524abc6951505) (w 0x1ac405d441587f6 0x28a63538c168177 0x289a4ddc68f1375 0x1abc3ab4a278bfe)) (q (w 0x11ee356847a8eaf 0xd2a47ec5ff11f9 0x77c14c434b8d62 0x20ce4b288328533) (w 0x29ca1dec6af0779 0x48c3a349658d16 0x29ce02a8b008e8f 0x1eaa541c68913fd))) (q (q (w 0x1abc02047ab8bfe 0x1c965a987248083 0x2d9a523c0f7148d 0x47c4714ab381da) (w 0x26042fd89aa91c7 0x224c079893895af 0x67c4a884f695b7 0x1f9c39d84bb0d52)) (q (w 0x45e62d811695c3 0x29541fe858d002d 0x22422084a51012 0x171c3ee81170a4e) (w 0x9440934117987e 0x12bc08b825196fa 0x9462578250822f 0x85c0158a9306d5))))) (q (q (q (q (w 0x49c62d858d07ca 0xc9c2e382311142 0x45e12887dd022e 0x1f72118c61b1675) (w 0x2842035c61900d6 0x5dc1c5425185a2 0xbba0bbc6e304f6 0xf0445042ef87a6)) (q (w 0x5c009800d0717 0x2cd42e38c5b0883 0x17c415585ee894b 0xbbc333862b0c8a) (w 0x171c25784a50c32 0x186420e4117822e 0x45c3618c590882 0x45e59a85c7095e))) (q (q (w 0x7c2155c7430f21 0x45a0f8c1e70a7a 0x6c456341178b1a 0x133c1a886eb0766) (w 0x8a41938481113a 0x226c16a864b0c36 0x12ec363859f1132 0x10760918149095e)) (q (w 0x10742b080ed11dd 0x107609180010bfa 0x95e3ee82571091 0x24842c68597068a) (w 0x408b89ab0bfa 0x36c447444183a6 0x2b84375871a8903 0xc9c1b584cf01e6)))) (q (q (q (w 0x340098123077e 0x36c22b802b002e 0x163425d86c70b3e 0x120422084af1092) (w 0xae16a858d1092 0x1164252c5970035 0x246c07880e50772 0x22e40db8746899f)) (q (w 0xb4416c826910ae 0x24241b683b3058e 0xc3c18a838105ba 0x23542f084cf139e) (w 0x1b2134c1e30246 0x22e401e8727036e 0xf342cd80a50f76 0x15741e380210862))) (q (q (w 0x29bc26a84d700b2 0x1b1c2cf84ef157e 0x110408b84af0822 0x1f9c50a87ed0e82) (w 0x48c35484bb09ee 0x8940538a168043 0x59c2f581b70352 0x1d42e1862710ae)) (q (w 0x15e42e8864105b2 0x11641e986191092 0x166c2cb88b90036 0x1a8c48d84af0822) (w 0x1b607980e51212 0x203401080e101e2 0x1f9c3f4874f142a 0x107413484f70fda)))))))) (q (q (q (q (q (q (q (w 0x163400084bb0d52 0x110408b89190246 0x9c070806c8043 0xd0c5d284d51136) (w 0x1fa43a78a15101a 0x1aa427b87ed0fce 0x163425d86c70b3e 0x153c08b89190246)) (q (w 0x1f62013c4410042 0x246c0788a1712c2 0x10ec21e88790246 0x177c1fa834b11de) (w 0x153c36880270bc2 0x21e448c81230042 0x1b1c2cf802b1216 0x110408b84110002))) (q (q (w 0x187c43440218012 0x1fb4424874105b2 0x165c47088cb0692 0x222c4a381230b36) (w 0x45c00080210bfa 0x187c48c40218b1a 0x22b404b8869063e 0x28542db834308f2)) (q (w 0x1fb43f382cb0e82 0xf4c30c88e10c82 0x165c4658349023a 0x163425784ef0b36) (w 0x45c44581170882 0x1f7400d40278042 0x2cec31882cd0512 0xae257861b1516)))) (q (q (q (w 0x10c417582550f4d 0x2941df8241028e 0xa7422b8017001a 0x12bc12b85970b36) (w 0x1b63e685fd0056 0xb2c2db831b00d5 0x6c1e986190c82 0xac2cb81fd00da)) (q (w 0x163408b84af09de 0x401385fd0042 0xf4c30c8b548043 0x9c15684a4804f) (w 0x12bc00084ef0bfa 0x84293858d022e 0xac0138bda8057 0x45c2c680210a4e))) (q (q (w 0x2df2010c4af09de 0x1b144744027859e 0x1b616a8bf68057 0x24041a480758952) (w 0x17ec03a878a814f 0x16345398901014e 0x401084ef0b2e 0x2604300892080eb)) (q (w 0x3965b58248814f 0x3c6347835b13d1 0x45e36085c71439 0x1a6c30b8b5718d1) (w 0x73e07f81ce8353 0x9a609186b11821 0xa7609186b113a1 0x87c1f28b0d12f1))))) (q (q (q (q (w 0x270c18a88e7042e 0xb7435884bb138e 0x273c53242ad8246 0x1f6431484610486) (w 0x55402f82ad0f1a 0x12ec079829d162a 0x260434681230d62 0xcac494405f83a6)) (q (w 0x25fc488893f00be 0xc8c4bf424380ea 0x2642121c24300ea 0x8c490429d8046) (w 0x49c15885ee855b 0x26ac35d862b0b8e 0x1e52158c23f0bfa 0x2824564414f829e))) (q (q (w 0xccc49043438976 0x26ac1bd84928697 0x1044277834b09c2 0x224c2948bd68697) (w 0x24d21a5c6950696 0x35c4cc437b8106 0x1a5455e89810696 0x2b244ea83a08697)) (q (w 0xd2c53b43cd8976 0x1e8452989c48697 0x28a41fac831104e 0x107635385fd043e) (w 0x10ee263856510fd 0x10f632886530fd5 0x10f410f83271241 0x21ba21ec68b1272)))) (q (q (q (w 0x6fc4b244418386 0x33e04a80ce88c3 0xd2e1a580751369 0x29a252c1230ac5) (w 0xb6415880cd0966 0x2a7c437831b03be 0x55c02c83271242 0x129447087ed0e82)) (q (w 0x3cc0768adb1166 0x40a4834b1346 0x17f418f89208563 0x48c4a785bf1356) (w 0x1aa448382b1141a 0xd12158c9b50002 0x18cc57d84a58b42 0x2eac16c85a904f6))) (q (q (w 0x70c4378399120e 0x6e446881bf1166 0xac61a589a30562 0xac615883311125) (w 0x2204117861b03f9 0x20841a2422f85aa 0x241c2df88eb046e 0x49c62d862b0d76)) (q (w 0x17f44d585c700aa 0xac4053c921014e 0x237c158c9b50002 0x133e19582b08697) (w 0x133c49c855f14ed 0x1a545eb852b1126 0xd2c4d585ff1302 0x224a1a5c9210562)))))) (q (q (q (q (q (w 0xcd415844d7866a 0x248449c86f31126 0x20c05544cf899e 0x13de3488ac68157) (w 0x133e15884cf14ed 0x8ea294c62b15dd 0x30b2159c2b3173e 0x3cc5ef452b81e6)) (q (w 0x133c19982b08ac7 0x133e3288c108563 0xba42b2c6bb1069 0x2ba42e987f30a7e) (w 0xf5c2e3890714f2 0x14f45844579898e 0xdc52e459f806e 0x10141a287f3098e))) (q (q (w 0x2ac21b84330942 0xf5c622852101fa 0x2282055c6a105de 0x168446845d3884e) (w 0x1b8c26388348bbf 0x3164120834505d6 0x171c48386c3150a 0x178635082ef0af6)) (q (w 0xdc459856d1611 0x15e449c821508c2 0x48c21d84c71346 0xbbc449894f068a) (w 0x31142bd80ab0bc2 0xac4354898d0d42 0x10041fe84051332 0x1fca055c0a71142)))) (q (q (q (w 0x26aa200c139026a 0x194c3cc440580aa 0x46c5ae8b790e72 0x2dec2bcc0690d56) (w 0x24840e080a71302 0x54c42581588bc3 0x23641c486f48bd7 0x11d45b846458db2)) (q (w 0x1af446c8389144a 0xcea23ac6bd0c8a 0x16c1d9433b91ae 0xf9e1f38b8680b7) (w 0x271c4e18add0625 0xf7c27243138d62 0xec636383b087bf 0x19fc212802f145d))) (q (q (w 0x194630d86428c8b 0x22d2333c6011709 0x2a4438b46c183b2 0x164c49646c38482) (w 0x40c03d46c580ea 0x1b8e3d988fa80f7 0x24c42fe831f1211 0x1bd61d889370c4a)) (q (w 0x24b445d885f13d5 0x2c7a38bc5930b36 0x14642cb836b058a 0x24ac2db833a8e37) (w 0x16ec18f8909006a 0x24b408e8b788e4f 0xc7c48480630b26 0x7a443d88bb10b2))))) (q (q (q (q (w 0x1a9c0d881e703b2 0x1bd434386251262 0xec449b82471272 0x1c6c4e187168e87) (w 0x1b2c43d89a7104e 0x1d0c2e084150b26 0x163437a8ae50e4e 0x1a9c12389390d0e)) (q (w 0xec449b86251262 0x1d7401a892a882b 0x24e418f8b7f1212 0x24dc20a892f0e06) (w 0x1a6c23a40358762 0x24dc0a6892e882b 0x105449c414d8762 0x24bc1d889370e06))) (q (q (w 0x11da0a6c14d125a 0x147419d42938526 0x1b14495433b829a 0xec449b833b082b) (w 0x297c491433b829a 0x27b43364475806a 0x24dc3438af31272 0x53223bc14d0762)) (q (w 0x165c16246258b26 0x165c0a642c5829a 0x11641dc81ac8cdb 0x13d41b582170982) (w 0x1634308883909e6 0x19b40a68933003a 0x1d04312892d0246 0x1b2c41389c31062)))) (q (q (q (w 0xd449186ab08ee 0xce20d6c3b1126e 0x11d42c68ae50322 0x1b2c0d681b1116a) (w 0xb140a4814d0d56 0x189449683b1126e 0xd601a892308ee 0x6b61d8853b126d)) (q (w 0xf44162c2cb107d 0x14642c6836b11d6 0x19b401a81ad095e 0x1054312814d11b2) (w 0xd61d88937029a 0xd443d8a4d0675 0x2de201ac14d0b5a 0x21fa0a6c065036e))) (q (q (w 0x1db407241ad8972 0x2652072c2190f42 0xcee2e087070952 0x15c41b5c5971329) (w 0x231a19dc58d0676 0xec61c0839916c2 0xdaa20ac8f11641 0x1b645f685670aee)) (q (w 0x11de194803488eb 0x87c4f1858d1329 0x17f4418876d0b2e 0x12bc01389911452) (w 0x9ec454453b91e2 0x8a430983b30cee 0x1f343e480351676 0x14ec48a832705aa))))))) (q (q (w 0xeca29dc68711e2 0xd443d083b18762 0xb7427688551062 0x264401a85fb01e6) (w 0x23c4117832705aa 0x313446345678d56 0x34a2bbc3810732 0xdb445485610962)) (q (w 0x15dc1d9833906a2 0x102c4c887090572 0x20c441787a10eda 0x2454300806909da) (w 0x52429d89750ace 0x1aac18586870d8e 0x673 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,11364333881070241357844),(2,1805979735667294212),(4,1491011),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,981897982156013608),(14,1261025489527685125),(16,1013420425197838421),(17,2072663),(19,15503851682),(21,109962102513769),(26,1474612),(28,954875284611965077),(32,886458763716739102561779728391),(34,36573843357961518301224991),(38,40877939517238254298639882952757133456),(40,9076770979996205637767),(42,1892487),(43,64987179143083960426365063),(45,74960337602623424848724120),(47,5050815193622252935072953691086873),(53,66498594847687705466667176),(54,13960323241),(58,123703179010133),(61,65287897924442826694860933),(63,62871559003799854209179781),(64,990910679573217476),(67,38219645829515324900525410516932485265),(71,559615396536320525694871699624),(72,5030552625516973389041000359534712),(73,71334740884036637108084869),(77,1139529467276370068),(78,66498484023084433015996549),(81,1035927981531660455),(82,126458200121478),(83,1134999473396588649),(84,93091752605228492617228293),(85,9298199455175730495609),(86,62870636594538024132509831),(89,1035945575865442438),(91,131402243891334),(93,36573806464465124410597401),(94,32702415028987521927355516847590023453765615820804),(95,88521222914078),(96,11363433064927097757716),(98,138546787024920),(99,53199193144132843315757192),(103,7416370328338242347144),(104,16979992738),(105,8701440949864110887964668818858009),(107,136905574064343),(108,896314743211597958),(109,13893181616),(110,16711868617),(111,7748474768760792842387),(114,1072091741169988442425332670500),(116,112713432170669),(120,11363757328498918924313),(124,16779108542),(125,10939588632),(126,117111478493331),(131,73752444949314405024342149),(132,7969952822025031950489),(139,127008023060646),(147,1892518),(152,108202919607636518030991401),(155,548888),(157,69521167687169556727668870),(158,9150409306713055330424),(160,8375646055617254277252),(166,2454463750953809491413888158318609),(167,11400231966485950660616),(175,15839387824),(176,124825428261896389149515817),(183,129756332417223),(187,8080516178032094101661),(188,118211795869897),(189,15839396009),(190,972890232944361608),(191,16980246697),(192,995397782834733202),(194,16980345028),(195,26296424220610443178385433),(200,15503851689),(206,8117414157133615939717),(207,10330559516384411435016),(212,139101375791268),(213,292172589650920817312087097366),(214,1013430876733251667),(224,1134975279509610535),(226,9335070422577039343748),(227,15503909071),(228,11363757363134139375652),(231,9003002018649833971859),(233,16979255381),(235,139101711335586),(240,9150598489233889042552),(242,9150296695277598482455),(246,1892391),(247,1139547609151111356),(248,123709756612761),(249,927853684699947048),(250,127007486189744),(254,12819202169),(258,76473708738656877627703416),(259,9335151506614537322696),(266,810742502202318980),(272,2150190453584585897409895756611588),(275,9150485859658302169097),(276,12819202210),(279,127004935733369),(280,123708548448429),(282,15503646895),(283,819750800968704134),(284,126457260597382),(285,1035923583082487942),(286,1035927981531652230),(288,102266259734690),(289,68009456807604946756763673),(290,62871706577752443885592712),(291,16980385975),(295,8302007725051375820960),(296,1704109),(299,13758963881),(303,105014904504479),(304,16711852233),(305,467986371801014181805049454614),(306,959382182840967316),(308,1860034480363200537),(309,37480611392548597034950684),(311,16376242339),(313,1117024114060132472),(314,1135011022027219100),(315,8302007727800557576352),(316,103915996954786),(317,103915527094429),(319,105015642783906),(320,89464532510089730620424200),(321,26297272838395678129823769),(323,139100905914530),(325,1139527267447644322),(329,130302598029444),(332,66497450955877259135819916),(334,139103657705574),(337,56494542790847540506567590007311220740),(338,11437512780695877312527),(340,11363739317949035880468),(341,4612172453921891459101),(342,92367298945064),(344,138546787311701),(345,591804859687790478531419766951),(349,135255903576226),(350,12483698850),(352,10957910972519164846100),(354,569520428118585573870426202308),(356,7563953288127307718796),(357,72241804197143180798927044),(359,15503597730),(361,8301971678658546483336),(367,8043748802220925706402),(370,13909308950171068211231),(375,134155922415817),(377,16980189372),(378,7181353014),(380,1387141674136010772),(384,267915721892509537641014176775693528544831823258206212),(385,16980345020),(386,9335115465172194926754),(387,137455665529022),(390,1335398),(391,1396149973036613654),(393,15237402456538739040278),(395,136903559659574),(402,126457528705126),(411,2040024),(412,4564072047520085003732222357200921),(413,68010047310650162587836502),(414,1013428127954018461),(415,1013431426489106595),(416,9003051559345247076557),(417,287233222164179615408371974164),(418,1135026966690889852),(420,1035947774888738918),(421,9297915686063780323413),(422,1134990677102043160),(430,14942245541958624911366),(432,569520428118585573870157725865),(433,10330307299411914530824),(434,1139527814586032285),(435,88517128732700),(436,15906365602),(437,1013429777288757334),(441,16980345005),(444,32039670540121858879045636),(445,65289410570969868984828037),(446,15089733919008555704326),(451,36574286156389827314376726),(452,139104731242658),(453,1040420584163426436),(454,1134993975636926494),(462,13154754724),(463,13691510880),(464,84627943648308485461057558),(466,13154754729),(472,51511925737839324943348850969173966873),(474,93091900341310668878880793),(475,2804229396311381688324),(476,262474421489161483201370275844),(477,12618104421206980812825),(478,36574064795469738422878230),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(486,255041945365640239257001074710),(487,1459212463857246212),(492,73752555643291296035217556),(495,8117540287063461625989),(496,119861063303365),(497,954875284611965060),(499,99135754568063921825587208),(503,262474421489152474352848510994),(505,117661167575174),(506,933442456770242035414397665302),(507,12027664488512367419398),(508,6715299436706505596949),(509,16711950489),(512,9298127371192272715900),(513,8264952076524132671509),(514,138547525812326),(516,2352987321288095131052189881147412),(518,16711868629),(519,200118431744044),(522,139102583775318),(523,129756332138661),(524,9335115477815370580130),(525,99135754595081671299113028),(526,36574286151876881368293398),(527,84628386433217748785111057),(528,73752777022235678772707524),(530,950367285595668612),(533,1139544860908699810),(535,9150553451591300604024),(541,123709756711113),(542,623959260964878755678376091670),(543,7563957791726800871560),(544,9297807599672186118169),(545,15053020595190753755202),(547,923326993851793540),(549,123709823844497),(550,932334193106534532),(551,1135030266232430748),(552,137454927274174),(553,986377388634980484),(554,1860034478551121945),(555,119860593524899),(560,299617156656100303720688066582),(561,9003074081739215610024),(569,1017930627264356485),(570,139103322161238),(571,1253428),(573,108211478896886720404004943),(574,8117540287063797563573),(576,8043699260974079082520),(582,38219645829515324900525405569062936712),(585,127007955992776),(591,262472305868950137102397882384),(594,1135020369486536828),(609,29319587400947447055491097),(615,1860051525142503446),(617,1531274456545656852),(619,138555176222744),(620,8302025743848334467232),(621,16711852185),(624,3800421132487614603289),(626,990910679573102740),(627,604181237950603191449312477208),(628,604180935829842289425464361095),(630,1693419988264484949),(633,188022327394326),(635,227806659927681517913882411028),(636,227054990180374),(637,16980287645),(651,1121515609998917656),(657,977398225181523992),(660,16711999678),(661,35666521794935493648179225),(667,10330568523584068886553),(668,12986944727088527310875),(672,972894630655205523),(675,16980394180),(677,57126209620339000407900180),(680,1535784103621312585),(681,36573843357952170841579545),(687,31133049971381735164026905),(689,3210116305033915269145),(690,1126026914731540658),(692,1013430876733309081),(695,16980435106),(700,2454429075634949014878364503367705),(701,127007888842925),(705,1391626030229389320),(706,343040685466027991641699281211697637982344),(707,6198808653876867432469),(719,8080633286467624673413),(722,136347764326487),(725,139104932585634),(732,2072764),(734,7785431311701242953865),(735,15503646882),(738,139104932954300),(745,127008157343945),(746,15839297700),(749,10330568524683647590420),(751,138553162956830),(752,5111699594789603305606017030815769),(756,104466222391441),(757,1012719580152844817852717539348),(758,57430433512784046031290513),(759,74357719596934550942761128),(761,71939609680759268614389894),(762,1040440378728431780),(763,130857387475110),(764,139104597278888),(770,201218077605934),(771,1013402285939949598),(772,851279296895164548),(773,15237474523479968129046),(774,960734560909759639418044620804),(775,84628386433217747979804692),(778,11363739315200122454036),(783,10330361345906179227665),(784,15101173936),(785,711652309847171095),(788,11363577185613537116185),(795,1117016416673063032),(796,71334740861516989099909265),(802,64383085325809398305849481),(806,1396180210076278806),(807,26296350424615403810635796),(808,15973351597),(818,16980557986),(819,99136381680793537099407385),(821,1022438075987951764),(824,9113547359708362563741),(834,16711868569),(847,981897982155915292),(858,16711950549),(860,433311053604868139712348897324),(864,1013430876733251743),(865,604184562976222496841069330594),(871,257515709381291294091886362632),(873,9039760383413524357277),(874,13960085679),(875,855787295776981152),(878,108211478923908868997832777),(881,983023526947101451548082380870),(883,9335070436322008604836),(884,113646406426018295895629848),(887,108211479504873220928626761),(888,1697904892972556313),(889,3210116305033915342873),(891,11363577188362718978073),(892,11363577188362450542617),(898,18135842811238431282331656),(900,89464975227449398050234376),(901,1751936540138848260),(902,1769950938648330244),(903,1787965337157812228),(904,136905037201604),(905,1751958533056086060),(906,1823994134176776196),(908,3514711),(910,1116992774421545013),(911,3514653),(912,3547445),(913,15237542059880044871702),(914,40878426359450087458611458900663386260),(916,13909259409475521249300),(917,990909029500035219),(918,123157584019496),(919,3514641),(920,83571205636120),(921,123706332741662),(922,1030041071399455274237604077588),(927,3514649),(928,3547417),(930,3416349),(931,3209981187697835974676),(932,257515709381291294091886379016),(933,3547421),(934,16711876823),(936,9150287705672744869909),(937,19608222563471558884526943829047427094),(938,7859249837935705792647),(939,4464575966839457521686),(940,1008927826928844958),(941,6641530511650326749316),(943,9150598491985956544632),(944,287228385538451353318900047892),(945,1013430876934242449),(948,3481897),(950,3547433),(951,1769972931565568044),(952,16980148388),(953,1783483730447679532),(954,7896017197252722999317),(955,1819512527466643500),(956,1076490615821664416),(957,990909030104375449),(958,1062963875161702575),(959,3910970979345934680080),(961,136353133355128),(963,123709353959581),(964,9150233644883486449689),(965,981897982156275784),(967,2531609),(968,4612068869479248314397),(971,14647012062339038109700),(976,3547447),(977,2352974937655355013874126740987924),(978,10920940888539839766533),(980,84628386289094863456772113),(981,31133049917338539434254358),(982,309514329408786528776199782420),(983,108207678867607536974618697),(984,810733705035423879),(987,65894242622850078675615876),(988,2990417),(991,419247152002633912475140212974033521770502),(993,12581147876616525348872),(994,3481929),(995,3514697),(996,123708548423849),(997,123709353959560),(999,14610298737421724516418),(1000,103365904687137),(1001,9261364524271848161428),(1002,959367336615452819),(1003,10330613570575056158737),(1005,9003002018100078551188),(1006,13758963876),(1007,136354543009912),(1008,3514709),(1010,15503909065),(1013,3210102794234831880214),(1015,900800198816596040),(1016,954843394345042004),(1017,1134987379439861884),(1018,69521204585161854402232454),(1019,963850593599782998),(1022,3514721),(1023,819735405523927094),(1025,1035908187637710950),(1026,684627416702812184),(1027,1008886589873487968),(1030,3481959),(1034,10330568516987066195975),(1037,93696104915636158239940630),(1038,35666521794940442994188313),(1039,1013430876934627488),(1041,657604719426961424),(1042,12617769105),(1045,1139528917520589001),(1049,119998505701170952607547396),(1051,1117012568181407864),(1052,1860034478551121942),(1054,3416445),(1055,15973753037),(1056,139103322144852),(1058,2535563671855448907461402672087084),(1059,65289853477487868126593156),(1060,13758963888),(1063,10330415394599735599109),(1065,4021867631414518071340),(1066,36574359943351278141587476),(1070,981901280825409620),(1077,2150190453584401461496005454520324),(1082,136354542321694),(1095,981897982155882520),(1099,8375677596759980499101),(1104,1892550),(1105,262470492037476332793191841836),(1111,136350113136736),(1115,9150598491986426708088),(1119,136905708282069),(1120,711649014467035166),(1129,16980222109),(1131,1013428677710028960),(1133,14647106643980540108804),(1135,2040039),(1137,292184981804677181808480296967),(1138,27808430103891370167156756),(1141,15503827106),(1145,74960817064825511073480744),(1147,990910129817288852),(1150,89464311009554755215458329),(1151,27808430103891370167140360),(1152,1035937876733272169),(1154,900803498021822473),(1159,15168086189),(1166,1139528367697231896),(1170,1139528367697362984),(1171,9002984002601856114836),(1181,13909308950172276285465),(1182,995412629462950021),(1189,1837514832556367876),(1192,936859236565573641),(1193,1693419988264484917),(1194,1062973771504853198),(1195,136904365940932),(1197,136351589531702),(1199,299617157098853683939135242248),(1200,15237483539475651289110),(1201,4612077878327770497053),(1202,299617156655902133792211673110),(1203,10330415389101976133654),(1204,12818235422),(1206,1116972980930379896),(1208,1117010918913966200),(1214,15385579916768794263572),(1220,1932109117167149078),(1226,981902380337037398),(1231,2150098843603716459575852614696964),(1239,990910679572783237),(1241,10330316306611169271816),(1243,1540287703248683081),(1244,1540287703248683087),(1245,11363757328498919055401),(1246,126456051982423),(1247,3210048738393241862164),(1248,3210048738393241862152),(1249,3383639),(1251,3383607),(1252,2547993),(1253,292172589650934328110566522900),(1254,292179541232660548004851425302),(1257,5111771402567281864138860839272596),(1259,35666521781413149424140308),(1260,188022327238678),(1261,11437512784544503603222),(1262,11437373172956055117855),(1263,139104932954332),(1264,1139531116745236676),(1265,10921395840067563757606),(1266,139104731390142),(1267,7969952822025367494789),(1269,1540278906014392345),(1271,8375677594009993519254),(1272,9187487472685860585624),(1273,139104798736604),(1274,1139547059529613432),(1275,977347095474798616),(1276,977347096280104984),(1277,139104597278908),(1278,1116981226327769118),(1279,299617157098853675141968347156),(1280,13909376490421583519782),(1281,10268639272),(1282,8006643616846426308648),(1283,31133418915280303409061913),(1285,139104932700348),(1287,299617157098853675141968330760),(1289,11474397260544529956884),(1290,3416405),(1292,8302030245798761267240),(1293,139100905930914),(1295,15385107004170954899476),(1296,83570937102360),(1297,8053391384),(1299,99135717629532080812924953),(1300,1693419988130258985),(1301,7969952819276588228756),(1302,136354877857879),(1303,124259109773476),(1304,3456759802610970293228846808983953707041439748),(1305,419247152002633912475140212972383449063430),(1306,16980590754),(1307,972891882211803271),(1308,1139548159443902652),(1309,3088693),(1310,2454463750953809491419386186244116),(1311,9335169512215812751480),(1312,3416373),(1313,139101979771037),(1314,10367592619970448998420),(1315,287227781813469854648137752581),(1316,2454463750953809410349645024141332),(1317,9297843613625530097688),(1319,963858841211764822),(1320,96767761178685),(1321,3383655),(1323,2352987320682783589940046306942996),(1324,1117016416337518712),(1325,703187724824897537175839735820),(1326,972894631594893460),(1328,134155586904269),(1329,1121512861085368344),(1331,841892318282227916377462054932),(1332,1693419987324559413),(1333,136905708183753),(1334,5829855722268025618455),(1336,11363716799950899028004),(1337,15503900872),(1338,11437512784544503603238),(1339,138555176222774),(1340,124258304303237),(1341,12544222866021097578525),(1342,1540295949585424403),(1343,119860794826885),(1344,16712122584),(1345,299617156656046248980019068948),(1347,104465417109565),(1348,1071986467445186736),(1350,1017934476562047109),(1351,1130526666135290014),(1352,138000387637410),(1353,3210048751039504760857),(1354,130855776870576),(1355,3579060201952221798408),(1356,810733700538114069),(1357,103365838430368),(1358,15973351505),(1359,10330613552982870114321),(1360,32947139699609123953328172),(1361,10330415388002196004872),(1362,11363937490076401287193),(1363,10330316308810393894920),(1364,170158797070203461017491916287379673071620),(1365,13872496543860580065321),(1366,11363577184513824161817),(1367,139105000145058),(1368,12544348966810663755796),(1369,309520071880230185358768414742),(1370,10330613552982870097937),(1371,11437445230550093045801),(1372,11363757328497979400217),(1373,257506036793998641153001570312),(1374,16711950537),(1376,26297162157928486757777430),(1377,11363757332347545362452),(1378,16443621559),(1379,287229897544375165541547163668),(1381,7895855029175781105673),(1382,10330424401798990340103),(1383,10330559516384881221654),(1384,10921215611965601529864),(1385,139104731644094),(1386,819741999438700567),(1387,9298194951023394496617),(1388,11437512780696078565398),(1389,9297969744653746610197),(1391,4427119891651573693960647503465179189317148693),(1395,972894631460675720),(1397,74356280566225577106915463),(1402,136905708282057),(1403,118207701319704),(1405,15973589168),(1406,1337586683192967176),(1407,89464347903039054343880729),(1409,108203214782563847118676038),(1411,12544348967910376710169),(1412,990909030104375444),(1413,136900472389672),(1415,9187586544728823038006),(1416,35667591737635661448134676),(1419,136899398647832),(1420,1013428676904648840),(1422,287233222348656069942127542292),(1425,113812943798447),(1426,557138912105542943020330582088),(1427,130856984846512),(1428,75564874335441879278280861),(1429,66497856896837421320347796),(1430,1035937873579024425),(1431,138552693170293),(1433,9150620954448621805607),(1435,127008023036070),(1436,103365905481887),(1437,129757473218736),(1438,1139528367697477686),(1439,16980148387),(1441,419247152002633912475140212972383449022470),(1442,138550612820022),(1443,134155586871497),(1444,15839396013),(1446,12544348966810663952413),(1447,7895918115861831000198),(1448,118211795820692),(1449,9076770979996205965462),(1451,1130537662727880868),(1452,954851637325955088),(1453,16980590773),(1454,10330505466592283009046),(1455,104466222416017),(1457,2072796),(1458,1130507972356915350),(1460,103365905473693),(1462,117659958976631),(1463,136353804632183),(1466,103915996545052),(1467,16980435134),(1468,299617157098853675141968347144),(1469,138552894521374),(1470,15503851696),(1473,9003002018100078477460),(1474,99135754491495030974652441),(1476,108312969494662),(1477,10330505466592283009044),(1479,10367601624420723245078),(1480,93091567993669817861308421),(1481,1932061834005889044),(1482,102763306875732796166021140),(1483,100067436838928),(1484,93696104699460626340372505),(1486,9187496469987362930820),(1488,108202698242201285109932073),(1489,8486511172590022500448),(1491,9335169515514481582200),(1492,7010555477212431384733),(1493,104466222407825),(1495,465525886210939919018184838516080050905092),(1496,1585381974309830688),(1497,1117012568382709880),(1498,9298059812248247607377),(1499,130855843766437),(1500,16711950551),(1501,18740379517029239962648584),(1502,118211727753246),(1506,84931392507254564823752729),(1507,9297978721614351212598),(1508,19948899517284195091136516),(1511,2941209),(1512,66498484090639526938181777),(1513,137455463809199),(1514,16980287693),(1516,7895918079571503816727),(1519,3210116305032505925652),(1521,215511728767022),(1522,7674638256168252850309),(1523,124809201172684),(1524,9150233644879728287753),(1525,1008926177124515936),(1526,16980590812),(1527,114852565071885135562563644),(1528,9335047913926496157736),(1529,12986944727637813362705),(1532,1134999473195065384),(1535,262470492037476332790507159556),(1536,871584746370926599053939122208),(1537,12618117929806705647647),(1539,1116985074954018856),(1540,16577495204),(1543,12544308438262509371411),(1545,9076770979996407218326),(1546,1540287703248707606),(1548,14295834787),(1549,16980394148),(1550,2072739),(1551,15200585535083281694728),(1553,7822122094977765023765),(1554,954848886466486293),(1555,3088695),(1557,9003002018649834406021),(1561,15237474523478155927574),(1563,1022421581635739802),(1564,11437373172956055117849),(1565,93696104730988573517668377),(1566,9076653868810755031091),(1570,127007888842916),(1572,972891332455989384),(1573,9335169515514951745656),(1574,93695551328666361425813529),(1575,1855549574849921128),(1576,8117540287063193264261),(1577,10330424396851120906260),(1578,123155570753590),(1579,138548733771830),(1580,1108012517094449353),(1581,127008761307337),(1584,74961259836229473207877752),(1585,100617260679318),(1586,73752592523266994969583764),(1588,16980590780),(1590,93091568137790504300855325),(1593,16980344989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac3b980a90e1d 0x231c1c18385024a 0x2adc18a89bb0b36 0x87c41887a10e42) (w 0x1a1c4ac89931452 0xca401a82dd0d56 0x15459383f28153 0x102e31582cf1142)) (q (w 0x23c405484b19322 0x17ba054c339110e 0x14ee35d862b0b8e 0x221c05483311229) (w 0x6dc46340a98672 0x2194031859b141e 0x11fc35c433985b2 0x153c2f285e704f6))) (q (q (w 0x135443588a90aba 0x198c1008203169a 0x215417c86f70cc2 0x3cc19c83b306a2) (w 0x28545298321110e 0x20c441488270e42 0x26443538a290bfa 0xc7c2df8035122a)) (q (w 0x2a44a1831b0726 0x1a1c4ac899311e2 0x265430c85d88153 0x1c042cb867907c2) (w 0x80c43585e50c4e 0xbe433081ff0402 0x1a844ac899310aa 0x23a2a7c5fd0d4e)))) (q (q (q (w 0xf844ca866b0952 0x3843ba85750b2e 0xce4543854e811f 0x209c3908a53011e) (w 0x28a42fe88871062 0xd44c883210d4e 0xc6c35f85bf0b1a 0x1c72047c91511e2)) (q (w 0x2b2c38443398d8e 0xcea2a7c2b905b2 0x266405489830a3a 0x9e401a433b88ea) (w 0x153c19c83b30abb 0x28a44a188310eda 0x260c3438915011e 0x102c4c888870152))) (q (q (w 0x17ec42a408f91e2 0x9ec21d877512ea 0x250c16e899506a2 0xc7c01a86210766) (w 0x18c4047832705aa 0x1a9c05489830c66 0x23e478840b1322 0x16342cb883f1329)) (q (w 0x309c514408f811e 0x245429d8991189a 0x53443240a99286 0x192c4ba84b50bf6) (w 0x2a411787c91322 0x231c15e861b0236 0xe3c114894316da 0xe041cb83930732))))) (q (q (q (q (w 0x1a1c19d8887011e 0x23e47884751332 0x260a054ca0114d1 0x1b9c29e848507c2) (w 0x19cc0ff864701ea 0x29c415486331152 0xd4414383750712 0x185c0688b6318d2)) (q (w 0x1a2c53488310e42 0x1b644788b5b006a 0xa1e5bb89910bfa 0xa1c4a186bf155d) (w 0x105436c88f1122a 0xb5450d83b2850f 0x1c0c4cc8415050e 0x23e478808f131e))) (q (q (w 0xa1e36c88f11469 0x265219cc4af004d 0x16ec2cb84e507a2 0x53219dc5190b1a) (w 0x260c19d89750bf6 0x22a434380e101da 0x1a9c0f4886503c6 0x263c0ec88c70236)) (q (w 0x26643818a4f110e 0xd219dc08f050e 0x29041da8327864e 0x54c2fe873b122a) (w 0x78c45481b113fe 0x231c19d811b0d4e 0x293c443898f03b2 0x2664343808f0e06)))) (q (q (q (w 0x12bc1b0433b850e 0xe3e3b489e286c3 0x17f4507831b0ee9 0x1a9c443891500c6) (w 0x293c34381b1063e 0x23c0f4886503c6 0x1c0c4c7833b1286 0x263c25882871332)) (q (w 0x23c414389990e06 0xcee1b78034811f 0x9ec01a87751585 0xd440a488f104f2) (w 0xdae2c6836a84f3 0x271c417864d0d95 0xdbe35587390e7e 0x6cc4d1859511a1))) (q (q (w 0x1b2a20ac153037e 0x271c41683150ca6 0x1aac12587650ed2 0x12c60e0831488eb) (w 0x1ce4329854f938e 0x1aac20a89ff0acf 0x46c5bd4415837e 0x43445984150aef)) (q (w 0xca444989a301c2 0x271c0f68314882b 0x2de44d587390ca6 0x1aac03484e116ba) (w 0x115441341ed8246 0x87c21e86cb0b2b 0x2de221ec1230d56 0x18c30f85678ace)))))) (q (q (q (q (q (w 0x77c468886f0236 0x16ee35581b1039a 0x1aac54f854f0e71 0x46c5bd89988a9f) (w 0x17be19488930246 0x17bc5bc86530a9d 0x224c0e180630d56 0x2d7c43789a30652)) (q (w 0x29c45985bb16ea 0x24841948893168a 0x2604067886e8a9f 0x55c5ae87a900b2) (w 0x234408d81b906de 0x16ec48382290732 0xe0419488931166 0x24845a289a30a9e))) (q (q (w 0x187c43740cf814e 0x8a41cc809511a2 0x6841c0836f120e 0x48c0f1810d0aea) (w 0xca4449833d1332 0x153e0b982bc86df 0x234430f82d910dd 0x66c48383b30a9e)) (q (w 0x12c20cdc1e30aea 0x271c41786cb0ca6 0xdbc0cd87390e7e 0x33c19e89990246) (w 0x24845ba88b3021a 0x1aac05383291126 0x133c39c40cf968a 0x11f20cdc15716f2)))) (q (q (q (w 0xd121b7c57109b2 0x14142c5836f0b22 0x2ac2f0436f898a 0xca444988d10366) (w 0x2602258cb45019e 0x24840f6c1ed0156 0x6cc2588999014e 0x33c194889311a2)) (q (w 0x10f44cc44b1968a 0x260420a8b50887b 0x10f41b78579082b 0x6cc25889ab043e) (w 0x33c194889311a2 0xdbe4908b45014e 0x26ac35283410689 0x12c61948893087a))) (q (q (w 0x12c2267c59906dd 0x29c1b784cf0b1e 0x7b2258c921168a 0x26ac25889a3037e) (w 0x224c4908999087a 0x33c5a280a70652 0x133e0d18b7a8963 0x1a4355856716b9)) (q (w 0xdbc26784b089b3 0x164c26781ea86df 0x33c1b781830652 0x136420a40b98172) (w 0x224c05c886f03d2 0x29c1b781b10652 0x224c2bb8921168a 0x26aa05ccb450652))))) (q (q (q (q (w 0x2e44cc843d03da 0x2d14053836f0362 0x2e619488931242 0x2e605c832b1369) (w 0x31a067c5571319 0x9ea063c27b0532 0x64e0e581930bda 0x25c20e5c39504f5)) (q (w 0xac44c641eb8b46 0xcac01a41ed9332 0xdbe2aa84d48653 0x22f44a081b90a55) (w 0x23742af830c872b 0x1ac427a441591aa 0x1f644e184bb0246 0x10f634880f3172a))) (q (q (w 0x26f413d8b390729 0xaac44f8b7d0c66 0x12cc32586490c26 0x242c55a885b172e) (w 0x1f8c3a08415087a 0x3cc34884bb172a 0xecc1b4864a872b 0xc1a1b4c2d90966)) (q (w 0x186c33c82290ef2 0x23fc1e385d50bae 0xda443281c300c6 0x1a54199891511e2) (w 0x2b0c314835103fe 0xec21b4c55501e6 0x192c30986ed06a2 0x195432d82d90966)))) (q (q (q (w 0x210c55a84d510ca 0x1c844e3873f0fc2 0xb741b4878d0f2a 0x15541ca8915062e) (w 0x3cc34883230666 0x2b4c3bc85c486d3 0xe5635985ab0712 0xda40f681d311e2)) (q (w 0xc544e4841e86d3 0x261c16c821f10c6 0x1ac409185290766 0x65c04a88628763) (w 0x229c0b38a9f01c2 0x61c0d5873f02a6 0x30e4462879f0372 0xec41c082290732))) (q (q (w 0xb74199891311da 0x1b520b3c6b10246 0x229c431827b0966 0x290439f80f1153e) (w 0x87c18a879b0f3e 0xeb41d38529130e 0x1ac41ca81ed02ce 0x244c4a082dd0246)) (q (w 0xccc1b488ed1306 0xdc5ce41678646 0x147c1eb8a5d145e 0x29ac0c3c6730cea) (w 0xca419982f102ce 0x6ae5e287a882cf 0x25d20b3c0dd02cd 0x118a1b4c973081a))))))) (q (q (q (q (q (q (w 0x1b7c3c543958c7a 0x186c1148307090a 0xaec321864915f6 0xda21d3c6b311d2) (w 0x1e5439f80d30c1e 0x3ac0df855b01e2 0x23a41a8827b114a 0x2a8a1d8c68f05ba)) (q (w 0x230a20ac0f10f1e 0x10544528b290356 0x21844828a910d02 0xb6416882bd072a) (w 0xb7447482f10766 0x1e2a0d5c6331222 0x25425681a10ada 0x25cc48288a501c2))) (q (q (w 0x27345dd80f102a6 0x46c3258a410e7e 0x186c3cd879f0372 0xe641148ab71186) (w 0xec40d583810752 0x87c1d386330c62 0x23a446f89790d5e 0x1a54191893f05ba)) (q (w 0xca40b383351222 0x121c3c541ab8666 0x15ac2be86430c96 0x25cc2fc80d10c2e) (w 0x17e48888e900be 0x22943ca81bf01a5 0x15241a883750df2 0x1a4448885f903de)))) (q (q (q (w 0x17c4ba840d12e6 0x6ac4c0833301a7 0x59c34a8323127e 0x103448a41678652) (w 0x1d344c141ab9226 0xeb444b82bc872b 0x223c1e9884912ae 0x21dc1cc85a10b52)) (q (w 0x21cc09687ea874f 0x237c445821f074e 0x12ec0f6879110e2 0xcdc2898887123a) (w 0x21f416e8879099a 0x220c19983290646 0x2a021d3c33502ce 0xe9c4fb8885030e))) (q (q (w 0xccc19482f10d8e 0x59e19a81671106 0x61e4448abd1105 0x93c052804b1631) (w 0x1bcc4c7404b895e 0x14942898985122e 0x90a127c333066e 0x2a0428789750666)) (q (w 0x93c4b989770d66 0x1ad44bb4187830e 0xcd41948167030e 0xca40b3818704c2) (w 0xc8c49f4187866a 0x1acc1918b0e8487 0x59e0b381870486 0x3ac078811b029d))))) (q (q (q (q (w 0x7a445288c3120a 0xb740d881e303b2 0x3c45c98794829f 0x61e08d82dd01d6) (w 0x766567841f06d1 0x25e410f86af1731 0x76439c89c711be 0x61c45281df10c2)) (q (w 0x61e16e81b10236 0x229443089050829 0x61c46181cd03aa 0x24fc16e814f12ee) (w 0x59c19989110646 0x34c4bb414f866a 0x1a4c02f897501ae 0x90c0a789810666))) (q (q (w 0x30741d781d680bf 0x242c21e891281a7 0x216a06bc917122a 0x1d0456a8ab503aa) (w 0x2e5425d87e309ee 0x6c4079843d0aaa 0x107c5ac414f8d1e 0x1e7c3a3873f01d6)) (q (w 0x237c4c3821f062a 0x250416e81230d62 0x29ac19181b1029e 0x26142b18944829f) (w 0x29ac19181b1029e 0x2e64463414f95ea 0x195425f899f039a 0x13541aa82031152)))) (q (q (q (w 0x2b0c31480f11376 0x1ce45208a15138e 0xb744c9868f0e76 0x754463418781e6) (w 0x54c55a811b10ca 0x263c0798555030e 0x35c0a789431306 0x2bd4366851303da)) (q (w 0x2434a81b114d6 0x17c06986b30646 0x198c50f405f82ce 0x3cc56787ad0e76) (w 0x17e199805e81a7 0x4b4445821f0fd5 0x21c40e688730a52 0x21e425d82dd0f22))) (q (q (w 0xac413088850666 0x221406e8887123a 0xeac191887d04c2 0xcd40b3805f1106) (w 0x3844eb405f8652 0x35e2b883d109ca 0xd3a0a7c3ff0859 0x59e12081fd1522)) (q (w 0xd3a0c3c11d0335 0x12440d7418d831a 0x76618d80348337 0x308a121c0631545) (w 0x2642127c0351532 0x3a2130c6a90d4e 0xce405940e985a2 0xbc22284af0862)))))) (q (q (q (q (q (w 0x1f741ea80070016 0x84443434f8b26 0x165c0064369910a 0x14f42e043a78b1a) (w 0xd3e1a783a68753 0x86476802111e1 0xe9e4548075114d 0xeae4ca807510b9)) (q (w 0xd21d8c58d0b2e 0xc6c46087410a6e 0x200c514859b1062 0xf44190888e87a3) (w 0x1a1c1df83610036 0xd1400b869f0672 0x16342cb84570026 0xec428c8787048e))) (q (q (w 0x10b21b0c34f011e 0xb7c0098017077e 0xb7e28685910b16 0xec62c5859108ad) (w 0x115a16fc4af05be 0xb7c1b043a98752 0x8543ee42df869e 0xd8618f831b01d2)) (q (w 0xf464c88075130d 0xb7a169c2d905a5 0x2de216fc34f06c2 0x220c4888901120a) (w 0x7a4441811d00da 0x260434381b103ce 0xd3e25486a9048e 0xb6402d80ef0a95)))) (q (q (q (w 0x29f427988610772 0x270c30f83bb13b2 0x28a441888270e82 0xc7c08e89111202) (w 0xc6c28e80351106 0x25ec4bc834f11ae 0x1aa412389810d0e 0x16e461845912ea)) (q (w 0x166c02d84450925 0x1e2a02dc05f05be 0xb7c02d858d0b2e 0x16442c5878a80b7) (w 0x11142248b248637 0x16c28284c50636 0x164c4ba405b85be 0x16c18dc97300ea))) (q (q (w 0x9ec595405b85be 0xb7e0e682c7057a 0x117424e87b9081d 0x15542ad88a6869f) (w 0xa1e011828686c3 0x1b0a1dcc023131d 0x3cc5ca4235846a 0x74c4c743d58d1e)) (q (w 0x10563908ab887ff 0x260446881b916b9 0x6060c0819688bb 0x101e31684070bed) (w 0x1ce2196c32d0069 0x48c25d83a104d2 0xac43468b9484d3 0xcbc01a446383a6))))) (q (q (q (q (w 0xba40808308865f 0x1ec03783c28923 0x1424271406f82ca 0xf7a03dc697098a) (w 0x221a1efc00d127a 0xffc4c2449d866a 0x241ac8aa887ff 0x3de07380f70616)) (q (w 0x29c21ecc4c707b1 0x48c5ec44b183fe 0x13d600687b689b3 0x102607685610811) (w 0x13d227bc11b08b9 0x1cfc0aa44f58026 0x27241d0450d8f3e 0x1dcc4cf8797062a))) (q (q (w 0x143e16e830b0012 0xa0e48982831229 0x195425f82010a1d 0x2b1c0698383070a) (w 0x1a3c08d81b914ae 0x2b0a287c55501e6 0x20ca289c1530f1e 0x1dcc56f87a30406)) (q (w 0x8644e1830b0012 0x48c35889c7062a 0x160c078421985ba 0x6cc289452581d6) (w 0x229c462835b0a53 0x862127c2f1049e 0x86616e868f1376 0x134625d855509a1)))) (q (q (q (w 0xd229bc6c71405 0x2fc451c431d863a 0xdb61b680348a97 0x12fc38a83590eed) (w 0x239401483850706 0x27343d688e30a26 0x22e408d81b901a6 0x246c48685550b4e)) (q (w 0x17c46f89190d5e 0xd4079869105ba 0x34e27781ab0656 0x282c0d5c59d0035) (w 0x1acc46a85a30712 0x24840698b0a8a9f 0x245c19a88790a9e 0x1c4c30640d38b26))) (q (q (w 0x262411183cb0f2a 0xd541ac8ac10686 0x12ec158868d01e6 0x246c48989250506) (w 0xfb409182dd0d5e 0x2c45474283922a 0x18cc15b8307015e 0xe0410b85e904f6)) (q (w 0x48c16e8c39062a 0x1f5c42b832905b2 0x13cc3f687a10e82 0x24641f686ad11aa) (w 0x2454091805f11be 0x3ac4df40b1922e 0x226c0df832b006a 0x24641f689170162)))))))) (q (q (q (q (q (q (q (w 0x2454091805f11be 0x246445f82828163 0x2c402f86b311be 0x1b1c5118b0b0652) (w 0x166400d40b181a6 0x22e4303858f11ae 0x138c2ce83e081a7 0x245426285a317e2)) (q (w 0x2fe4141c0230d3a 0xd2a195c0b1123e 0x40e983438e06 0x301a1a5c0b1123e) (w 0x1994490454f8162 0x1af42a7c54f0ac7 0xcac489834b122a 0xe240eb432b91aa))) (q (q (w 0x15bc492890109fe 0x235436587031242 0x2c448f8689099a 0x161c0da8c528697) (w 0x169c28a88b910f2 0x24941a145678306 0x13344808567122a 0x1aac1a588310e82)) (q (w 0x158a1a1c0b1123e 0x448a84ff0e06 0x2c448f88d50686 0xd0c27e88a08687) (w 0x7d40f988b889fb 0x24542968c0311d6 0x23541a182cf09fa 0x209c4e184cd0b5a)))) (q (q (q (w 0x2c448f86ab0696 0xe242d1854a83e7 0x235438189210db2 0xd0e35e80b1123e) (w 0xd0c48a87030559 0x7cc48980b1123e 0x290c0d541f38656 0x13ec1ba89250b46)) (q (w 0x77c16c82448357 0x226c0d58bf8848b 0x6ae0f980b1123e 0x153a0f9c10504c9) (w 0x99648586bf11aa 0xcae4938c650a69 0x9921a1c2bd16d1 0x3bc0aa41ab8356))) (q (q (w 0x165c50c426580c2 0x292227ec5c10697 0x4740a644ff8d56 0x1a1c399852d8d52) (w 0x245c2828915055a 0x21e442b80b1123e 0x152e26681ab140a 0x1f4a205c40b1201)) (q (w 0x12d4013454f8cd2 0x235420589110a96 0x247c0d589170a0a 0x27ac45c40278162) (w 0x9c48c83ed0b36 0x102c36588271386 0x21e435482ad0d0e 0x23542828a05122a))))) (q (q (q (q (w 0x6ac48b80b1123e 0x112a013c4cd1222 0xab60d589170696 0x13f4251858d0035) (w 0x46c0a6434b91ae 0x102c296414d8d56 0x1a1c06988d5122a 0xab442b82831242)) (q (w 0x9c1a581e710f2 0x247c48881ab122e 0x6ac48b85930162 0x1d42c98914804f) (w 0x9c141c91301a7 0x6ac48b80b1123e 0x245403a8912804f 0x79c29385930696))) (q (q (w 0x245c01380b1123e 0x146427e42ad8356 0x247a141c4af0506 0x6ac48b80b101a6) (w 0x6c0d680d681a7 0x24542cb8a190b1a 0x34c48985190b26 0xa0c0d886070236)) (q (w 0x242c35382ad10f2 0x104419c805b1232 0x23540d58917004e 0xd200dc0b1123e) (w 0x43401a4027867a 0x15fc1ee84e48163 0x35e174803481a7 0xd02086c66916ad)))) (q (q (q (w 0xddc01a41ab8d42 0xa0e1af8034835b 0x442156c3090069 0x1a8c01a411185e2) (w 0x406080803485d3 0xd2087c10f0069 0x1a9401a43098d32 0xd06178837e867b)) (q (w 0xd2173c2e70069 0x83c01a420b8416 0x84e1098034841f 0xd210ac2f10429) (w 0xbc413a41098212 0xd2e4ad803484eb 0x10921afc9e70069 0xbc4201437785e2))) (q (q (w 0x71617881c486ff 0xd2201ca790069 0xbc43ad428b8516 0x109623e80348817) (w 0xd223ec2f10c11 0xbc456d44fd8a82 0x1ae178806a8a0b 0x13a2296c90f0069)) (q (w 0xbc43d844e985e2 0x152e17886448a83 0x211a248c4910069 0x2e401a42f185e2) (w 0x2e616e8c6c806b 0x4cc1c183850eed 0x1600287150e6e 0x2a8a099c20105f1)))))) (q (q (q (q (q (w 0x23f402f456380ca 0x19922b3c7930ed2 0x24522b7c8f10d66 0x237c4c883330ace) (w 0x11a42ea4567862e 0x186415c84698c96 0x17fc0348995049a 0x7fc2d0805f0b52)) (q (w 0x1da45cc88c70ace 0xb743c68793138e 0xc5c10f86af0652 0x237c4c88333122a) (w 0x18cc57d89948acf 0xecc13c85a10b52 0x3c445481cd0702 0xb742b789990ace))) (q (q (w 0x9e615c83170652 0x263a234c61908d1 0x1bb44c185af117e 0x19641d983510df2) (w 0x184c30d85e504be 0x1254324864b0c4e 0x1a3c10f86af11e2 0xccc48a805f0bfe)) (q (w 0x22a40e688df1322 0x15bc4cc856701e2 0x20f418b832905ba 0x15e63ce880d0f36) (w 0x170c2f2829f0c09 0x2e141e383e90bae 0x1f1440685790846 0x206413c8ab70f3a)))) (q (q (q (w 0x25640ff82030f2e 0x26442ff821f0d5e 0x245402f806911be 0xc5c19484d90666) (w 0xc0213cc2b90d2a 0x1d9407789c714a6 0x9e40e488fd05fe 0x26ec34789591326)) (q (w 0x15bc4cc82dd0ace 0x245402f85ff0652 0x45446f89910666 0x126c0614279862e) (w 0x28c44c78865054a 0x3bc0a588bf1756 0xbec17f898306a2 0x25644c981c90c52))) (q (q (w 0xb742b389bb0d1e 0x45426c856f1332 0x29d41c0876b0e5e 0x1a41268765138e) (w 0x87c357805f0bfe 0x26441998915062e 0x1752061c32911be 0x166c30c852f07c2)) (q (w 0x7fc2d085a9132a 0x52454082790186 0xc5c26c805f0822 0x9ec5b440c38d66) (w 0x6e43bf88c7052e 0x22fc4c781570fae 0x22a44dd88f11326 0x1da412682b901e2))))) (q (q (q (q (w 0x260c2ff80690f3a 0xc543cf873f0742 0x30c10f86af05ba 0xc5c2b789990ace) (w 0x17c19488df1322 0x2e1208ac333122a 0x1e042bc870d07e2 0x38c0dc82bf118e)) (q (w 0x99c0aa81570fae 0x1acc45f8115131e 0xe8410182b91306 0x1f1439f88fd049a) (w 0xc543ce879f0ed2 0x17c2ff80690186 0x264410f86af12b2 0xb742b389bb11be))) (q (q (w 0x24542b78999062e 0xc52061c3290666 0x3bc5c841158a1a 0x17c457d8be68297) (w 0x1b84173868284cf 0xa965c5897e84f3 0xb9e29e846b106d 0x2d72180cc5118c1)) (q (w 0xb740dc83151392 0x145c19489850236 0x244c10f83951772 0x1abc277805f0666) (w 0xab218bc8df130e 0x6a4237867d0072 0xcec1818c6903ae 0x74c158403985d2)))) (q (q (q (w 0xac618f894483af 0xc5418880410009 0x22c2188c663097e 0x6040d0433b874e) (w 0x54a0c0c27106e2 0x285453341a1948a 0x29d2138c6911482 0x4ac18a41a7834e)) (q (w 0x69c18a421d843a 0x80414041a785ba 0x210c5f784d48503 0xe563ca87210fc2) (w 0x1dc28a813902c9 0x30e061849c82cb 0x265a1d0ca7f086d 0xfc604783a78186))) (q (q (w 0x265a211c023011d 0x2b0c4a6446f8046 0x1484573449d8642 0x143607e8c190b7a) (w 0x13d228bc46b0b11 0x1744219846d0906 0x19fc29083d70d42 0x3f460c85bd098e)) (q (w 0x1dc1e0446d8a1a 0x4a241c437085a 0x12843bd846b0a7a 0x3f435081070906) (w 0xf5c290846d1832 0x162404481c48a1b 0xf0422983c50866 0x120c23584af0a1a))))))) (q (q (q (q (q (q (w 0x4240f9877b020e 0x306407e852108da 0x255207ec3d70d42 0x41e2c48be70c2e) (w 0x41a084c6bf1299 0x11ac25784a10a7a 0x15920e2c3d7085a 0x131c29f8a5d01b2)) (q (w 0x3114177858903e7 0x8c235c44f0166 0x16b40e286a109de 0x20ac4f0810688db) (w 0x852241c17907ae 0x2124074803705aa 0x14f42c4450d8fba 0x2d44241850d0a43))) (q (q (w 0x11b404785ad0a1b 0x14be2b983b888db 0x14bc0e286a108d5 0x122c324446b88da) (w 0x44410a801704b2 0x174452e802f0522 0x1a8433986751812 0x10ec25780fd07ae)) (q (w 0xf02236c7cb0ae2 0x311462c802f002e 0x11b40528c190b8e 0x11ac3e5843b0ae2) (w 0x152c52e443b838a 0x2161eb8085005a 0x212414482590429 0x21429e85890fba)))) (q (q (q (w 0x11ae21d85930906 0x11ac21b853d0a2d 0xf5c21d85930906 0x10ee2c9850c886f) (w 0x11ae22282ef0165 0x2edc10a8259164d 0x10a4042844f0916 0x7141eb87f50166)) (q (w 0x7cc08342598876 0x11ac12c83fd116e 0x10ec21b86a1038a 0x10ec21b89970046) (w 0x7cc62280a483e7 0x17a0e2c43b038a 0x7160e281f38822 0x1e45a387cb0b11))) (q (q (w 0x297404d82f10cfe 0x714003854109d2 0x26e07e83d70d42 0x19fc2648a8d0221) (w 0x1a8404d84e309ca 0x4a04dc0fd07ae 0xf0c5a380791892 0x73c33f84c706ee)) (q (w 0x1a8460c84e3135e 0x1d520e2c09b07ae 0x13d41bb83c30942 0x73e1eb8c190992) (w 0x53e00984a1029d 0x28bc259825b0115 0xf041e28433085a 0x30640e78a5d01fe))))) (q (q (q (q (w 0x15fc2b6814f01fa 0x22e1eb809b038a 0x15b404580850741 0x2161eb809b038a) (w 0x13d40a784030899 0x28ac52e83d90cfe 0x13f43508c190162 0x41a045c3d7010a)) (q (w 0xf0c2168425095e 0x30641e08447089a 0x22c1eb808509fa 0x53c2538a368117) (w 0x100c33f835e8137 0xf5c04d808a829f 0x253a045c085029e 0x14f4212409b8e06))) (q (q (w 0x22c26383d7010a 0x2b5426c8942810b 0xd638180348117 0x29c03181870bbd) (w 0x1c0c449834510de 0x29e130808f0036 0xd340e1870310dd 0x128428380fd014e)) (q (w 0x108c04284b3094e 0x109c45080850a0e 0x174c04240a7810a 0x61e2208892829f) (w 0x41e2c0856b020d 0x8c44381c310c9 0x258439c41c5830e 0x38412cc4ff0bb6)))) (q (q (q (w 0x16840918b0911a2 0xc7c345894f0a7a 0x224c1a289ab064e 0x1284253808f0046) (w 0x1c0c0e2814f014e 0x3f404285070966 0x132426384f4814f 0x2c242b688aa829f)) (q (w 0x3f444480e101d6 0xc7c4b08944838b 0x4740a989ff0e72 0x7141cf88c9036e) (w 0x109c450899b064e 0x219c5f580fd1112 0x1a1c4c786a90966 0x29c28383b91346))) (q (q (w 0x146425384a1029e 0x6dc46442f1810a 0x1a1c50785a106bf 0x219c48b80631346) (w 0x48c1b143d99746 0x7642b689451156 0xf6407081c51612 0x266c51488310e82)) (q (w 0x1aa45f584271142 0xee44d18687131e 0x219c48b80630a0e 0x53c05388890966) (w 0x21428c84a70942 0x144a053c2f101fa 0xc9c15882f18246 0x219c04388c88563)))))) (q (q (q (q (q (w 0xac40d881bd0366 0x263c07e888906b6 0xb5419381910a0e 0x21e042851907ae) (w 0xecc4a281b104b1 0x9ec0bb88c90116 0x71404388ab0b42 0x266c3198241064e)) (q (w 0xb540fe81910c92 0x3f444480a71832 0xee44d18687131e 0xe9404285190a0e) (w 0xb5406d408787ae 0x18c415d80da82ef 0x2faa158cc1904b3 0x29c043817700da))) (q (q (w 0x82a036c0850a32 0x28bc5a38473039e 0x1a84036867f098e 0x21e244843080db) (w 0x131c2a58b4709ea 0xf5c350867f0992 0x21a0bbc06d014e 0xf5c30d8215005e)) (q (w 0x10c2043c06d014e 0x5be1eb802f02de 0x21c0b78b490429 0x20c2043c06d014e) (w 0x15fc51488ab082a 0x1a84177806b1336 0x268c34380a707ae 0x1b448b85070772)))) (q (q (q (w 0x3f404285191112 0x42c128821482df 0x2ae4455856d1612 0x266c51488310e42) (w 0x1b448b8687014e 0x268c0bb80fd1112 0x5bc5f585070772 0x21c042851903fe)) (q (w 0x15ec2cf821484a3 0x21c0b78beb04a2 0x21428c806d03fe 0x13c052408782ee) (w 0x16416c80cd0862 0x4744ff81550362 0x268c343898f0d52 0x1684464416f8772))) (q (q (w 0x263c35483d902de 0x28a441887411746 0x268c34389171336 0x5dc05381c50772) (w 0x1b40438c4507ae 0x146428380fd1112 0x11c18c416f810a 0x1c02023c4310092)) (q (w 0x5bc5f5863104fe 0x19e430d80bb128a 0x1f7451785d51336 0x30640438c09188a) (w 0x245c283898f07ae 0x21428c888900da 0x2d1c5f5404981fa 0x2baa043c6790dbe))))) (q (q (q (q (w 0x1240ec405380a6 0x28a410f859482df 0x71648b899b02ef 0x53c1e080d70d05) (w 0xbbc02a88a10806 0xac404381c50b8e 0x1a8460c816f128a 0x1a1c4c780fd1112)) (q (w 0x146428383b91346 0x126024806d010a 0x35e30d820f0ba9 0x87c20e895108e9) (w 0x25144cd8ba30246 0x302435f86bb03fe 0x1a1c4c780a70092 0x245c28383b91346))) (q (q (w 0x21428c888900da 0x26aa024c3d701fa 0xd405588930176 0x3f4011801b0e06) (w 0x123c08340358092 0x185c5ea8b630c82 0x23a036c0850a32 0xd60428507006a)) (q (w 0x2ae0428507011d 0x18c433c86730e01 0xd41d281fc820f 0x29b2083c10707ae) (w 0x98c193416f89b2 0x15140dc866b02ce 0x1c0444986330a7a 0x5bc34080230e06)))) (q (q (q (w 0xd41d281fd0b42 0x19cc33c8c190092 0x1f740838be707ae 0x3f404285070156) (w 0x41c5f385a1071a 0x12405580230fba 0x41c2e5817a820f 0x73a083c035014e)) (q (w 0x25843654167898e 0x18543c68a411052 0xd1429e8b0901c2 0xb540c880db1356) (w 0x12405381230e06 0x7fc05580230d56 0x28bc10581670d16 0x41c5a3803508e6))) (q (q (w 0x2ac011834d0d42 0xd1201ac04901fa 0x95c06d87030a7a 0x29c0bf82d50092) (w 0x1c043188be68157 0x26c33c827f0a7a 0x1dc451785d50c36 0xf5c60c8c090fba)) (q (w 0x32083c0350092 0x10c4235853d0912 0x1a8410a8007005e 0x214053850707ae) (w 0x105a055c0ab020e 0x41c05380ab0c36 0x1b404d40ab83b2 0xd4055809b814e))))))))) (q (q (q (q (q (q (q (q (w 0x26c02440ab8092 0x1c0c0244035806a 0x1242d484a48093 0x4a024c0a700da) (w 0x3540a0406d8b52 0x2d1c3ee806b13de 0x29c1eb86a10092 0x12601a83a30156)) (q (w 0x3114035c0a50861 0x1240038037005a 0x214053850707ae 0x186c20b85d48093) (w 0x11a04dc0a707ae 0x13c218404780a6 0xb0c1158079056e 0x28bc12082150c66))) (q (q (w 0xf5c023868105d6 0x26c13f86bf014e 0xc62029c0351832 0x96c129843101b2) (w 0x1afc05383d7042a 0xd460c809b04fe 0x141c0248053169e 0x8ea03cc0fd010a)) (q (w 0x294218825517a6 0x28bc33c86810632 0xf5c0298b4f00f2 0x29c042850701fa) (w 0x26c13f80490d7e 0x1aa024c0351832 0x124003802d805a 0x29c042850707ae)))) (q (q (q (w 0x1242e382348093 0xd43508c190136 0x1aa024c08509be 0x59c62c8007005e) (w 0x28bc5a38675029e 0x1a84024866b1612 0x29c042850707ae 0xd601a81d90156)) (q (w 0x35c60c827f008d 0x28bc34083d71812 0x35c60c82288093 0x115439c405387ae) (w 0xa4a04dc41f00f3 0x13c06480cd03be 0x21b416c80730862 0xc9c48f821f0136))) (q (q (w 0x2684266841113ee 0x175428389970a32 0x1c62289a907ae 0xd4042851f129a) (w 0x148433540498092 0x1ce248810106da 0x26c15a8be510d9 0xebc1d6821f0c92)) (q (w 0xc9c156891f0aba 0x2534039896d021e 0x1a8460c804903b2 0x2684266841113ee) (w 0x1f741eb86e50a32 0xd44cb8c451352 0x1a04042851f0a0e 0x14c3804049945e))))) (q (q (q (q (w 0x175431d86791812 0x1261eb8a2f0092 0x2cc02782930191 0x10c45be864b01b6) (w 0x55c436805905b2 0x13e4cb8123083e 0x85c10f81271351 0x13c39c845500a7)) (q (w 0x13e4cb8183037e 0xf9422a88a11665 0x18c54f89c10e72 0x48c2f4886d0386) (w 0x13c458836d00e7 0x247c11489f70426 0x7644a680490416 0x141c4cb83d701ae))) (q (q (w 0x147c01a85191342 0x10442668c19010a 0x20040e18bb0809f 0x12cc4368a9f0e82) (w 0x124105891f009e 0x265c0ec894d0246 0x146428f89a10a0e 0x1334208803513ee)) (q (w 0x2c44584049810a 0x1242a4855b1612 0x13c25384a1029e 0x146428f80351342) (w 0xd44cb85a5010a 0x12604285070a3e 0x141c28f803508dd 0xeb4325404f810a)))) (q (q (q (w 0x26e0c1844f05ce 0x20dc13d82c70ef9 0x22c42b6857f1766 0x146460c85cb0136) (w 0x21428f8035009e 0x9ec1638b228137 0x1a0a052c56d106e 0x3ac1a382f10212)) (q (w 0x2944588341037e 0x1a8460c809b168e 0x2684266841113ee 0x137428389970a32) (w 0x147c01a804f136a 0xa341a88049010a 0x2d1c05285888137 0x306404d86790a7e))) (q (q (w 0xd402785190d42 0x148204dc0850a3e 0x306404d87dd014a 0x147c01a804f0a32) (w 0x9cc380409b810a 0x175433c861b0452 0x306460487dd145e 0x21428f803507ae)) (q (w 0x192c06d82e6814b 0xd4052861b0512 0xbc2053c0850a3e 0x2ae0df835b01d6) (w 0x247c16c8be90e09 0xd6c07582571092 0x26844588589037e 0x1cc4a640b3936a)))))) (q (q (q (q (q (w 0xaec16a86bf123e 0x15fc41b863101b6 0x29c114853d0166 0x133420889f71832) (w 0x141c4cb85191342 0x147c01a804f0092 0x2940ff809b010a 0x19ac5a3814e809f)) (q (w 0x13c1eb86a11612 0x233c0ca80c680e7 0x22c402c83b310da 0x6c40e181b90702) (w 0xbc43b0860f02aa 0x1a3c17c87950e7e 0x54a04dc12301c2 0x271c39f8c390fa2))) (q (q (w 0xbfc1a8878d0f2a 0x253409182dd0136 0x2c24070868f063e 0x27dc60c884902ce) (w 0x14644d084cd0822 0x26d40ff8507132e 0x147c01a804f030a 0x8341eb8049010a)) (q (w 0x4744ec409b85aa 0xbfc1d981cd119e 0x1cec39c8a411386 0x11c259886d156a) (w 0x29648f871d0726 0x253416e8a13156d 0x29e34783810726 0x1a3c39580a512d9)))) (q (q (q (w 0x1a04339828908fa 0x38410a861b0ba2 0x3f404d83771612 0xf5c0278185136a) (w 0x265c02481ff0d42 0x27dc28c89a10a0e 0x147c01a84cd0822 0xc644a640a5810a)) (q (w 0x6fc1ad823b05e2 0x29445885410816 0x17443398681014e 0x15ec30d80e11352) (w 0xddc10a8b0904da 0x2684266841113ee 0x7fc28389970a32 0xf5c0278185136a))) (q (q (w 0x247c02480fd0d42 0xd4042851f0136 0x128462c806a8137 0x2c2433580730cea) (w 0x26c0038037005e 0x13c042850707ae 0x18ec023871c806f 0x1cac04840478e02)) (q (w 0x233c45884b305b2 0x70c0dc81bf10da 0x2684266841113ee 0x21428c851f006a) (w 0x18cc159406b809e 0x2534114870118c6 0x354458835b05e2 0x442039c0e101fe))))) (q (q (q (q (w 0x11a016c541005a 0xb4085896d0452 0x1c02016c99700e6 0x1ac016863b0452) (w 0x133420889f71832 0x26d46228c090a0e 0x186c34086790ee2 0xdc517866b0baa)) (q (w 0x12407e804f07ae 0xb601a80850a3e 0x85c5c74047863e 0x42c479825d02a6) (w 0xbc41ad88b10e56 0x11c4a6812305ba 0x133420889f705aa 0x265c6228a2d0092))) (q (q (w 0xd43b889b50a0e 0x19ac07080850a3e 0x13c1eb8037145e 0xb6035802d047e) (w 0xdf201ac21b1685 0xab201bc5eb102a 0x1a844934047841e 0x13e2bf8bd08093)) (q (w 0x1852035c5a307c1 0x6a039ca691476 0x164c14340858662 0x20dc46f83488137) (w 0x29e193801a814b 0x1b8a059c38313b9 0x2502063c7cf093e 0x33c45940c9978e)))) (q (q (q (w 0x1d44a140cd86c2 0x2b1a067c9451282 0x23f206ac6530cc6 0xa2a06bc06915fa) (w 0x82c00d40d9805a 0x406138882881ff 0x25b207dc0fb11f1 0x75a083c1350272)) (q (w 0x87c1de410989a2 0x446016898a821f 0x201a09ac32d0035 0x69c0c441418e06) (w 0x1e343ca89c70e3e 0xfb4450899a82cf 0x270c278816f87ca 0x5ee3558aab104e))) (q (q (w 0x18ac24982cf1529 0x2e844cd817f9142 0x294c0bd865f02de 0x23d42778aab104e) (w 0x5be30084110d56 0x71c0bdcafb17d5 0x23d4167862b0b3a 0xe4c117853a830b)) (q (w 0x237c4d088f5072e 0x5fc62d80868323 0x19e4334818511ea 0x18ac35d81910e02) (w 0x6161688294810f 0x26420c8c2290765 0xc2c3578b6f11be 0x21b403a8862838b))))))) (q (q (q (q (q (q (w 0xccc00d41cf90ca 0x1fbc270830c8417 0x82106c3bf0036 0x1fdc10683bf1832) (w 0x83c02f8902841f 0xefc3fb820d0822 0x18c42c683e0841b 0x1ffc10682d50c92)) (q (w 0x7e42cd814718c6 0x20142c983bf03f6 0x165c19f41478ad2 0x115a0a3c3bf028e) (w 0xefc0a384a30b1a 0x7cc1f1414787ba 0x240c34a826f03e7 0x1fdc0a387f100ea))) (q (q (w 0x1fcc0a083bf0b26 0x51e1e28b891836 0xccc3ff84e10035 0x1fbc20687f70646) (w 0x200c1df80fb1832 0x1a5413781f311be 0x51c4b641f3877e 0x1fcc59f814783e6)) (q (w 0x7ee35e866483e7 0x1fcc0a383c50a8d 0x71635881c4841b 0x1cc20f9c01503e5) (w 0x164c1b5420f88ee 0x86e58381d68427 0xf7a115c3d503ad 0x12d4169410b8216)))) (q (q (q (w 0x72634781c8845f 0x9da0d5c4450355 0x12b412242358a32 0x9463558ad8848b) (w 0x81a129c39717a5 0x1a341b742078d36 0x2e634880b884ab 0x214a12bc3db0741)) (q (w 0x17fc0b042638c06 0x9b63018aa082c3 0x2a2137c6af07e9 0x72c0c940a98d56) (w 0x72e3488a468327 0x238a139cab303ad 0xe6c02642778d5e 0x1be0ed806e809b))) (q (q (w 0x1272143c40903ad 0x4dc0024289866a 0xa2e166801a800b 0x6a146c2d50035) (w 0xb5c00d4293863e 0x226044801a8563 0x6a03ec07d0035 0x8b400d407180e2)) (q (w 0x8ce119801a845b 0x6a104c2090035 0x97400d425b84b6 0x28e11f80a28037) (w 0x8ea11bc23f046d 0x8fc10a423b847e 0x23611f808c842b 0x83211fc23f0e39))))) (q (q (q (q (w 0x164c5f5825d8e06 0xace2268453088e 0x3fc2eb42b592da 0x7643ff42b785d2) (w 0x85c59b880311fa 0x175c0ff83c10496 0x1a40a383c505d2 0x28a2161c477100a)) (q (w 0xca4401896d0d0e 0xb0c3b4882d1142 0x852161c3c1041a 0x1c442eb82918522) (w 0x51c15a82cd8d2a 0x174215ac2c3078a 0x25b2148c5d70522 0xad410687030416))) (q (q (w 0xad42ff820a856b 0x114c5dc8beb014a 0x3743f78447089a 0xa42052c2b312da) (w 0x2141e281470d42 0x8de15782368567 0xea2157c2b308ed 0x17542f986190c76)) (q (w 0x3ec08b81c703ce 0x29428881f703f2 0x97440380750fee 0x1fc40a483c5028e) (w 0x14dc4b640fb855e 0xa44197411781f6 0x25b41e281470d2a 0x201a07dc11701f6)))) (q (q (q (w 0x25b410687030762 0x175c2ea86950c32 0xf140a380a503ee 0x207c0a78080822f) (w 0x51c2ba81e311ae 0x4740d9864e8103 0x45c3fb859b1182 0xd6c07d880501d6)) (q (w 0x660408019041a 0x200a040c2910519 0x254c2fd802b02fe 0x45c3fb86a90fde) (w 0x8bc05b86488057 0x1a4411828d096a 0x54c0aa81b700b2 0x47401588310e82))) (q (q (w 0x45c3fb859b1182 0x146c4b685190fde 0x2de07d88050032 0x7e42fa89b71005) (w 0x13ac25c83c303ee 0x209c1f989c30d42 0x45c3fb81470056 0x146c4b685190fde)) (q (w 0x16dc05b80e10032 0x1a842ec40198032 0x6412e88068057 0x25b4166820a8033) (w 0xf140a38019016f 0x50603a81408033 0x1fc408b87f7041a 0xf140a380b70032)))))) (q (q (q (q (q (w 0x138418e87fe8033 0x2dc00c8134816f 0x200c00c80fb100a 0x2de4b6805f11be) (w 0x51c05281f70bad 0x644b68309078a 0x762052c0b70fee 0x50405240b78032)) (q (w 0x29610681170fee 0x200c2eb81f70715 0x1fbc05b87ff09c2 0x1fc419e802d056e) (w 0x6408b87f7014a 0x51c1e280fb100a 0x2de3448c0e814b 0x7b407dc02d1301))) (q (q (w 0x6ac1a2411789de 0x55400f82fe826b 0x82400d401f81de 0x198c15140ef8516) (w 0x51e19e82ac8283 0x53e1ae8c0f0e29 0x7de46f83351115 0x27aa044c0890869)) (q (w 0x25fc4cb81f987da 0x8be2d388ce841b 0x97630c83dd0ba9 0x192a148c4c50841) (w 0x186459682a3851a 0x146422484a90356 0x12a430c82a2855b 0xabe22481aa8547)))) (q (q (q (w 0xabc4d485ff0545 0x146c28c82ad12fe 0x7e64e181f8855b 0x147444884e10695) (w 0x146c4d4851912fe 0x2b614c80ac8567 0xa66019821503b1 0x6540c78c370dad)) (q (w 0x19ac01880a103c6 0x1a8413f82990bb2 0x158c5e785e28063 0x17640ec86270b86) (w 0x27c14786471162 0x12a423c803105a2 0x28b448182ad10da 0xa8c270894d07da))) (q (q (w 0x14644bf851d1122 0x1a8414889971352 0x186428d857107ba 0xc6413a823a8063) (w 0x76420583b30a82 0x19cc340866b05b2 0x91c28e86a10bb2 0x854159409f83d2)) (q (w 0x25c04c827f013e 0xc4255809308f2 0xa8c270894d0c32 0x1a8414889971206) (w 0x1474448857107ba 0x146c4d4851912fe 0x166c0f289c08063 0xc615780308127))))) (q (q (q (q (w 0x11e414780330429 0x26625486190bb2 0x55204fc0231125 0x37a01fc03f0086) (w 0x16745f540a182ea 0x5d619b89a081bf 0x2faa0c7c5a71191 0x1262ce8b530092)) (q (w 0x304a028c0510479 0xb44bb41958472 0x5f61e9817c83cb 0x251407e816f12ed) (w 0x17f400089850642 0x2684043899b08ee 0x79207ec085066a 0x37a0b7c99b0bf6))) (q (q (w 0x1af412c828d1092 0x17ec4bb85fd11ea 0x64206fc0871336 0x1a0c29583470362) (w 0x150c37e82791192 0x261436f8241073e 0x2fac2e6861b0b92 0x21c06d863302de)) (q (w 0x1b2447a80fd1112 0x37c04741e988e2 0xa34325864903d2 0x8e6043899a83d3) (w 0x3f429842478bfa 0x37c0b7898f0596 0xa340f48649010e 0x29a0f4c6c7048e)))) (q (q (q (w 0x222446481b70a56 0x263c4c280fd073e 0x1b2404380df02de 0x7a42598867094e) (w 0x17ec11c40df848e 0x30f206fc0df12ee 0x23d40fd416f8226 0x1af41c441e98772)) (q (w 0x96640d8084848f 0x12213ac4770226 0x12635e84c50a16 0x206c55b821d0009) (w 0x169c46480851376 0x9d4024898501ce 0xaa417d80e1004a 0x29a441887a10e42))) (q (q (w 0x1a9c343899d05ba 0xd4427780871336 0x9662a84770292 0x179414b847f1089) (w 0x85c13d82010bce 0x158418c88ab0526 0x9c417c82db0cc2 0x257407986f705fa)) (q (w 0xe4c1a888f5133a 0x25dc14f8afe8093 0x179401f802d0f7e 0xa4c10b82010bce) (w 0xbe416d86610632 0x266c4ce895d05fa 0x1f6a01fc393010e 0x1b7c2d18beb0afe)))))))) (q (q (q (q (q (w 0x22ac13d82530cd2 0x261401f80e101d6 0x21c4cd88f50092 0x219a024c3510d7a) (w 0x6c40db8059087e 0x26140798a83033e 0x168c2808beb0216 0x9ec16382530dbe)) (q (w 0x201c46489671156 0x44c09f81450286 0x1db43908a530092 0x20c441488270e82) (w 0x1a9c34388f512a6 0x222435e80871336 0x5ea024c1d9004a 0x18cc2ce80e78b46))) (q (q (w 0x23d4141855d057a 0x18cc36f80e6827f 0x22ac13d82c704a6 0x20c4390813f076a) (w 0x222402489450d96 0x268c34388f5004a 0x1af4043899b0d4e 0x126258801a804b)) (q (w 0x38c02c8a3106b2 0x2fc27f8b790706 0x85c15083b30362 0x94400f8381051a) (w 0x26744ae89db0eae 0x1d043d086a70d0e 0x20c439080f11156 0x63a00fc2dd14d2)))) (q (q (q (w 0x266c00f80bf8236 0x1e9403940e7810e 0x2adc4dd80050406 0x1db43d082dd043e) (w 0x4ac53488310e42 0x169c4648085024a 0x13bc043899b133a 0x39c44482591112)) (q (w 0x1a9c53488310f42 0x1c32073c0871336 0x205c0d8801d159a 0xe0415d86050766) (w 0x189c23f82a705c6 0x10740878315061e 0x1b2c41887410f42 0x29c05f821f0d4e))) (q (q (w 0x257407384771112 0x21c4cd868711ea 0x17a4433401d8d7a 0x259430f88ab01cf) (w 0x4ae4a988310e82 0x26142bf83e11705 0x18c50780e106fe 0x2fac44485e910ce)) (q (w 0x22ac1ad8a32827f 0x23240958119027e 0x19a436f85a30362 0xa5c1298a9b0b4e) (w 0x1a1c4ce895d0476 0x254c41887210d7a 0x2224043899b0d4e 0x25940b780f08233))))) (q (q (q (q (w 0x4ae4a988310e42 0x2945f5893d0139 0xbac120859d0b46 0x2d9418c825305da) (w 0x23d42d383930d7a 0x2324089861e813b 0x3841bf8985013a 0x17a44338063141e)) (q (w 0x1a1c09588ab0b4e 0x1a9c4a988310e82 0xa4c08c88891336 0x21c35e832103b2) (w 0x169c1af409d8726 0x6c41d982d910ce 0x168c350813e8233 0x22ac1bf89850b3a))) (q (q (w 0x4640318aa3141e 0x20c43a082930726 0x266c35381d912a6 0x4ae04383211112) (w 0x28f401f81411309 0x1a1c1ad80eb01e2 0x20a450a87210eda 0x1d04427882714a6)) (q (w 0x266c35389531062 0x4ac433413f810e 0x51409f88ab0bd2 0xa4c08c809d007a) (w 0xe4c190888903b2 0x1af4012801d128a 0xd0a00ec9a30d0e 0x23241b385a9009a)))) (q (q (w 0x219c0318b79023a 0x1a1c09f88ab0bd2 0x7641c9899b0d4e 0x1afc14980fd1112) (w 0x22aa012c8f5010e 0x6dc0de88c91652 0xb444338a9105d6 0xecc16c82c7057a)) (w 0x2761c988f50362 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,11364333881070241357844),(2,17614015387373118663031096323856187396),(4,1491011),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496821),(13,792724804889280552),(14,9298167937671766016096),(15,304924240154662622168034524380059968675862),(16,8301998720051278274681),(17,2072663),(18,304924241331114186049634632839740692627462),(19,1013428127953821748),(21,1062973771169169572),(22,1745097),(24,1013429227465842808),(26,3434472669206327475009080086338762692630839302),(27,1012719580152844824450391343129),(28,1139527264964460596),(31,147288126473608197287297647138511761159875000471571021469220806676),(32,886458763716739102561779728391),(34,36573843357961518301224991),(35,9002857882568352759860),(36,6247417962993982495278223451398184),(37,69521536635569527590543520),(38,4989982850318530796942535959953552),(39,64382863906313925882445969),(40,609136020532996765651261833383),(41,1116958681976872999),(42,1892487),(43,64987179143083960426365063),(45,123707340038216),(47,2039880),(53,119861197578437),(54,119860458938503),(55,4381522934052627903213456376086673),(56,79723788034088),(57,4464580470439084851220),(58,123703179010133),(60,1265559327738216473),(61,1121517267924459716),(62,79723788017704),(63,62871559003799854209179781),(64,9003029029250065793077),(66,1253416),(67,15503982688),(68,7969930299079226761256),(69,963870386418819095),(70,7379382251952721133609),(71,14362288214),(72,5030552625516973389041000359534712),(73,614086265990512368583971119112),(76,604183051782099538499558875177),(77,2072801),(78,8264988122363581440025),(79,83571205922840),(80,7748474770410060284051),(81,1035927981531652137),(82,9798992004),(83,426024),(84,4464580474287509905446),(85,37782510923150869070585881),(86,4462645144827109580117484097339527),(88,117108525670452),(89,11437373171306787676191),(91,12544330956260646223891),(92,11363577188362450542621),(93,36573806464465124410597401),(94,32702415028987521927355516847590023453765615820804),(95,8265109671722013106199),(96,11363433064927097757716),(97,16711860310),(98,138546787024920),(99,3657466509564507952500820567272818978224357392),(100,9298113876332685008950),(102,1135023664799686749),(103,7896161326732369723446),(104,16979992738),(105,972894631258988692),(106,27808430027330176501858324),(107,255037713018322819097787834388),(108,139101711122484),(109,13893181616),(110,16711868617),(111,123153423343712),(114,1072091741169988442425332670500),(115,8264997132315709407248),(116,13758963885),(119,95118896988200),(120,11363757328498918924313),(123,2535563669436711720926666868187157),(124,16779108542),(125,138552760303688),(126,123155570753623),(127,11073388584),(128,13909259409475991150612),(131,9150553418602596302968),(132,12544308441011423191108),(133,8043753310768690602117),(134,138004548583588),(135,36574064795469738422902806),(136,136352931709012),(138,292170473846215003929512673288),(139,138546787311688),(147,1892518),(152,108202919607636518030991401),(153,11363464594522804396052),(154,9298199464524599902332),(155,548888),(157,69521167687169556727668870),(158,9150409306713055330424),(163,7859159749997756579892),(165,93091567993669817861349381),(166,299616552193082411114689667089),(167,8215217723767883932861630687264772),(175,15839387824),(176,15237474523479364001833),(178,7933005263191407755399),(179,420608613493348021315209816303284129079316),(186,123159798808672),(187,36574286151886227217129497),(188,118211795869897),(190,118761014763656),(191,127007955943586),(192,52291945368091361583186060),(194,1062952877763625100),(195,9297843639466133823521),(198,619027450555939875047811031189),(200,846773498512949408),(201,57127722438029772881797261),(202,609136020532996767301737037958),(205,7637807818416556556438),(206,8117414157133615939717),(208,287220224957082512602662354964),(211,93696104699462275607814171),(212,139101375791268),(213,127008224485581),(214,103915459944500),(224,1134975279509610535),(226,14362271799),(227,15503909071),(228,1387177408666705956),(229,25692699261630871540932613),(231,9150598488138068394000),(233,16979255381),(235,8322211925),(236,1499188),(240,9150598489233889042552),(242,123159597285448),(244,16980377696),(245,136353871921272),(246,138552828133500),(247,1139547609151111356),(248,123709756612761),(249,89619191332988),(250,127007486189744),(251,16710942744),(252,15237474523479363805209),(253,16980304034),(254,12819202169),(258,76473708738656877627703416),(259,1139537714150539464),(260,11611185192),(261,2039848),(262,846825948168123464490605076505),(263,8321925144),(265,15101165654),(266,774709854475821097),(268,562197647966791730944219014152751562432537),(269,1531271707766267929),(270,93696104699460626541699079),(272,2150190453584585897409895756611588),(275,9150485859658302169097),(276,12819202210),(277,12544222867120810532889),(278,96218475716648),(279,136353871233054),(280,123708548448429),(281,127004801294376),(282,1013427027905683616),(283,860287595594170409),(284,15033221216),(285,1035923583015108649),(286,1035927981531652230),(287,1116992773346992169),(288,102266259734690),(289,10330415394599534272529),(290,112710479126664),(291,139102650867874),(295,4300262072179287339365259423195158),(296,11437526291494960676886),(297,16779231407),(298,12544348973407935283220),(299,981903479512563845),(301,11074084904),(302,14295867556),(303,105014904504479),(304,126458199482487),(305,490934144717930540),(306,10330505473188882989061),(307,74357719596930154506879142),(308,26297272851903728098549785),(309,37480611392548597034950684),(310,4021795574921199894572),(311,113945095885355379520225302),(312,15384998935372755279892),(313,35062058885116633987358742),(315,31132533327436932286980103),(317,103915527094429),(320,89464532510094128935411720),(323,287228386387060127503889965081),(324,93092933377028929721114644),(325,11879686184),(326,1450024),(329,1499176),(334,139103657705574),(337,15101173800),(338,693321382779867144933582512148),(341,4612172453921891459101),(344,11879456808),(349,135255903576226),(350,12483698850),(352,10957910972519164846100),(354,569520428118585573870426202308),(356,7563953288127307718796),(359,15503597730),(367,8117364618637360734356),(370,13909308950171068211231),(372,2007092),(376,309511306171778702873188311060),(377,16980189372),(378,7181353014),(384,5030582340612753309935096401281144),(385,16980345020),(386,9335115465172194926754),(387,137455665529022),(391,1396149973036613654),(392,17979519752925893938920176139958621337340605253657371638693892),(393,15237402456538739040278),(395,9187446939181111500831),(397,1013426477813669960),(402,126457528705126),(404,2039860),(405,41211017331939319483696475488218448020),(407,16711360564),(411,2040024),(412,127008694149282),(413,9150598488138068492316),(417,846778995399975069),(418,1135026966690889852),(421,136347495350324),(423,4021755042524284944400),(434,1139527814586032285),(436,68009973514660070887989272),(438,12684861492),(441,16980345005),(444,32039670540121858879045636),(445,65289410570969868984828037),(446,15089733919008555704326),(451,36574286156389827314376726),(452,139104731242658),(455,15680655811084628074534),(458,765084727490359031492979949588),(462,13154754724),(463,13691510880),(467,14362280022),(469,68010121097625910757654649),(474,93091900341310668878880793),(475,2804229396311381688324),(477,12618104421206980812825),(478,36574064795469738422878230),(486,255041945365640239257001074710),(487,1459212463857246212),(488,8486515701484524347494),(496,119861063303365),(499,99135754568063921825587208),(503,262474421489152474352848510994),(504,1753174),(507,12027664488512367419398),(508,6715299436706505596949),(509,16711950489),(511,1139533865390080096),(512,9298127371192272715900),(514,138547525812326),(515,127008023109798),(518,16711868629),(519,200118431744044),(524,9335115477815370580130),(525,99135754595081671299113028),(527,84628386433217748785111057),(533,1139544860908699810),(535,9150553451591300604024),(542,37782510923167361879416857),(543,7563957791726800871560),(545,15053020595190753755202),(549,123709823844497),(552,137454927274174),(558,5679698671254388260722213331869718),(560,299617156656100303720688066582),(561,1531277205459083284),(564,13758759076),(567,139104865665144),(571,1253428),(573,108211478896886720404004943),(576,8043699260974079082520),(582,38219645829515324900525405569062936712),(585,127007955992776),(609,29319587400947447055491097),(615,138552894808188),(617,1531274456545656852),(619,138555176222744),(621,16711852185),(624,3800421132487614603289),(627,604181237950603191449312477208),(630,1693419988264484949),(633,188022327394326),(635,46528091514915948631836379312331939865),(636,227054990180374),(637,16980287645),(639,299616552193001333677013278740),(642,9297843628468399939605),(647,170158797699017585292819413457461854806020),(649,309503145738019844644566908948),(651,9298167940976811319452),(657,977398225181523992),(658,37780887443024900887068680),(660,2535449769885858562826891715330068),(661,35666521794935493648179225),(662,15168020532),(667,16711360552),(668,12986944727088527310875),(679,1130524467044843668),(680,1535784103621312585),(681,36573843357952170841579545),(687,31133049971381735164026905),(699,9298127355242910785559),(706,343040685466027991641699281211697637982344),(722,136347764326487),(725,139104932585634),(732,2072764),(735,15503646882),(746,15839297700),(756,104466222391441),(757,1012719580152844817852717539348),(773,15237474523479968129046),(778,11363739315200122454036),(783,10330361345906179227665),(785,711652309847171095),(795,1117016416673063032),(796,71334740861516989099909265),(808,15973351597),(819,99136381680793537099407385),(824,9113547359708362563741),(834,16711868569),(858,16711950549),(864,1013430876733251743),(871,257515709381291294091886362632),(873,9039760383413524357277),(878,108211478923908868997832777),(884,113646406426018295895629848),(887,108211479504873220928626761),(888,1697904892972556313),(892,11363577188362450542617),(898,18135842811238431282331656),(901,1751936540138848260),(902,1769950938648330244),(903,1787965337157812228),(904,136905037201604),(908,3514711),(911,3514653),(912,3547445),(913,15237542059880044871702),(914,40878426359450087458611458900663386260),(916,13909259409475521249300),(918,123157584019496),(922,1030041071399455274237604077588),(927,3514649),(928,3547417),(930,3416349),(932,257515709381291294091886379016),(933,3547421),(936,9150287705672744869909),(937,19608222563471558884526943829047427094),(940,1008927826928844958),(943,9150598491985956544632),(945,1013430876934242449),(948,3481897),(950,3547433),(951,1769972931565568044),(953,1783483730447679532),(955,1819512527466643500),(961,136353133355128),(963,123709353959581),(964,9150233644883486449689),(968,4612068869479248314397),(976,3547447),(978,10920940888539839766533),(980,84628386289094863456772113),(981,31133049917338539434254358),(983,108207678867607536974618697),(993,12581147876616525348872),(994,3481929),(995,3514697),(999,14610298737421724516418),(1002,959367336615452819),(1003,10330613570575056158737),(1006,13758963876),(1007,136354543009912),(1008,3514709),(1010,15503909065),(1013,3210102794234831880214),(1022,3514721),(1034,10330568516987066195975),(1037,93696104915636158239940630),(1038,35666521794940442994188313),(1042,12617769105),(1051,1117012568181407864),(1052,1860034478551121942),(1054,3416445),(1055,15973753037),(1056,139103322144852),(1060,13758963888),(1063,10330415394599735599109),(1077,2150190453584401461496005454520324),(1082,136354542321694),(1105,262470492037476332793191841836),(1111,136350113136736),(1115,9150598491986426708088),(1129,16980222109),(1131,1013428677710028960),(1133,14647106643980540108804),(1135,2040039),(1141,15503827106),(1147,990910129817288852),(1150,89464311009554755215458329),(1151,27808430103891370167140360),(1154,900803498021822473),(1171,9002984002601856114836),(1181,13909308950172276285465),(1189,1837514832556367876),(1193,1693419988264484917),(1194,1062973771504853198),(1195,136904365940932),(1199,299617157098853683939135242248),(1201,4612077878327770497053),(1202,299617156655902133792211673110),(1204,12818235422),(1206,1116972980930379896),(1214,15385579916768794263572),(1220,1932109117167149078),(1231,2150098843603716459575852614696964),(1241,10330316306611169271816),(1243,1540287703248683081),(1244,1540287703248683087),(1245,11363757328498919055401),(1246,126456051982423),(1247,3210048738393241862164),(1248,3210048738393241862152),(1249,3383639),(1251,3383607),(1252,2547993),(1253,292172589650934328110566522900),(1257,5111771402567281864138860839272596),(1261,11437512784544503603222),(1263,139104932954332),(1265,10921395840067563757606),(1266,139104731390142),(1272,9187487472685860585624),(1273,139104798736604),(1274,1139547059529613432),(1275,977347095474798616),(1276,977347096280104984),(1277,139104597278908),(1278,1116981226327769118),(1279,299617157098853675141968347156),(1281,10268639272),(1283,31133418915280303409061913),(1285,139104932700348),(1287,299617157098853675141968330760),(1290,3416405),(1296,83570937102360),(1299,99135717629532080812924953),(1300,1693419988130258985),(1301,7969952819276588228756),(1302,136354877857879),(1304,3456759802610970293228846808983953707041439748),(1310,2454463750953809491419386186244116),(1311,9335169512215812751480),(1312,3416373),(1317,9297843613625530097688),(1320,96767761178685),(1321,3383655),(1323,2352987320682783589940046306942996),(1324,1117016416337518712),(1325,703187724824897537175839735820),(1328,134155586904269),(1329,1121512861085368344),(1332,1693419987324559413),(1336,11363716799950899028004),(1337,15503900872),(1339,138555176222774),(1341,12544222866021097578525),(1348,1071986467445186736),(1353,3210048751039504760857),(1355,3579060201952221798408),(1358,15973351505),(1359,10330613552982870114321),(1362,11363937490076401287193),(1363,10330316308810393894920),(1365,13872496543860580065321),(1366,11363577184513824161817),(1368,12544348966810663755796),(1370,10330613552982870097937),(1371,11437445230550093045801),(1372,11363757328497979400217),(1373,257506036793998641153001570312),(1377,11363757332347545362452),(1378,16443621559),(1383,10330559516384881221654),(1384,10921215611965601529864),(1386,819741999438700567),(1387,9298194951023394496617),(1403,118207701319704),(1405,15973589168),(1409,108203214782563847118676038),(1416,35667591737635661448134676),(1419,136899398647832),(1422,287233222348656069942127542292),(1425,113812943798447),(1430,1035937873579024425),(1431,138552693170293),(1436,103365905481887),(1437,129757473218736),(1438,1139528367697477686),(1443,134155586871497),(1449,9076770979996205965462),(1454,10330505466592283009046),(1460,103365905473693),(1463,136353804632183),(1468,299617157098853675141968347144),(1469,138552894521374),(1470,15503851696),(1473,9003002018100078477460),(1474,99135754491495030974652441),(1479,10367601624420723245078),(1484,93696104699460626340372505),(1488,108202698242201285109932073),(1491,9335169515514481582200),(1492,7010555477212431384733),(1493,104466222407825),(1495,465525886210939919018184838516080050905092),(1496,1585381974309830688),(1498,9298059812248247607377),(1500,16711950551),(1501,18740379517029239962648584),(1502,118211727753246),(1508,19948899517284195091136516),(1514,16980287693),(1519,3210116305032505925652),(1521,215511728767022),(1526,16980590812),(1529,12986944727637813362705),(1535,262470492037476332790507159556),(1536,871584746370926599053939122208),(1546,1540287703248707606),(1549,16980394148),(1551,15200585535083281694728),(1554,954848886466486293),(1557,9003002018649834406021),(1561,15237474523478155927574),(1563,1022421581635739802),(1564,11437373172956055117849),(1565,93696104730988573517668377),(1573,9335169515514951745656),(1575,1855549574849921128),(1579,138548733771830),(1593,16980344989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611504 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de4455806301cd 0x2054012811312ca 0xa4c4188741013a 0x1a1c1c981d912a6) (w 0x2224043899b0d4e 0x30cc413402581fa 0x48c00f86cb014e 0x1a9c3438025128a)) (q (w 0x3f444480871336 0x961f681e4803f 0x1a9c34386cb0de2 0x44c280871336) (w 0x2764d180fd1112 0x263c04e872d1289 0x39e0f480df003a 0xcaa012c02509e5))) (q (q (w 0x18cc1298ac50cf6 0xe7c455857f04f6 0xfc46480e101d6 0x1b1c0128113023a) (w 0x44c286a711ea 0x1d0435f801f06a2 0x270c41887210eda 0x266c514882714a6)) (q (w 0x263c07e8889010e 0x251407381d90d0e 0x268c00e898f013a 0x28a2000c0df03d2) (w 0x7ca00ec68b0202 0x1200fc00b0022 0x9240218201024a 0x189c15c8131021e)))) (q (q (q (w 0x294c3b686410c96 0x1e8455b821f104e 0x1a2c35586cb1062 0x8c0fd808e804b) (w 0xfe0008703003e 0x253c43783930bd1 0x6e407984ff156a 0x7b42d388d10d12)) (q (w 0x1dc02b4043899a 0x2d45da80578146 0xecc2f485b5058e 0x206c55b8381034a) (w 0xc8409c81dd129e 0x1d043fe80431126 0x28a4418882f0f42 0x169c46886890bfa))) (q (q (w 0x26ac35384cd03da 0x1cec520861480ef 0x2b3c1c1838504d6 0x6e408d8a570342) (w 0xb7404288930a0a 0x26c403b8293129e 0x169c46881830d12 0xa4a03bc4cd03da)) (q (w 0x20c44a787410086 0x224c28284ed09fe 0x7b42d388d10d12 0x10e4d586a7099a) (w 0xecc10f83810151 0xc840ee8085129e 0x26ac03b85b10086 0x5344a740778e06))))) (q (q (q (q (w 0x1dc043c0c503b2 0x169c468868915ae 0x1c0c4c084cd03da 0x129c256886f00aa) (w 0x1de38184450c96 0x2762ce85a30025 0x272051c59d0025 0xfc26681ed00ee)) (q (w 0x28a03bc0010e06 0x1c0c26681ed0c32 0x13340f680770b46 0x1de0008703007e) (w 0xc844af821f129d 0x1a2403380870086 0x6ec4d585fd0d4e 0x13340f685a711a2))) (q (q (w 0xc8409c8056810f 0x257c0e0894e80af 0x224c021806303b2 0x6ec043898100ae) (w 0x21bc05a86a70bfa 0xaec16c89ab0c62 0xae414682c7059e 0x234435e868900ee)) (q (w 0x7c26681ed0b4e 0x10e01f80010e06 0x15e30c8a890bb1 0x16742d18afb0025) (w 0x10c13d82c70c66 0xfc26681ed003e 0x2f22021c0010e06 0x134c05b83570796)))) (q (q (q (w 0x1cc4148a1504e2 0x2b5c05380f514d2 0x22cc066803d12de 0x1334149894f1302) (w 0x1674203826680ef 0xa3403b862b0466 0x1de26681ed0d7a 0x1a2407681bf1479)) (q (w 0x267c18840878c02 0x29ec05b894f0cbe 0x285452982030642 0x1ca41ab83530f42) (w 0x744188829104e 0x83c44980f51556 0x1544d586a7010e 0x25bc4c080770c02))) (q (q (w 0x133406681d71362 0x10e41fb40779166 0x8841db87bd0bce 0x134c05b870d0cbe) (w 0x2854529820314f6 0xd4c41488270e52 0x3d400e8a2906ae 0x762fe86a70d12)) (q (w 0x167446889e300d9 0x253c160811b043e 0x76407681bf13fe 0x1a9c2fe801d018a) (w 0x26c44b780551356 0x10440eb8689007a 0x28a00ec4cd03da 0x7414680db1092)))))) (q (q (q (q (q (w 0x10c06688b300ee 0xfc38184cd03da 0x214449401d8002 0x2dec08d8892807b) (w 0x8b402882510a16 0x253c26286bd042e 0x21bc0a68b7a8087 0x21bc1c085e880a3)) (q (w 0x2da4468814d1876 0x29c407583511166 0x20c439087a100e6 0x1a2c2fd86a70d96) (w 0x6c038805080db 0x23c021806d03fe 0x253c41887a11276 0x21414986cb1126))) (q (q (w 0x177414680a70d16 0xb44c085fb0d4e 0x1c0c2028703131a 0xdc427894a8087) (w 0xfb45c28a270b66 0xdc190809e806f 0x20bc22c87410f8e 0x168455580131062)) (q (w 0x17f4353870303b2 0x58441340518b52 0x13841078a6900db 0xb44c08051129e) (w 0x25bc4688b7b07e2 0x10c2fe8703131a 0x83c0228c5680a3 0x281c1f685fd013e)))) (q (q (q (w 0x15fc47b404587e2 0x168c009807387c2 0x38407588b30b3a 0x1de4c6868b147a) (w 0x2de439c86530e45 0x253c10f811b08ba 0x6e4034807703b2 0x26040d185fd0d4e)) (q (w 0x145c040864680ef 0x138c2e18627020a 0x2e840988619124e 0x253c00983e107ca) (w 0x16745a9850314a6 0x142c09c88270642 0x1dc10788931556 0x260402286bd098a))) (q (q (w 0x263400386a1005a 0x1544d585fd0d4e 0x10c02a89ab00a2 0x401f8703003a) (w 0x253c03680fa800f 0x763458a290642 0x744d5802d02fd 0x263400f809f041e)) (q (w 0x104400f817e803b 0x1f1c01b81d88087 0xde418882f0e82 0xdc022caab03b1) (w 0x16a42d0834508b2 0x1384503894f11a2 0x25bc30080431356 0xfc1f8801d0d52))))) (q (q (q (q (w 0x263407d80010e06 0x760008703007e 0x206a01bc0fb1319 0x253c0ca87a10226) (w 0x2aac09d850b1062 0x1a9c208820f1126 0x68c27b40439356 0x20c43a08b7b00a3)) (q (w 0x1b635e80430822 0x23445cc89c900a1 0x28a432985a700ef 0x1a9c208821f00da) (w 0x1b635e80431356 0xc62022c6a70089 0x153c33782530476 0xd142bf83dd1706))) (q (q (w 0x3ac2d1859d1166 0x56408980e103b2 0x1af446881b908ba 0x20c43a084cf0726) (w 0x1a4036894f008a 0x104435e89ab0086 0x11600f85be8087 0x271c32981c11731)) (q (w 0x1440dc873916f2 0x180420880690d56 0x168c0d5800c80a3 0x44c02888930802) (w 0x2d4c09a406d96f6 0x20626288930a16 0x1b4040811b00a1 0x1674022894f16f6)))) (q (q (q (w 0x1af44c680370086 0x401f8703003a 0x2bec1a2401d800e 0x7c16780378b46) (w 0x13340f6862b0b3a 0x92c033886e8087 0x260432381ff095a 0xd14424861900ae)) (q (w 0x1c0433486790b46 0x1af400f82bb0b3a 0x18fc0e58024808b 0x186446883b31302) (w 0x169c0ee827b13c6 0x29ec2ce88b3068a 0x18cc31885e50cbe 0x294c1c080450c4e))) (q (q (w 0x209c054876d142a 0x28a410f88311052 0xb7402189ab0bfa 0x224c190894f0d56) (w 0x1a244d8801f041e 0x9626681ed03ae 0x17f410f85770779 0x10e313862b1356)) (q (w 0xaec01bc59d006d 0x7b435e801f0086 0x16741a24043899a 0x21bc16c884901b6) (w 0x28a44188741156a 0x3cc00f85bf1356 0x13340f6868903b2 0x283c0dc8b7a808b))))))) (q (q (q (q (q (q (w 0x3cc2df89ab0d4e 0x13340f68689003e 0x1144c081d900d2 0x17f42df89aa808b) (w 0x94021894f008a 0xfc381801f003a 0x18ac01b401d8002 0x283a012c1ed051a)) (q (w 0x61c03280a701e6 0x186432584ad10de 0x2b5c2ce85a3068a 0x7b4344828d1302) (w 0x133401289ab0d4e 0xa3442440258292 0x13342ce81ec806f 0x10c01b83448087))) (q (q (w 0x96012828d01b6 0x23a01bc02d15ad 0x1c0c091811b16f6 0x18ac11e80ee8087) (w 0x1cfc0ab80590ca2 0x7f41cb89db0f3e 0x253c355828d0702 0x19407d40458526)) (q (w 0x22cc13d85e910de 0x18ac01b846116f2 0x1aac345801f0c66 0x254a028c293129e) (w 0x26ac01b81171276 0x167436f83f108a2 0x192457d8485068a 0x1aac146804500a2)))) (q (q (q (w 0x2bea01bc293129e 0x20941a2827b0c66 0x22cc46885a90b42 0xdc0df81870372) (w 0x7c149894f0086 0x944c68149051a 0x1c0c01f8007003a 0xf400e80a70002)) (q (w 0x4381803f003a 0xc0c17982068003 0x1e06886170832 0x23c00ec5930001) (w 0xec10a401f8046 0x186c145864a804b 0xee2cb8492806f 0x1bc4365403d8b26))) (q (q (w 0x26ac270894e807f 0x5c00980188087 0x1bc44424045801a 0x33c03a83ed0d96) (w 0x74047826107a2 0x4042868b0b5a 0x261c03a821280a3 0x402885fb0546)) (q (w 0x2312028c0010636 0x25cc3d5812d0b36 0xf44067807505ba 0x16b4028801d011e) (w 0x17ec01f40518002 0x1d44b9888507da 0x23c13083d1019e 0x14423b8b2f003a))))) (q (q (q (q (w 0xfe00f80010b5a 0xa8c022c58d0089 0x2ea2028c0010b2e 0x1944d9405783c6) (w 0x25e444588cb10d2 0x1b602880a680cb 0x14740f388d70089 0x166c56a84f8808b)) (q (w 0x21f449f894707da 0xfc02286cb104e 0x1b4596868b011e 0x20600e82610002) (w 0x232c043c0b30431 0x26ac4d289791116 0x2042cd86231036 0x20c441387a10e42))) (q (q (w 0x7c2cb80450d96 0x74130808f007e 0x1a2c0368b2d0002 0x187c1dd80c68103) (w 0x11ec2cd88bd15aa 0x1f1c513866708b6 0x20bc3a089c314a6 0x28a41f68831104e)) (q (w 0x21f449f89470d0e 0x7c2d68949129e 0x98401f84cd0012 0x11dc0368b2d0002) (w 0xfe00e808f0102 0x9bc04ec59b0c45 0x220c374821f07da 0x27e59680011116)))) (q (q (q (w 0x230c34382e50d95 0x28e00f84e11302 0xb64456836d0765 0x2de443481b10366) (w 0x232c3438069029a 0x166c05189ab12f2 0x7c01f809f0246 0x1b4596800104c2)) (q (w 0x74047808108ee 0x271c3438c4e8147 0x87c270830f1302 0x26ac34383868153) (w 0xfc04f86230152 0x11dc05183810732 0x9840368b2d0102 0xfe00f801d011e))) (q (q (w 0x5c009800d0149 0x2df457d84a3001b 0x4e315858d051a 0x5e000803d007d) (w 0x6201ec5970019 0x191a01fc00b0022 0x270c52986190dde 0x9841e88aab104e)) (q (w 0x1b45968593011e 0x165c00684a900b6 0x20600080170b1a 0xaec4e18a530ddd) (w 0x1d455588ed104e 0x164c047826107a2 0x16c040828d165a 0x20600080170d7e)))))) (q (q (q (q (q (w 0x19a42b883dd0131 0x5401f40998cf2 0x22b42a988ca807f 0x18cc36e80571116) (w 0x27e01f80010c4e 0x294c04f80990e01 0x2cb455588271386 0x9842cd805b00da)) (q (w 0x2042c9808f008a 0x16342cb800d03b2 0x400b83930d7e 0xc640898064813f) (w 0x270c52982170dba 0x20c4413895f0e82 0x2aac48282eb0c4e 0xb6415e82bb165a))) (q (q (w 0xfc04f82b9051a 0x1142cd808f04c2 0x76434580810b26 0xe4c2cb86bf00b6) (w 0x20fa00bc001002e 0x165c00680170c56 0x2e200bc0010b1a 0x52c5d7404586b6)) (q (w 0x2064db86630982 0x271c00d821704a1 0xed4292878d00b2 0x16c000409f85ba) (w 0x222051c0170822 0x12bc19c85270096 0x164c0478075110a 0x1202025c001002e)))) (q (q (q (w 0x8d4042828d0b1a 0x5c000803f0096 0x9441c7879c8097 0xeac10f85fd025a) (w 0x7c42cb83d1118a 0x33c44283390b36 0x23c03a803f0b5a 0x12c00b85930146)) (q (w 0x163401e404b8002 0x4025803d846a 0x1bfc02b404b802e 0x425786490c66) (w 0x173c2464089802e 0xbc412d81bd039e 0x3094127835b013e 0x33c09180890676))) (q (q (w 0xce4146805b1676 0x16b4363898d095e 0x1d401f8411003e 0x42c9808f0096) (w 0x2ec0674089802e 0xce402d809f87a2 0x23c025803d0112 0x104400085ad0b26)) (q (w 0x8c201ec03f002e 0x27c1b4404b85a2 0xce402d801d011e 0xfc00b84110b5a) (w 0x144000803d03ce 0x261a01ec017005a 0x33c03a833902ee 0x7404783690042))))) (q (q (q (q (w 0x42d6806d00b6 0xf423b80170822 0x5c016801f165e 0x5e07e898e8003) (w 0x98a00ec61d0019 0x1674006401f8446 0x16842d4800c8043 0x5e00b8888807b)) (q (w 0xfe2ce81c70019 0xa34315805195f6 0xba40d6804680b7 0x1b636887ce808f) (w 0x1560938055046d 0x32044c2dd1375 0x23e315858d107e 0x20603483e70101))) (q (q (w 0x1f40cc81710031 0x10fc2bf809700e2 0x4405240198562 0x2a9a005c0150016) (w 0xf8447b40118236 0x1c60ed843e802b 0x19e431a8a610019 0x7aa03ec64b0c86)) (q (w 0x6ac41b409f97aa 0x277c2ce801c8147 0x20da00ec5490b46 0x168c2ce83011456) (w 0x139a052c507085e 0x28a054c1050d42 0x9438840a3838e 0x185c5f686791836)))) (q (q (q (w 0x2d62c989a0804b 0x1f2012c3730049 0x261a03ecbed0c2e 0x221205bc9ab0aaa) (w 0xd6409940bb9496 0x1ec2ce806a818b 0x1ee18b8bbc80d7 0x169c03d855500ed)) (q (w 0x32416e821f0d5e 0x2dc02f84110646 0x1de105840d11be 0x7403b806b0175) (w 0x14240ba401d8a92 0x1a405f811480d7 0x87c35780dd12ee 0x266c191894505ba))) (q (q (w 0x1de44480f311be 0x7403589850416 0x1ae2a48c72803b 0x1b6c1f084850609) (w 0xc0c30b8bed0006 0x1cec520800b0a92 0xb44bf806902b2 0x1ac45881bf01d6)) (q (w 0x1ee00e88911342 0xa345f686db00f9 0x152403ec00b0856 0x22c203dc07b0d3a) (w 0x1ec4c5855700d6 0x7aa035c01d1342 0x25c056407b91a6 0x2b600581cd095a)))))))) (q (q (q (q (q (q (q (w 0x9742438095096d 0x82401b8643052a 0xde14683710c36 0x64205bc6eb0e09) (w 0x1a0413d8241031a 0x544aa86330df6 0x16742d1861915f6 0x29401b822903d6)) (q (w 0x228a01bc00b051a 0x144c4e58355070a 0x2ee08d844306fa 0x2ec1be83590a25) (w 0x89a05dc11b0886 0x1d2205fc059048a 0x9dc05d83e9092e 0x6e416e811b0d5e))) (q (q (w 0x156c01b88b08177 0x1ac4da85551316 0xde00e85491342 0xbf431386570179) (w 0x290452987010b86 0x1ce41c9802b021a 0x80410186eb0e76 0x2dc0ac894d03fe)) (q (w 0x544d480e10176 0x26b41ee86190146 0x15342ac868f12d6 0x2944bf80690d7a) (w 0x6e42a485551316 0x156c45885a7119e 0xdc0f5859d0b46 0x268403589b51122)))) (q (q (q (w 0xb3c57d4015803a 0x17fc4d4862b007e 0xdc052897f002a 0x15542ad898b1162) (w 0x744d0806b136a 0x21b200ac00b0a92 0x164c00a401d8c72 0xf840838b52802b)) (q (w 0x262c2918c2b09c6 0x19ec36d88b10aae 0x185c5f6837513e6 0x1524277869b0606) (w 0x268400a89b50292 0x22c426280a88057 0xac2aa855b1316 0x5242a484ef1342))) (q (q (w 0x5419a8593002a 0x12fc25e83ee802b 0x1f430b82048057 0x7ea01bc69d051a) (w 0x46c117403f8016 0x1a3c1ad81a100d7 0x3ac0df803f136a 0x253201fc2dd1162)) (q (w 0x268401f807d8526 0xe0451f403f9122 0x2a608d81b91396 0x2de07980371315) (w 0x2a4357805b1351 0x2dc46985a7119e 0x1f444889a1007e 0x15fc2b6800c8153))))) (q (q (q (q (w 0xd541ac8772816f 0x6e45f9897e8177 0x15fc00640bd90da 0x29605281790b3a) (w 0x262c47f8029029d 0x2f400d80a500b2 0x2e640ff8217044a 0x20042f4877705fe)) (q (w 0xe145208a15138e 0x1cec39c87410702 0x272c1a8835506b2 0x26b400a851302a6) (w 0xb74347828d12d6 0x26a4357811b0372 0x200405e401b80b6 0x46c43687d70e82))) (q (q (w 0x2bec0f5402992fe 0xa342f4827b0c66 0x13c0f5405b8016 0x77c02d822906e2) (w 0x3cc4c580a50052 0x233c00a801b01c2 0x268444885a70016 0x1f405489b5007e)) (q (w 0x2eac1c8823e8037 0x198c55281a88053 0x9c426a83c706a2 0x27c4c586910986) (w 0x1cec50a8a41002a 0x3ac0df806902b2 0x179c1f5870a807f 0x17fc435881304da)))) (q (q (q (w 0x233c4d4840f02da 0x1bb42d385bf08ce 0x19841708203129a 0x6240c586570cba) (w 0xd6c0788ab91586 0x30401f89b50d1e 0x1d14520883d14a6 0x1a40ac873b0e72)) (q (w 0x25ac4d6801512fe 0xfe00580eb037e 0x192c13884b30e69 0xbcc30b80d106a2) (w 0x54016898b0016 0x6c458803f01d6 0x7aa027c8911342 0x21b416c805b9092))) (q (q (w 0x9c4052c73b156a 0x26d41ad802d1316 0x6c00a803f009e 0x224445880eb1342) (w 0x125424d801c807f 0x16d42bf861907ba 0x6e44bf801503d6 0x224401f85a7119e)) (q (w 0x5643a088011342 0x6e400d897f00d2 0x268444885a7119e 0x7ac2ce8072803b) (w 0x74070803f0b46 0xc0c0af8ba6803b 0x2c1ba861701a2 0x1ce2f48c00809f)))))) (q (q (q (q (q (w 0x143c1a8894d0726 0x1d041e582711002 0x6e415288ff0e76 0x13c4da85a7119e) (w 0x5400e898b01e6 0x1a44d0803f135a 0x76448801b12fe 0x2ab40ff87dd03d5)) (q (w 0x290450a84d50cc6 0x2940798691002a 0x2244016898b01e6 0x6e00e801b1342) (w 0x90200ec00b0451 0x2c12f403f8016 0x296005827a809f 0x23aa054c00b0575))) (q (q (w 0x2c15e40bd8016 0x31e00582ce8183 0x16aa064c00b01b1 0x2c1c440cd8016) (w 0x3460058304819f 0x16fa06cc00b06c9 0x2c16f40df8016 0x1be005806e81cf)) (q (w 0xce2076c00b0325 0x2c1a140ef8016 0xe6005803881e3 0x15a07dc00b0321) (w 0x2c12340578016 0x1e005800681fb 0x280c005c5930035 0x179c1f483788037)))) (q (q (q (w 0xf2c1e4865f0082 0x1e543f084d314f6 0x9c405c879b1016 0x10607a86af05ba) (w 0x274c07081670511 0x26a435780150d42 0x524291859d098a 0x27c4da835b09de)) (q (w 0x2c2d388cf036a 0x6c10f88b11342 0x69a04fc94d1352 0x1194142816b003e) (w 0x1f8452d818909a6 0x1e541ca879b0e3e 0x1a44357804504e2 0x7e1ad81b501ea))) (q (q (w 0xd441ad85b91369 0x6c10f85ff0082 0x544d4809f1316 0x26844bf88b1135a) (w 0x31c0284041929a 0xc8402080458c56 0x106a020c5930016 0xbc10a4051892e)) (q (w 0x20dc07487dd02fa 0x145400d85a30b3a 0x7aa017c00b0082 0x58c16c804180e2) (w 0x1e7c3fe85b4813f 0x1205cc1bb0936 0x1c8412580890406 0x4942da88010eda))))) (q (q (q (q (w 0x2e455b881b043a 0x17fc033849b0376 0x1635782dd043e 0x13bc002809f10d9) (w 0x233c0a489ad002a 0x2c190894d0b4e 0x27e017807b136a 0x1be39284cb00dd)) (q (w 0x10205cc15d0081 0xb6405c806f02b6 0x26d404f800510da 0x233c190894d00f6) (w 0x77400d86bd0b4e 0x5244d6801509de 0x25fc4d4802f0016 0x5740be401b9342))) (q (q (w 0xfa020c00b0a2a 0x30457d80e90c66 0x5944b684cb0142 0x16741bd88370082) (w 0x2c0ee85150b46 0x95a017c01b005e 0xbc08380830b3a 0x164c005801b0a2a)) (q (w 0x1f0c269400b808a 0x294c58184d48037 0x104c39d8739142a 0x2e12017c8ff02b2) (w 0x28543e284d50056 0x1a400d873b0e7a 0x452015c02f0037 0xac0ac402f8236)))) (q (q (q (w 0xc5c462402b80d2 0x106105800a807f 0xafc101814f0f09 0x9343f082810536) (w 0xe5455b8ab511fa 0x1e6c39d87670f2a 0xc2c00482710df2 0x1a408a811f0bfe)) (q (w 0x1a3c357821f05ba 0x1ee206800a80df 0x23fa041c0fd03dd 0x232c0dc850f0796) (w 0x251c4c380f31356 0xba04fc069134a 0x23440e082dd0d5e 0xbe4c68a770a0a))) (q (q (w 0x189c00d80a91539 0x17fc034802b02b2 0x7fc3b488fc8037 0x186c55b81850f3a) (w 0x17a407d8381012a 0x6c40e1885105b2 0x46c46688950036 0x1bc08a835106b6)) (q (w 0x87c357803f01e6 0x17c03486b705ba 0x952015c68f0b4e 0x6c39d8655142a) (w 0x22f41fc81b902b2 0x1a3c01582f51282 0x20c2d3809f005e 0x1adc46f84ef0646))))))) (q (q (q (q (q (q (w 0x8200dc05f00d2 0xae2d180fd1416 0x7fc1e3839d01f5 0x9c417f84d306a2) (w 0xbe3488a41142a 0x18cc32481a51761 0x206c1c085e9014a 0x1abc3cd87fb156e)) (q (w 0x168c010406f85b2 0x232010c2d908d2 0x8440c08585001e 0x29c41a880fb012a) (w 0xbc070802103fe 0xb640ef806f1482 0x7c0028871109a 0x169c43e887305ba))) (q (q (w 0x17c27783370646 0x224c46f888b111a 0x6c44286910056 0x2c020801500f6) (w 0x251403b803e800b 0x2ee419185a70a12 0x1040058005066e 0x2c342800b01ba)) (q (w 0x142d28996800b 0x3e07585288017 0x5639c86630c15 0x2b0a00dc00508dd) (w 0x1ce4520831314a2 0x55200fc1550e76 0xa4c0348525002a 0x144bf899701d6)))) (q (q (q (w 0x6fc45740159122 0x265c075835b05e2 0x1e22010c891000a 0x3844d089c10032) (w 0x20dc05f801f0b36 0x8445881cd0b42 0xfb444884e1051a 0x16a44bf8005132e)) (q (w 0xfb40df89be8033 0x3ac4bf8005132e 0x2b43c4401f9122 0x2fc085896d1382) (w 0x7c45887d5016e 0x20dc2cd89a10a6a 0x16a400c894d0b42 0x26a41f6801b136a))) (q (q (w 0x2244002897f132e 0x6e0028a728033 0xa3452840198032 0x27f41348c390df2) (w 0x262421e879f0f2a 0x75c448894d16de 0x26a200fc005132e 0x1a442aa8b1d01be)) (q (w 0x265c0eb889101e6 0x262c00f88af000a 0x664bf81a30032 0x224400c812300f9) (w 0xa00fc005132e 0x2eac1e380d11896 0x1f1430b886d144e 0x1cf424a849b1482))))) (q (q (q (q (w 0x6fc0ac86cf0e76 0xe4406c88b101d6 0xfb400c8123129a 0x22440348005132e) (w 0x25fc4d4801f0bfe 0x270c3e280808007 0x1cec39c873d1482 0x6fc36781590932)) (q (w 0x1a3c2ff806907da 0x126c0e186ce8043 0x20dc4b680ad10da 0x16a42d080b70216) (w 0x25ac01088b10faa 0xfb42d68535135a 0x22440348005132e 0x20da010c97f0bfe))) (q (q (w 0x22c42d485a101a6 0x224401080e101d6 0x265c51685ad0a6a 0xc4da89a9000a) (w 0x64091894d003e 0xe00289971122 0x3040b9819b0099 0x7e0e6839105b2)) (q (w 0x235a001c01b0005 0x26844fe8a590062 0x8aa001c1a30006 0x265c25d88910aa2) (w 0xd42f34021800a 0x1f8c330880b0e42 0x158410d879104e2 0x12ec079869106b6)))) (q (q (q (w 0x18dc2e0402b83ae 0x17fc01588b10ebe 0x26844fe85990526 0x26a451683ed0042) (w 0x25fc0d189ad12d6 0x64091894d0242 0x14cc4c589971122 0x1453980050006)) (q (w 0x6621e81d68007 0x253400180218222 0xae00289971122 0x1be43c689c31829) (w 0xa3409183b306a2 0x144cb802d1316 0xe0440e402f9122 0x265c016898b005e))) (q (q (w 0x145b7894d1122 0x26a401589fd047e 0x2532015c0030346 0x265c010c8910042) (w 0x3a40274035800a 0x7d4317883700ae 0x163c11f828d0c92 0xb44c589631162)) (q (w 0x26d401a89a1095e 0x253416e802b0046 0x8e0018005132e 0x20da015c02d0005) (w 0xa342d485a11092 0x14e422140358006 0x62c1a784670312 0x6fc155835b0bd6)))))) (q (q (q (q (q (w 0x28543fd874b0aaa 0x1c840628741156a 0x26e407981d70fc6 0x12ec11587d91386) (w 0x2bc0528028807f 0x24409e8171035e 0x75401f88b100fe 0x2ad443684b305b2)) (q (w 0x3cc11587e30e82 0x26a401a802b1316 0xc20889ad12d6 0x265c44880230722) (w 0xa601180df000a 0xae3608599116d 0x2cec16c824310d9 0xaac3f186130e82))) (q (q (w 0x12ec04d89b50436 0xd64488005132e 0x15c4248b23106d 0x6744be873a807f) (w 0x7c089813d02aa 0x21b40b9867100c6 0xfc16c80c1075a 0xa4c01a88b10b1e)) (q (w 0x26c4da868f0722 0xac4c584bb01e6 0x27f44488005132e 0xc01180291342) (w 0x125c5ff40038346 0x16d40b6816908be 0xd6c2ad81890316 0x1740308037136a)))) (q (q (q (w 0x26b44b580eb02a2 0x233c44881b9023a 0x7e00289970006 0x26d41ac868f0091) (w 0x16407184fb1462 0x54c13282170446 0xb740598a93152e 0x6e408e89ad12d6)) (q (w 0xfb400188cf1122 0x1f41468005132e 0x281c4c5801f1162 0x1d2c50a87f90456) (w 0x270c3d087410e42 0x26a410687ed0fce 0x265c00188cf1122 0x7e00d800512fe))) (q (q (w 0x7a011c9c7010d 0x8600289970042 0x6e4516852b0221 0x265c00188cf1122) (w 0x8200fc01f000a 0x3a00fc01f01be 0x2fc049400f86b6 0x22c44bf83ed0fbe)) (q (w 0x144cb811d001e 0x26c4da8003119e 0x86448801f1342 0x15d422580310fbd) (w 0x265c08e800f1162 0x21b404d89b5000a 0x233c4488021036e 0xa600f89a10006))))) (q (q (q (q (w 0x21b4014853303c1 0x3c4588021036e 0x224400188cf023a 0x7c4d0809b136a) (w 0x26a403e8005132e 0x4e00f89a10026 0x2641294021847e 0x16342cb8057106e)) (q (w 0xf344c583930d7e 0x26a400a88b112fe 0x4c04d89b50042 0x265c00188cf023a) (w 0x7c4d08891000a 0x7e439c861e802b 0x26a400a82d910da 0x265c00188cf023a))) (q (q (w 0x4c4bf8891000a 0x1bfc32440138036 0x78c257828d005e 0x262c2af801f1342) (w 0x47400788b10f0e 0x144cb8003119e 0x268404d89b51122 0x1f4007c013003e)) (q (w 0xd408840159352 0x54009801f1342 0x21b40db852a802b 0xe4c2c6803f05b2) (w 0x5445887871316 0x26a4516800f129a 0x233c4488005132e 0x4c00f89a10006)))) (q (q (q (w 0x7c4d0801301de 0x26a2007ca030007 0xb74009c7ab14e6 0x25fc0018321129a) (w 0x7e0028015932e 0x87c3f584bb0221 0x8616e8005132e 0x20dc36f805501f1)) (q (w 0x26a406380bd01b6 0xc190894d0042 0x307a00fc00f003e 0x19c1f685ff02c2) (w 0x58c03840218936 0x26a401080d310da 0x1684073883714e6 0x156c4c588b1020a))) (q (q (w 0xc844a685490aaa 0xa62d4899712fe 0x103c028806d0dd9 0x11643c1402b879e) (w 0x26b44b584cd0056 0xf407682c88057 0x262c07a88b1014a 0x1c3c3da88130056)) (q (w 0x22441287a50e16 0x1e343e0886d0512 0x584010883b0eca 0x6c4d485ff043e) (w 0x44c4b5897f0052 0x7440978129001e 0xc844a6812d119e 0xc0028997003e))))))))) (q (q (q (q (q (q (w 0x65a00dc00b0d1e 0x85401981730206 0x1f7407480c1075a 0x22c42d088371092) (w 0x16a4016898b12c6 0x233c0e8800b0036 0xc844a682dd025a 0x7c0018005132e)) (q (w 0x844d4401b801e 0x2ce441280c710da 0x233c0968014803f 0x214190894d003e) (w 0x2c1ad88b103ba 0xc002899712fe 0xb4005c01b06a2 0x5600289b513ea))) (q (q (w 0x7e58880f70fd5 0x1b4c61b8b470f05 0xa6078839902e6 0xa4467812d003d) (w 0xb44c584bb0aaa 0xc844a68b6f05ba 0x1a3c1ad88b1010a 0x6c1a8800b002a)) (q (w 0xc0028997135a 0xb74009897e8017 0x3c0028997129a 0x3c0968874801f) (w 0x26840028997129a 0xc84001400f8016 0x23c162400f801e 0x143ef859707a6)))) (q (q (q (w 0x3c25780030a4e 0x251a001c00b1342 0x2e46f81f70246 0x3e44580ab1355) (w 0x21f2009c3351119 0xcd44424015866a 0x13841918b3c8037 0x263446f829d12e6)) (q (w 0x188a00fc0c303ae 0xa616e87ab066a 0x30a015c20b0005 0xa017c003000a) (w 0x166c0454031866e 0x237c04d899a8067 0x15cc01240358006 0xd42708945167a))) (q (q (w 0xac0178003000a 0xc943ac89fa804b 0x3345ea80cf13ca 0x3201ac69711be) (w 0x16a42d081ff04ba 0x8c10c88cb0392 0xac39d87391482 0x237c4a3802f134a)) (q (w 0x12b406540238006 0x29400680af012e 0x232c5b485a90b42 0x21a40d881b905b2) (w 0x22b4011841f16ba 0x261c01a8043001e 0x1acc4a3800b0032 0x52400188df000a))))) (q (q (q (q (w 0x3e2d6802f0056 0x237c0218bd5003d 0x1c6404040198822 0x204440787210f8e) (w 0x1ebc183401f8bfe 0x255a01ac6790b86 0x7c01a800d07c2 0x17fc46f89bd0012)) (q (w 0x6434784591292 0x16a44b485a1001a 0xac2708a07117a 0x27c40028003005e) (w 0xc00285ad001e 0x192004c4110292 0x15d40f1859b0ec6 0x261c45680230a36))) (q (q (w 0x266c16e82690a4a 0x10440a489470016 0x24012804300d2 0xac00188df005e) (w 0x3e35a89448017 0x3c4a080330799 0x2400584e1128a 0xac0178003000a)) (q (w 0xc191800300be 0x74c42083fe8013 0x29c40ff825c8017 0x21343c6882506a2) (w 0x135c347802102c2 0x16a42d0800d17aa 0xe9c00181f70052 0xc58b8009000a)))) (q (q (q (w 0x2400d84db0012 0xc2006c02b0006 0x36004800d13ee 0x2400686b5002d) (w 0x2212007c003000a 0x3c001800907f6 0x14004800d002e 0x13344f88002801b)) (q (w 0x3e00285ad0822 0x3400785370005 0x175430c803c801f 0x29c408481ff078e) (w 0xa43488a41142a 0x34007800303ee 0x660048005074e 0x6e25d87e7136d))) (q (q (w 0xbdc07287ed136d 0x285400c84630176 0x17fc3d588db0036 0x4dc001801303ee) (w 0x12ec0e581c503ae 0xb740028009074e 0x52006c00d001e 0x24001800f8646)) (q (w 0x166c014400d801a 0xac1d3800303ee 0x14004800d002e 0x17c0018009001e) (w 0x23a001c0010006 0xc05340058b2e 0x3627089a88013 0x51a007c0011121)))))) (q (q (q (q (q (w 0x11da009c2db03fe 0x5e00780158006 0x23f2002c0051351 0x271c3b483150026) (w 0x87c35787390e7a 0x46c0dc81570006 0x2c403485a7119e 0x22c41b680271342)) (q (w 0x1144d440138006 0x5c4bf80090026 0x2f8a009c001005a 0x2e842f2876f07d2) (w 0xc5447e866104fa 0xe0c4e38a530ed2 0x2aec39c873d070a 0x233c08d80111776))) (q (q (w 0x6fc03489ad0b4e 0x87c35780170026 0x4016897f0bfe 0x167405140118012) (w 0x44cb80111352 0x460008997016a 0x13844d484ef14e5 0x25fc00480170022)) (q (w 0x41a58001005a 0x198c3a940118006 0xfb410f87ab0cc2 0xc19480108027) (w 0x14b434080468023 0xc0c4da40198006 0x444c585490aaa 0x21b441288ce8037)))) (q (q (q (w 0x2b4200fc1c30372 0x7ac39e87dd0ed2 0xb6443680630f52 0x233c02d80530572) (w 0x17a443640218b4e 0x1ce400c8a9f003a 0x48c5ef883901c2 0x444c58021132e)) (q (w 0xc1b6801f00a6 0xe0440080728033 0x46c5ae8bbb0e82 0xdb400f85a7119e) (w 0x7e001897f00d2 0x7c4cb8a730019 0x6c029801912fe 0x253400b800906da))) (q (q (w 0x322006c0030002 0x35c4d440198006 0xe400381ff01fe 0x9ca003c0030022) (w 0x2e3a00dc9970246 0x1ac00fc15301aa 0x262c3f289a90d5e 0x24029801b0022)) (q (w 0x155c00c89b50d1a 0x444c58751037e 0x253400688b10292 0x8ba00cc001002e) (w 0x2ac433186551732 0x1ce44cb8a15138e 0xa9402982870e76 0x1c4da868d0012))))) (q (q (q (q (w 0x1d440df801912fe 0x5c0a4800d1162 0x44a680111316 0xc0088a62800f) (w 0xc1948006801b 0x5e0018328800f 0x4400680011315 0x6600181d8801b)) (q (w 0xdb200dc003065d 0x1c57b40038006 0x1d45104021810a 0x2144448021110e) (w 0x2bda010c00d000e 0x2242011c007002a 0x4a012c075066e 0x944fc85ff013a))) (q (q (w 0x2224011888700ea 0x340038021002a 0x1c11c400d8d5e 0x340024013801a) (w 0x4e00080130036 0x4c44588df001d 0x5c4d0400d801a 0x164c007c0070002)) (q (w 0x138401d89a88027 0x187a00ac99712fe 0xc2f481cf00f2 0x6cc00f40038246) (w 0xc19d87510ac2 0x262c09181c50292 0x25fc025801d10ea 0x2410f84e100be)))) (q (q (w 0x7b4006800f0002 0x4c00383f10016 0x17c00240038022 0x5c00a40058822) (w 0x400180050012 0xe007800d0026 0xc00080171299 0x32)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h64 h92 h96 h111 h114 h116 h120 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611504 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,Z894,Z1799,Z2667⟩,⟨⟨Z181,Z3927,Z181,Z181⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨⟨Z495,Z4011,Z495,Z495⟩,Z1313,(R u111 Z2203 111),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4112,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1553,Z2374,Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,(R Z1843 u44 44),(R u120 Z2795 120)⟩,⟨⟨(R Z294 u69 69),Z3947,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z521,Z4032,Z521,Z521⟩,(R u96 (R u92 Z1426 92) 96),Z2264,Z3339⟩,⟨⟨Z723,Z4138,Z723,Z723⟩,(R u127 Z1597 127),(R u127 (R u111 Z2424 111) 127),Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,(R u37 Z1885 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z376,Z3968,Z376,Z376⟩,(R u96 Z1213 96),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨⟨Z555,Z4054,Z555,Z555⟩,(R u21 Z1461 21),(R u101 Z2311 101),Z3439⟩,⟨Z792,(R u101 (R u65 Z1698 65) 101),(R Z2487 u128 128),Z3652⟩⟩,⟨⟨⟨Z156,Z3906,Z156,Z156⟩,(R u21 Z1045 21),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,(R u57 Z1245 57),Z2154,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u92 Z610 92),Z4089,(R u92 Z610 92),(R u92 Z610 92)⟩,(R u96 Z1529 96),Z2348,Z3501⟩,⟨Z818,(R u114 Z1758 114),Z2604,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z922 114),Z1811,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z187,Z3931,Z187,Z187⟩,(R u85 Z1103 85),(R u111 (R u101 Z1995 101) 111),(R u57 Z2949 57)⟩,⟨⟨Z501,Z4017,Z501,Z501⟩,Z1339,Z2252,Z3317⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,(R (R Z1577 u32 32) u63 63),Z2379,Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,Z962,Z1851,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R Z323 u5 5),Z3951,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1154,(R u120 Z2051 120),(R u57 Z3002 57)⟩,⟨⟨Z528,Z4038,Z528,Z528⟩,(R u96 (R u92 Z1432 92) 96),Z2268,Z3372⟩,⟨⟨(R Z746 u47 47),Z4151,(R Z746 u47 47),(R Z746 u47 47)⟩,(R u96 (R u92 Z1637 92) 96),(R u127 (R u111 Z2428 111) 127),Z3604⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3888,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1011 u28 28),(R u101 Z1891 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z402,Z3972,Z402,Z402⟩,(R u120 Z1218 120),(R u121 Z2100 121),(R u64 Z3057 64)⟩,⟨⟨Z565,Z4059,Z565,Z565⟩,(R u85 Z1481 85),Z2329,Z3456⟩,⟨(R Z803 u32 32),Z1723,(R u114 Z2573 114),Z3660⟩⟩,⟨⟨⟨Z161,Z3911,Z161,Z161⟩,(R u21 Z1057 21),(R u101 Z1932 101),(R u121 Z2931 121)⟩,⟨⟨Z470,Z3994,Z470,Z470⟩,(R u121 Z1271 121),Z2167,(R u64 Z3162 64)⟩,⟨⟨Z619,Z4094,Z619,Z619⟩,Z1536,Z2359,Z3512⟩,⟨(R u96 Z823 96),Z1771,Z2619,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z928 114),Z1818,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z284,Z3937,Z284,Z284⟩,(R u85 Z1109 85),(R u111 (R u101 Z1999 101) 111),(R u57 Z2956 57)⟩,⟨⟨Z506,Z4022,Z506,Z506⟩,(R Z1363 u28 28),Z2256,Z3322⟩,⟨⟨Z704,Z4126,Z704,Z704⟩,(R u96 Z1585 96),(R u111 Z2413 111),Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,(R Z1867 u116 116),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z336,Z3958,Z336,Z336⟩,(R u85 Z1167 85),Z2055,(R u57 Z3015 57)⟩,⟨⟨Z533,Z4043,Z533,Z533⟩,(R u96 (R u92 Z1437 92) 96),Z2272,Z3399⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,(R u96 (R u92 Z1649 92) 96),(R u64 Z2451 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3897,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1016,(R u101 Z1896 101),(R u57 Z2917 57)⟩,⟨⟨(R u1 Z408 1),Z3979,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 (R u96 Z1223 96) 120),(R Z2138 u44 44),(R u57 Z3111 57)⟩,⟨⟨(R Z587 u44 44),Z4079,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1500,Z2336,Z3470⟩,⟨(R u96 Z809 96),Z1749,(R (R u114 Z2588 114) u116 116),Z3668⟩⟩,⟨⟨⟨Z173,Z3918,Z173,Z173⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,Z1288,(R (R Z2191 u44 44) u47 47),(R Z3205 u128 128)⟩,⟨⟨Z645,Z4100,Z645,Z645⟩,(R u96 Z1540 96),Z2366,Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,(R Z2642 u116 116),Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z941,Z1834,(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z289,Z3942,Z289,Z289⟩,(R u21 Z1130 21),Z2022,(R u121 Z2976 121)⟩,⟨⟨Z517,Z4027,Z517,Z517⟩,Z1393,Z2260,Z3328⟩,⟨⟨Z719,Z4131,Z719,Z719⟩,(R u127 (R u96 Z1589 96) 127),(R u111 Z2417 111),Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3872,(R u65 Z70 65),(R u65 Z70 65)⟩,Z984,(R u37 Z1873 37),(R u127 Z2850 127)⟩,⟨⟨Z353,Z3963,Z353,Z353⟩,Z1182,Z2064,(R u121 Z3029 121)⟩,⟨⟨Z547,Z4048,Z547,Z547⟩,(R u92 Z1444 92),(R u37 Z2285 37),Z3432⟩,⟨Z784,(R u37 (R u1 Z1672 1) 37),(R u111 Z2463 111),Z3639⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,Z1027,Z1905,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z440 65),Z3984,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 (R u96 Z1228 96) 120),Z2142,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4083,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1518,Z2343,Z3491⟩,⟨(R u96 Z813 96),Z1753,(R u114 Z2592 114),Z3707⟩⟩,⟨⟨⟨Z177,Z3922,Z177,Z177⟩,(R u85 (R Z1075 u69 69) 85),Z1957,(R u121 Z2939 121)⟩,⟨⟨Z480,Z4004,Z480,Z480⟩,(R Z1309 u28 28),(R (R Z2195 u44 44) u47 47),(R Z3210 u128 128)⟩,⟨⟨(R Z665 u69 69),Z4107,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1544,Z2370,Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),Z1788,Z2646,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3769,(R u1 Z10 1),(R u1 Z10 1)⟩,Z897,Z1800,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z182,Z3928,Z182,Z182⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u121 Z2945 121)⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,(R Z1314 u28 28),Z2220,(R u64 Z3276 64)⟩,⟨⟨Z671,Z4114,Z671,Z671⟩,Z1565,Z2375,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,Z954,(R Z1844 u44 44),(R u114 Z2796 114)⟩,⟨⟨(R Z296 u69 69),Z3948,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1141 21),(R u120 Z2045 120),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z522,Z4034,Z522,Z522⟩,(R u96 (R u92 Z1427 92) 96),Z2265,Z3341⟩,⟨⟨Z724,Z4139,Z724,Z724⟩,(R u127 Z1598 127),(R u127 (R u111 Z2425 111) 127),Z3598⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,Z992,(R u37 (R Z1888 u5 5) 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z378,Z3969,Z378,Z378⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,(R u21 Z1462 21),(R u111 (R u101 Z2313 101) 111),Z3445⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),Z2488,Z3653⟩⟩,⟨⟨⟨Z158,Z3907,Z158,Z158⟩,(R u21 Z1046 21),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z462,Z3991,Z462,Z462⟩,(R u57 Z1251 57),Z2164,(R u121 Z3150 121)⟩,⟨⟨(R u92 Z611 92),Z4090,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u96 Z1530 96),Z2353,Z3506⟩,⟨(R u96 Z819 96),Z1760,Z2615,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z924 114),Z1813,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z188,Z3933,Z188,Z188⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R u57 Z2950 57)⟩,⟨⟨Z503,Z4018,Z503,Z503⟩,Z1341,Z2253,Z3318⟩,⟨⟨Z697,Z4121,Z697,Z697⟩,(R u96 Z1580 96),(R u111 Z2409 111),Z3560⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,Z1855,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R Z326 u5 5),Z3952,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1156 85),Z2052,(R u57 Z3003 57)⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,(R u96 (R u92 Z1433 92) 96),Z2269,Z3384⟩,⟨⟨(R Z747 u47 47),Z4152,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u96 (R u92 Z1638 92) 96),(R u111 Z2430 111),Z3606⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3892,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1013 u28 28),(R u101 Z1892 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z403,Z3974,Z403,Z403⟩,(R u96 Z1219 96),(R u121 Z2106 121),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z566,Z4060,Z566,Z566⟩,(R u85 Z1487 85),Z2330,Z3458⟩,⟨Z805,Z1727,(R u114 Z2574 114),Z3661⟩⟩,⟨⟨⟨Z163,Z3913,Z163,Z163⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u121 Z2932 121)⟩,⟨⟨Z471,Z3995,Z471,Z471⟩,(R u121 Z1274 121),Z2168,(R u64 Z3174 64)⟩,⟨⟨Z621,Z4097,Z621,Z621⟩,(R u96 Z1537 96),Z2361,Z3514⟩,⟨Z825,Z1772,Z2620,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z929 114),Z1819,Z2753⟩,⟨⟨Z286,Z3938,Z286,Z286⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨⟨Z512,Z4023,Z512,Z512⟩,(R Z1364 u28 28),Z2257,Z3323⟩,⟨⟨Z705,Z4127,Z705,Z705⟩,(R u127 (R u96 Z1586 96) 127),(R u127 (R u111 Z2414 111) 127),Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R Z1868 u116 116),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R Z349 u69 69),Z3959,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R u120 Z2056 120),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z534,Z4044,Z534,Z534⟩,(R u96 (R u92 Z1438 92) 96),Z2273,Z3412⟩,⟨⟨Z778,Z4159,Z778,Z778⟩,(R (R u96 Z1656 96) u128 128),(R u64 Z2455 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3898,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1017 92),(R u101 Z1898 101),(R u57 Z2918 57)⟩,⟨⟨(R u1 Z421 1),Z3981,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1224 120),(R Z2139 u44 44),(R u57 Z3112 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4080,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1506,Z2340,Z3471⟩,⟨Z810,(R u114 Z1750 114),(R (R u114 Z2589 114) u116 116),Z3670⟩⟩,⟨⟨⟨Z174,Z3919,Z174,Z174⟩,(R u85 Z1064 85),(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨⟨Z475,Z3999,Z475,Z475⟩,Z1294,(R (R Z2192 u44 44) u47 47),(R Z3206 u128 128)⟩,⟨⟨Z647,Z4103,Z647,Z647⟩,(R u96 Z1541 96),Z2367,Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R Z2643 u116 116),Z3747⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z943,(R Z1839 u44 44),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z291,Z3943,Z291,Z291⟩,(R u21 Z1131 21),Z2029,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z518,Z4028,Z518,Z518⟩,(R u96 (R u92 Z1421 92) 96),Z2261,Z3331⟩,⟨⟨Z720,Z4134,Z720,Z720⟩,Z1591,(R u127 (R u111 Z2418 111) 127),Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,Z985,(R u37 Z1875 37),(R u120 Z2888 120)⟩,⟨⟨Z360,Z3964,Z360,Z360⟩,Z1188,(R u57 Z2067 57),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z548,Z4051,Z548,Z548⟩,Z1447,(R Z2299 u47 47),Z3433⟩,⟨Z786,(R u37 (R u1 Z1677 1) 37),(R u111 Z2465 111),Z3641⟩⟩,⟨⟨⟨Z149,Z3902,Z149,Z149⟩,(R u92 Z1029 92),(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),Z3985,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R Z2143 u44 44),(R u121 Z3137 121)⟩,⟨⟨(R u92 Z599 92),Z4084,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1519,Z2345,Z3495⟩,⟨Z814,(R u114 Z1754 114),(R (R u114 Z2593 114) u116 116),Z3708⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,Z1076,(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨Z486,Z4006,Z486,Z486⟩,(R Z1310 u28 28),(R Z2196 u47 47),(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨(R Z666 u69 69),Z4108,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1545,Z2371,Z3534⟩,⟨(R u85 (R u65 Z873 65) 85),Z1796,Z2655,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3773,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z906 u50 50),Z1801,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z183,Z3929,Z183,Z183⟩,(R u21 Z1086 21),(R u111 (R u101 Z1986 101) 111),Z2946⟩,⟨⟨Z498,Z4013,Z498,Z498⟩,(R u92 Z1325 92),Z2250,(R u64 (R (R (R Z3286 u32 32) u56 56) u63 63) 64)⟩,⟨⟨Z687,Z4115,Z687,Z687⟩,Z1570,Z2376,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,Z1848,(R u114 Z2797 114)⟩,⟨⟨(R Z298 u69 69),Z3949,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1143 21),Z2048,(R u121 Z2982 121)⟩,⟨⟨Z524,Z4036,Z524,Z524⟩,(R u92 Z1430 92),Z2266,Z3351⟩,⟨⟨Z730,Z4148,Z730,Z730⟩,(R u127 Z1599 127),(R u111 Z2426 111),Z3602⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,Z993,(R u101 Z1889 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z379,Z3970,Z379,Z379⟩,(R u96 Z1216 96),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨Z558,Z4056,Z558,Z558⟩,(R u21 Z1467 21),(R u111 (R u101 Z2317 101) 111),Z3452⟩,⟨(R Z798 u32 32),(R u101 (R u65 Z1704 65) 101),(R Z2511 u50 50),Z3656⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,(R u21 Z1049 21),(R u37 Z1912 37),(R u57 Z2929 57)⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,Z1256,Z2165,Z3158⟩,⟨⟨Z613,Z4091,Z613,Z613⟩,Z1532,Z2356,Z3508⟩,⟨(R u96 Z820 96),Z1765,Z2616,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z925 114),Z1814,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z191,Z3934,Z191,Z191⟩,(R u85 Z1107 85),(R u101 Z1997 101),(R u57 Z2952 57)⟩,⟨⟨Z504,Z4020,Z504,Z504⟩,Z1355,Z2254,Z3319⟩,⟨⟨Z698,Z4122,Z698,Z698⟩,(R u96 Z1582 96),(R u127 (R u111 Z2411 111) 127),Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R Z1865 u116 116),(R u120 Z2838 120)⟩,⟨⟨Z331,Z3954,Z331,Z331⟩,(R u85 Z1159 85),(R u120 Z2053 120),(R u57 Z3013 57)⟩,⟨⟨Z531,Z4040,Z531,Z531⟩,(R u92 Z1435 92),Z2270,Z3385⟩,⟨⟨(R Z748 u47 47),Z4156,(R Z748 u47 47),(R Z748 u47 47)⟩,(R u96 (R u92 Z1643 92) 96),Z2435,Z3609⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u28 28),(R u101 Z1894 101),(R u57 Z2914 57)⟩,⟨⟨Z404,Z3975,Z404,Z404⟩,(R u120 Z1221 120),Z2117,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z567,Z4062,Z567,Z567⟩,(R u85 Z1493 85),Z2332,Z3465⟩,⟨(R u96 Z806 96),(R Z1735 u50 50),(R u114 Z2584 114),Z3663⟩⟩,⟨⟨⟨Z164,Z3915,Z164,Z164⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u121 Z2933 121)⟩,⟨⟨Z472,Z3996,Z472,Z472⟩,(R u121 Z1277 121),Z2169,Z3183⟩,⟨⟨Z622,Z4098,Z622,Z622⟩,(R u96 Z1538 96),Z2362,Z3515⟩,⟨Z830,Z1773,Z2639,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,Z930,Z1822,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z287,Z3940,Z287,Z287⟩,Z1128,Z2011,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z515,Z4024,Z515,Z515⟩,(R Z1365 u28 28),Z2258,Z3325⟩,⟨⟨Z714,Z4128,Z714,Z714⟩,(R u96 Z1587 96),(R u111 Z2415 111),Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z980,(R Z1869 u116 116),(R u120 Z2842 120)⟩,⟨⟨(R Z350 u69 69),Z3961,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1171 85),(R u120 Z2057 120),(R u121 Z3027 121)⟩,⟨⟨Z542,Z4045,Z542,Z542⟩,(R u96 (R u92 Z1439 92) 96),Z2274,Z3424⟩,⟨⟨Z781,Z4165,Z781,Z781⟩,Z1659,(R (R Z2457 u44 44) u47 47),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3899,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1023 92),(R u101 Z1901 101),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z434 65),Z3982,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 (R u96 Z1226 96) 120),(R Z2140 u44 44),(R u57 Z3124 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4081,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1507,Z2341,Z3488⟩,⟨(R u96 Z811 96),Z1751,(R (R u114 Z2590 114) u116 116),Z3689⟩⟩,⟨⟨⟨Z175,Z3920,Z175,Z175⟩,(R u85 Z1066 85),(R u101 Z1939 101),(R u121 Z2937 121)⟩,⟨⟨Z478,Z4000,Z478,Z478⟩,Z1296,(R (R Z2193 u44 44) u47 47),(R Z3207 u128 128)⟩,⟨⟨Z650,Z4104,Z650,Z650⟩,(R u96 Z1542 96),Z2368,Z3522⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R Z2644 u116 116),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R Z1840 u44 44),(R u120 Z2793 120)⟩,⟨⟨Z292,Z3944,Z292,Z292⟩,(R u21 Z1132 21),(R Z2034 u56 56),(R u121 Z2978 121)⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,(R u92 Z1424 92),Z2262,Z3335⟩,⟨⟨Z721,Z4135,Z721,Z721⟩,(R u127 Z1592 127),(R u127 (R u111 Z2420 111) 127),Z3577⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,Z988,(R u37 Z1879 37),(R u120 Z2889 120)⟩,⟨⟨Z370,Z3965,Z370,Z370⟩,Z1194,(R u57 Z2070 57),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,(R u21 Z1449 21),(R u111 (R u101 Z2304 101) 111),Z3436⟩,⟨Z788,(R u37 (R u1 Z1678 1) 37),(R u111 Z2466 111),Z3644⟩⟩,⟨⟨⟨Z150,Z3904,Z150,Z150⟩,(R Z1038 u116 116),(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z3986,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1239 57),Z2144,(R u121 Z3138 121)⟩,⟨⟨(R u92 Z605 92),Z4085,(R u92 Z605 92),(R u92 Z605 92)⟩,(R Z1524 u32 32),Z2346,Z3496⟩,⟨(R u96 Z815 96),(R u114 Z1755 114),Z2594,Z3710⟩⟩,⟨⟨⟨Z179,Z3924,Z179,Z179⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨Z489,Z4007,Z489,Z489⟩,(R Z1311 u28 28),(R u111 Z2201 111),(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R Z668 u69 69),Z4109,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1546,Z2372,Z3536⟩,⟨(R u85 (R u65 Z875 65) 85),Z1797,Z2656,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z908 u50 50),Z1808,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z186,Z3930,Z186,Z186⟩,Z1102,(R u101 Z1987 101),(R u57 Z2947 57)⟩,⟨⟨Z500,Z4014,Z500,Z500⟩,(R u92 Z1328 92),Z2251,(R u64 (R (R (R Z3288 u32 32) u56 56) u63 63) 64)⟩,⟨⟨Z692,Z4117,Z692,Z692⟩,(R (R Z1575 u32 32) u63 63),Z2377,Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,Z959,Z1849,Z2806⟩,⟨⟨Z309,Z3950,Z309,Z309⟩,(R u21 Z1144 21),(R u120 Z2049 120),(R u57 Z3001 57)⟩,⟨⟨Z525,Z4037,Z525,Z525⟩,(R u96 (R u92 Z1431 92) 96),Z2267,Z3359⟩,⟨⟨Z736,Z4149,Z736,Z736⟩,(R u96 (R u92 Z1633 92) 96),(R u127 (R u111 Z2427 111) 127),Z3603⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3887,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1010 u28 28),(R u101 Z1890 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z400,Z3971,Z400,Z400⟩,(R u120 (R u96 Z1217 96) 120),(R u121 Z2096 121),Z3052⟩,⟨⟨Z560,Z4058,Z560,Z560⟩,(R u85 Z1478 85),(R u101 Z2322 101),Z3454⟩,⟨(R Z801 u32 32),Z1712,(R u121 (R u114 Z2516 114) 121),Z3658⟩⟩,⟨⟨⟨Z160,Z3909,Z160,Z160⟩,(R u21 Z1050 21),(R u37 Z1915 37),(R u121 Z2930 121)⟩,⟨⟨Z469,Z3993,Z469,Z469⟩,(R u121 Z1268 121),Z2166,(R u64 Z3161 64)⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,Z1533,Z2358,Z3509⟩,⟨(R u96 Z822 96),Z1770,Z2618,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z927 114),Z1817,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z272 u5 5),Z3935,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1108 85),(R u111 (R u101 Z1998 101) 111),(R u57 Z2953 57)⟩,⟨⟨Z505,Z4021,Z505,Z505⟩,(R Z1362 u28 28),Z2255,Z3321⟩,⟨⟨Z702,Z4124,Z702,Z702⟩,(R u127 (R u96 Z1583 96) 127),(R u111 Z2412 111),Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,Z1866,(R u120 Z2839 120)⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,(R u85 Z1166 85),(R u120 Z2054 120),(R u57 Z3014 57)⟩,⟨⟨Z532,Z4041,Z532,Z532⟩,(R u92 Z1436 92),Z2271,Z3397⟩,⟨⟨Z771,Z4157,Z771,Z771⟩,(R u96 (R u92 Z1644 92) 96),(R u64 Z2449 64),Z3610⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3896,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1015 u28 28),(R u101 Z1895 101),(R u57 Z2916 57)⟩,⟨⟨Z405,Z3978,Z405,Z405⟩,(R u96 Z1222 96),Z2135,Z3105⟩,⟨⟨(R Z586 u28 28),Z4063,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1496,Z2335,Z3467⟩,⟨Z807,(R Z1737 u50 50),(R u114 Z2586 114),Z3665⟩⟩,⟨⟨⟨Z172,Z3916,Z172,Z172⟩,(R u85 Z1061 85),(R u101 Z1936 101),(R u121 Z2934 121)⟩,⟨⟨Z473,Z3997,Z473,Z473⟩,(R u121 Z1280 121),Z2170,Z3204⟩,⟨⟨(R Z643 u5 5),Z4099,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 Z1539 96),Z2365,Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,(R Z2641 u116 116),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,Z1828,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z288,Z3941,Z288,Z288⟩,Z1129,Z2016,(R u121 Z2975 121)⟩,⟨⟨Z516,Z4025,Z516,Z516⟩,(R Z1366 u28 28),Z2259,Z3327⟩,⟨⟨Z718,Z4130,Z718,Z718⟩,(R u127 (R u96 Z1588 96) 127),(R u127 (R u111 Z2416 111) 127),Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3871,(R u65 Z69 65),(R u65 Z69 65)⟩,Z983,(R Z1870 u116 116),(R u127 Z2849 127)⟩,⟨⟨(R Z352 u69 69),Z3962,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1180,Z2059,(R u121 Z3028 121)⟩,⟨⟨Z545,Z4047,Z545,Z545⟩,(R u92 Z1440 92),(R u37 Z2284 37),Z3427⟩,⟨Z782,(R u37 (R u1 Z1666 1) 37),(R u111 Z2462 111),Z3635⟩⟩,⟨⟨⟨Z139,Z3900,Z139,Z139⟩,(R u92 Z1026 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z437 65),Z3983,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1227 120),(R Z2141 u44 44),(R Z3129 u63 63)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4082,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1517,Z2342,Z3489⟩,⟨Z812,(R u114 Z1752 114),(R (R u114 Z2591 114) u116 116),Z3694⟩⟩,⟨⟨⟨Z176,Z3921,Z176,Z176⟩,(R u85 Z1069 85),(R u101 Z1941 101),(R u121 Z2938 121)⟩,⟨⟨Z479,Z4003,Z479,Z479⟩,Z1305,(R Z2194 u44 44),(R Z3208 u128 128)⟩,⟨⟨Z654,Z4105,Z654,Z654⟩,Z1543,Z2369,Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),Z1787,(R Z2645 u116 116),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R Z1842 u44 44),(R u120 Z2794 120)⟩,⟨⟨Z293,Z3945,Z293,Z293⟩,(R u21 Z1133 21),(R Z2035 u56 56),(R u121 Z2979 121)⟩,⟨⟨Z520,Z4031,Z520,Z520⟩,(R u96 (R u92 Z1425 92) 96),Z2263,Z3337⟩,⟨⟨Z722,Z4136,Z722,Z722⟩,(R u127 Z1595 127),(R u111 Z2421 111),Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,(R u37 Z1882 37),(R u120 Z2895 120)⟩,⟨⟨Z375,Z3967,Z375,Z375⟩,(R (R Z1206 u32 32) u56 56),(R u57 Z2074 57),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z554,Z4053,Z554,Z554⟩,(R u21 Z1456 21),(R u101 Z2310 101),Z3437⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),Z2472,Z3651⟩⟩,⟨⟨⟨Z155,Z3905,Z155,Z155⟩,(R u21 Z1044 21),(R u37 Z1909 37),(R u57 Z2926 57)⟩,⟨⟨Z455,Z3989,Z455,Z455⟩,(R u57 Z1242 57),Z2147,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u92 Z607 92),Z4086,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u96 Z1527 96),Z2347,Z3500⟩,⟨(R u96 Z817 96),Z1756,Z2597,Z3712⟩⟩,⟨⟨⟨Z180,Z3926,Z180,Z180⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨Z492,Z4008,Z492,Z492⟩,(R Z1312 u28 28),(R u111 Z2202 111),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R Z669 u69 69),Z4111,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1551,Z2373,Z3545⟩,⟨Z883,Z1798,Z2657,Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
