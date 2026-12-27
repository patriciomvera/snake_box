import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2654326 : Store4 := (node (node (node (node (node (lf 57349) (lf 1695939) (lf 141304224751857) (lf 1925192)) (node (lf 47830836387863) (lf 136903762043093) (lf 3375445) (lf 47830836387863)) (node (lf 303139) (lf 123710025212121) (lf 116557896908816) (lf 303139)) (node (lf 68723570860061) (lf 13503521126143666798638) (lf 16912449571) (lf 68723570860061))) (node (node (lf 1543626759) (lf 5302181903) (lf 3350935) (lf 131955757547606)) (node (lf 87421711769747) (lf 68725987057755) (lf 3514795) (lf 87421711769747)) (node (lf 1532077) (lf 59930430971941) (lf 117657945423896) (lf 1532077)) (node (lf 103915996946589) (lf 9445818463007429755056) (lf 12080144436) (lf 103915996946589))) (node (node (lf 9961593105863934074886) (lf 53331750395977) (lf 3408169) (lf 16643981419)) (node (lf 122606218076303) (lf 139103322218701) (lf 3482023) (lf 122606218076303)) (node (lf 62125695639569) (lf 66527500738633) (lf 117658213859356) (lf 62125695639569)) (node (lf 811075) (lf 2072805) (lf 117660629778496) (lf 811075))) (node (node (lf 46732801155093) (lf 1744981) (lf 3408193) (lf 46732801155093)) (node (lf 53330676293649) (lf 6376054815) (lf 3441021) (lf 53330676293649)) (node (lf 4362510361) (lf 1941613) (lf 117658348077086) (lf 4362510361)) (node (lf 14430101703) (lf 8389615675) (lf 15301640259) (lf 14430101703)))) (node (node (node (lf 1597573) (lf 1925339) (lf 141304224555201) (lf 117661971955796)) (node (lf 1677910037) (lf 136903762043033) (lf 3490133) (lf 1677910037)) (node (lf 55528894308389) (lf 141302345490593) (lf 136349106503696) (lf 55528894308389)) (node (lf 68723570810909) (lf 62129856946257) (lf 1597480) (lf 68723570810909))) (node (node (lf 40134925950981) (lf 14027448519) (lf 3514795) (lf 15033262176)) (node (lf 981886983952629915) (lf 53332555767837) (lf 3375461) (lf 981886983952629915)) (node (lf 7315365933) (lf 13134550210374361710628) (lf 15771828248) (lf 7315365933)) (node (lf 1532063) (lf 974899) (lf 117659824472116) (lf 1532063))) (node (node (lf 6493974569610265067656) (lf 62127843385361) (lf 3162411) (lf 136355548954736)) (node (lf 53328528793629) (lf 9298167940976811344076) (lf 3375481) (lf 53328528793629)) (node (lf 132504104607889) (lf 66528037642281) (lf 15771861020) (lf 132504104607889)) (node (lf 46734412161093) (lf 1876149) (lf 15772155968) (lf 46734412161093))) (node (node (lf 83417800140907063963435012) (lf 12544200348022960848916) (lf 3342663) (lf 83417800140907063963435012)) (node (lf 106113677910169) (lf 122610245099679) (lf 3383707) (lf 106113677910169)) (node (lf 8120606745) (lf 68726792429645) (lf 136350046027806) (lf 8120606745)) (node (lf 57729796874309) (lf 68727732019261) (lf 1925315) (lf 57729796874309)))) (node (node (node (lf 2483200005) (lf 7315529805) (lf 141303419248833) (lf 15772319828)) (node (lf 119307280490633) (lf 1117015867454570708) (lf 3424599) (lf 119307280490633)) (node (lf 125355869642884) (lf 8302034753247350751392) (lf 10200834072) (lf 125355869642884)) (node (lf 139101174472891) (lf 13577312605488510992432) (lf 15033172008) (lf 139101174472891))) (node (node (lf 40134926082057) (lf 14966972615) (lf 3178773) (lf 138553498501216)) (node (lf 8117414157133615939732) (lf 68725718556701) (lf 3506533) (lf 8117414157133615939732)) (node (lf 11611185293) (lf 1958121) (lf 86871887822876) (lf 11611185293)) (node (lf 17248559293) (lf 811091) (lf 15772057652) (lf 17248559293))) (node (node (lf 1204243) (lf 132506252353741) (lf 3424565) (lf 1204243)) (node (lf 53330676293663) (lf 6510338139) (lf 3473785) (lf 53330676293663)) (node (lf 3557187621) (lf 16712016101) (lf 10603487262) (lf 3557187621)) (node (lf 55531042086981) (lf 974935) (lf 589891) (lf 55531042086981))) (node (node (lf 99516339626131) (lf 12618104422856248672326) (lf 3457353) (lf 99516339626131)) (node (lf 106113677893785) (lf 1843297) (lf 83572547584016) (lf 106113677893785)) (node (lf 8120508441) (lf 132507057823949) (lf 12885426211) (lf 8120508441)) (node (lf 12101532526851584983048) (lf 1711436586065559612) (lf 16644595832) (lf 12101532526851584983048)))) (node (node (node (lf 11074084997) (lf 14832738445) (lf 3195139) (lf 123159664394326)) (node (lf 118757524668552) (lf 14832853147) (lf 3408225) (lf 118757524668552)) (node (lf 3288670217) (lf 13060772240729089523746) (lf 10201096216) (lf 3288670217)) (node (lf 139101174472885) (lf 9445818464107210014896) (lf 16107044904) (lf 139101174472885))) (node (node (lf 112710479126669) (lf 8781650092566125265038) (lf 3408153) (lf 136354743648356)) (node (lf 10551960966121102983190) (lf 121510733455517) (lf 3375473) (lf 10551960966121102983190)) (node (lf 62125695688745) (lf 1908841) (lf 10469531676) (lf 62125695688745)) (node (lf 1597507) (lf 2072825) (lf 12885450816) (lf 1597507))) (node (node (lf 1220629) (lf 1008921229322190992) (lf 3211577) (lf 1220629)) (node (lf 53328528777233) (lf 6510338079) (lf 3219847) (lf 53328528777233)) (node (lf 11363464594523139899412) (lf 909419) (lf 10603749406) (lf 11363464594523139899412)) (node (lf 47834058006599) (lf 16712016089) (lf 14362001475) (lf 47834058006599))) (node (node (lf 99516071190661) (lf 14497276102) (lf 3244363) (lf 99516071190661)) (node (lf 106113677861009) (lf 1585320401457348640) (lf 105562780467216) (lf 106113677861009)) (node (lf 1532059) (lf 1957999) (lf 15033172003) (lf 1532059)) (node (lf 1695949) (lf 210014909153390) (lf 14362001480) (lf 1695949))))) (node (node (node (node (lf 155655) (lf 1794255) (lf 141304224751841) (lf 16107044936)) (node (lf 47830836371475) (lf 119311441764505) (lf 3391829) (lf 47830836371475)) (node (lf 417827) (lf 123710025179345) (lf 117657408552976) (lf 417827)) (node (lf 68723839311925) (lf 16175194319) (lf 12080021544) (lf 68723839311925))) (node (node (lf 4764917767) (lf 7449862223) (lf 3416479) (lf 136353804124246)) (node (lf 102814874558611) (lf 68725718605909) (lf 3539297) (lf 102814874558611)) (node (lf 15704998060) (lf 59930162274341) (lf 123155503644696) (lf 15704998060)) (node (lf 1581243) (lf 1007735) (lf 13087703092) (lf 1581243))) (node (node (lf 113810124972175) (lf 62127843418185) (lf 3457321) (lf 16644923512)) (node (lf 999887088878043278) (lf 139103322218653) (lf 3359091) (lf 999887088878043278)) (node (lf 62126769446929) (lf 66527500738601) (lf 123155772080156) (lf 62126769446929)) (node (lf 1614019) (lf 2072789) (lf 123158187999296) (lf 1614019))) (node (node (lf 46731190509573) (lf 1531274456545771588) (lf 3547567) (lf 46731190509573)) (node (lf 88521357631641) (lf 123710025195735) (lf 3506557) (lf 88521357631641)) (node (lf 8120705077) (lf 68727060930661) (lf 125354929586206) (lf 8120705077)) (node (lf 117661570228418) (lf 1007707) (lf 15302418532) (lf 117661570228418)))) (node (node (node (lf 1597587) (lf 1053962173398220994) (lf 141303956250849) (lf 123159530176596)) (node (lf 2214797333) (lf 123709622493337) (lf 3539285) (lf 2214797333)) (node (lf 55528088969221) (lf 123709890961617) (lf 138548129792016) (lf 55528088969221)) (node (lf 95507501207548606221221916) (lf 62129856913489) (lf 589864) (lf 95507501207548606221221916))) (node (node (lf 22541666230281) (lf 14966989007) (lf 3547567) (lf 15772418144)) (node (lf 981886983952621714) (lf 68725987057741) (lf 3391845) (lf 981886983952621714)) (node (lf 11879686309) (lf 13134568224772871192612) (lf 131951596797976) (lf 11879686309)) (node (lf 12886425758) (lf 1007715) (lf 123157382692916) (lf 12886425758))) (node (node (lf 7674638256168252850316) (lf 62128917192721) (lf 3309867) (lf 138554572243056)) (node (lf 35736342749209) (lf 9298167940976811344028) (lf 3408249) (lf 35736342749209)) (node (lf 131953275011216) (lf 62129453998121) (lf 131951865233436) (lf 131953275011216)) (node (lf 55531042054213) (lf 1745077) (lf 131954281152576) (lf 55531042054213))) (node (node (lf 86321931657363) (lf 1531274456545656852) (lf 3375433) (lf 86321931657363)) (node (lf 123705863954585) (lf 122609976598687) (lf 3408255) (lf 123705863954585)) (node (lf 4362412057) (lf 68726792429613) (lf 138549069316126) (lf 4362412057)) (node (lf 44535120437257) (lf 68726792364093) (lf 16107044931) (lf 44535120437257)))) (node (node (node (lf 4630683653) (lf 7315497029) (lf 1157563659344281824) (lf 131955623329876)) (node (lf 87971199090824) (lf 1008925627905638552) (lf 3473751) (lf 87971199090824)) (node (lf 125356406513796) (lf 9445746397716005191840) (lf 10200875032) (lf 125356406513796)) (node (lf 103916399665309) (lf 13577312605488242360368) (lf 15301640232) (lf 103916399665309))) (node (node (lf 84122371432581) (lf 13893165199) (lf 3326229) (lf 15301697636)) (node (lf 8117414155484147122316) (lf 123709890978005) (lf 3178861) (lf 8117414155484147122316)) (node (lf 8707709976289488437388) (lf 1908935) (lf 10469310492) (lf 8707709976289488437388)) (node (lf 17248559281) (lf 811059) (lf 131953475846196) (lf 17248559281))) (node (node (lf 1543675923) (lf 123709085556881) (lf 3473717) (lf 1543675923)) (node (lf 35736342732825) (lf 6510338135) (lf 3506553) (lf 35736342732825)) (node (lf 33538661834773) (lf 16712081641) (lf 10603528222) (lf 33538661834773)) (node (lf 55531042021381) (lf 2039929) (lf 1597512) (lf 55531042021381))) (node (node (lf 86321931657349) (lf 12618104422856248672278) (lf 3490121) (lf 86321931657349)) (node (lf 123705863938201) (lf 53332690051153) (lf 85771570872336) (lf 123705863938201)) (node (lf 1405189058732654616) (lf 132507057823917) (lf 589859) (lf 1405189058732654616)) (node (lf 12101532530700077023240) (lf 1711436585126035516) (lf 16912449603) (lf 12101532530700077023240)))) (node (node (node (lf 13221568645) (lf 8707854109071898083468) (lf 3227907) (lf 125358687682646)) (node (lf 118757994471560) (lf 14967070875) (lf 3440993) (lf 118757994471560)) (node (lf 7046832169) (lf 1876069) (lf 13087473688) (lf 7046832169)) (node (lf 106115557073053) (lf 8892402629997261095088) (lf 16643981352) (lf 106115557073053))) (node (node (lf 112711552868493) (lf 1712209) (lf 3326235) (lf 138553766936676)) (node (lf 10551960966121102983182) (lf 139103053766813) (lf 3408241) (lf 10551960966121102983182)) (node (lf 62125695672361) (lf 66528037642341) (lf 13087506460) (lf 62125695672361)) (node (lf 565315) (lf 2040037) (lf 13087801408) (lf 565315))) (node (node (lf 46731190509587) (lf 5839167571) (lf 3178813) (lf 46731190509587)) (node (lf 53330676293661) (lf 6376087639) (lf 3375485) (lf 53330676293661)) (node (lf 12685058197) (lf 876643) (lf 13087522846) (lf 12685058197)) (node (lf 47833655336967) (lf 141303956185305) (lf 14362894422) (lf 47833655336967))) (node (node (lf 117108257235077) (lf 122060287959238) (lf 3293515) (lf 117108257235077)) (node (lf 123705863905425) (lf 12986944728738600452128) (lf 9664225296) (lf 123705863905425)) (node (lf 1548349) (lf 7584211023) (lf 15301640227) (lf 1548349)) (node (lf 1679555) (lf 210014909153374) (lf 15033172040) (lf 1679555))))) (node (node (node (node (lf 9518817198302440767492) (lf 1925327) (lf 141304224751809) (lf 16643981384)) (node (lf 10256524826167014998022) (lf 136904298930391) (lf 3424597) (lf 10256524826167014998022)) (node (lf 811043) (lf 141302345490649) (lf 123154966773776) (lf 811043)) (node (lf 68723839311901) (lf 131957436268750) (lf 12885426216) (lf 68723839311901))) (node (node (lf 1122313) (lf 7449731087) (lf 3449251) (lf 138552827412566)) (node (lf 120407060603027) (lf 53332555767885) (lf 3309923) (lf 120407060603027)) (node (lf 1417261) (lf 13134568226422340206660) (lf 125354526933016) (lf 1417261)) (node (lf 12953542815) (lf 974947) (lf 12080185396) (lf 12953542815))) (node (node (lf 13825720463) (lf 62128917192777) (lf 3506473) (lf 16912449643)) (node (lf 1318945) (lf 139103053717709) (lf 3391859) (lf 1318945)) (node (lf 106114751766673) (lf 57731139051561) (lf 125354795368476) (lf 106114751766673)) (node (lf 1630403) (lf 2072757) (lf 125357211287616) (lf 1630403))) (node (node (lf 46732801187861) (lf 1531274456545771540) (lf 3211591) (lf 46732801187861)) (node (lf 106113677910173) (lf 123710025162959) (lf 3539325) (lf 106113677910173)) (node (lf 3557105689) (lf 62129722662989) (lf 15771877406) (lf 3557105689)) (node (lf 57729259987013) (lf 1007675) (lf 1925187) (lf 57729259987013)))) (node (node (node (lf 13020315780) (lf 5436448837) (lf 141303956250817) (lf 125358553464916)) (node (lf 1677893641) (lf 136903762026649) (lf 3359063) (lf 1677893641)) (node (lf 99517413499013) (lf 141302345474265) (lf 85772107743256) (lf 99517413499013)) (node (lf 106115557187765) (lf 62129722499121) (lf 14227767336) (lf 106115557187765))) (node (node (lf 40133852274697) (lf 16040730831) (lf 3383707) (lf 131956428636256)) (node (lf 1286173) (lf 68725987057693) (lf 3424613) (lf 1286173)) (node (lf 11879686285) (lf 13134568226422339960868) (lf 136349643374616) (lf 11879686285)) (node (lf 1581121) (lf 1007699) (lf 125356405981236) (lf 1581121))) (node (node (lf 7674638256168252850312) (lf 132506252353743) (lf 3326251) (lf 138555109113976)) (node (lf 53328528793625) (lf 9298167940976408625308) (lf 3424633) (lf 53328528793625)) (node (lf 11289668610479358230546) (lf 66527500509225) (lf 136349911810076) (lf 11289668610479358230546)) (node (lf 46734143692805) (lf 991351) (lf 136352327729216) (lf 46734143692805))) (node (node (lf 99516071190675) (lf 990910679573102740) (lf 3408201) (lf 99516071190675)) (node (lf 106113677910161) (lf 1008928926708908190) (lf 3441023) (lf 106113677910161)) (node (lf 8120705065) (lf 110016382146554406048989228) (lf 327715) (lf 8120705065)) (node (lf 12101532530700077023300) (lf 1711436586065690716) (lf 16107724912) (lf 12101532530700077023300)))) (node (node (node (lf 9463472261) (lf 7315628109) (lf 3162371) (lf 136353669906516)) (node (lf 972865490711117960) (lf 1117015867454554264) (lf 3318163) (lf 972865490711117960)) (node (lf 3288670245) (lf 9445746397715736690848) (lf 98966247473176) (lf 3288670245)) (node (lf 106115557138605) (lf 13577312604388730732592) (lf 876584) (lf 106115557138605))) (node (node (lf 9664798852) (lf 14966972559) (lf 3211543) (lf 15772450916)) (node (lf 8117414157133615890572) (lf 139103322218715) (lf 3309933) (lf 8117414157133615890572)) (node (lf 7449485359) (lf 1958087) (lf 98966515908636) (lf 7449485359)) (node (lf 17248559265) (lf 679987) (lf 136351522422836) (lf 17248559265))) (node (node (lf 3422724115) (lf 132506252353681) (lf 3506485) (lf 3422724115)) (node (lf 53328528777241) (lf 53332690001951) (lf 3539321) (lf 53328528777241)) (node (lf 4094074917) (lf 136355549880548) (lf 98966650126366) (lf 4094074917)) (node (lf 1026937276495052932) (lf 206716307161192) (lf 14227767363) (lf 1026937276495052932))) (node (node (lf 99516339658901) (lf 122060287959238) (lf 3162443) (lf 99516339658901)) (node (lf 106113677893777) (lf 1585320401457348688) (lf 9664004112) (lf 106113677893777)) (node (lf 4094124059) (lf 139104396091565) (lf 14227767331) (lf 4094124059)) (node (lf 12101532530700077006856) (lf 1153060608667254972) (lf 16913031292) (lf 12101532530700077006856)))) (node (node (node (lf 11074117765) (lf 5436465223) (lf 3293443) (lf 14362173526)) (node (lf 1269787) (lf 1810525) (lf 3473761) (lf 1269787)) (node (lf 10920940892388331913224) (lf 59930162520133) (lf 10201137176) (lf 10920940892388331913224)) (node (lf 139101174472877) (lf 9445818464107209818288) (lf 16912449576) (lf 139101174472877))) (node (node (lf 25840603766799) (lf 53331750412361) (lf 3522847) (lf 16107044971)) (node (lf 14966595743) (lf 123709890928845) (lf 3441009) (lf 14966595743)) (node (lf 35737416572945) (lf 62129454227529) (lf 10469572636) (lf 35737416572945)) (node (lf 581699) (lf 2040021) (lf 12885491776) (lf 581699))) (node (node (lf 46732801122323) (lf 6107603027) (lf 3326269) (lf 46732801122323)) (node (lf 53328528744465) (lf 6376087583) (lf 3391869) (lf 53328528744465)) (node (lf 103366241058964) (lf 1007723) (lf 10603790366) (lf 103366241058964)) (node (lf 12027628456416746422278) (lf 140754200363224) (lf 15033172035) (lf 12027628456416746422278))) (node (node (lf 117110136316053) (lf 14899929286) (lf 3342667) (lf 117110136316053)) (node (lf 123708011454617) (lf 1585320401457250336) (lf 13087408144) (lf 123708011454617)) (node (lf 68723839311931) (lf 7584210991) (lf 16107044899) (lf 68723839311931)) (node (lf 1794253) (lf 210014909087838) (lf 15301640264) (lf 1794253))))) (node (node (node (node (lf 1204357) (lf 1794243) (lf 141304224686273) (lf 16912449608)) (node (lf 1253401) (lf 123709622509721) (lf 3473749) (lf 1253401)) (node (lf 1351717) (lf 123710025179297) (lf 125353990062096) (lf 1351717)) (node (lf 68723570810925) (lf 1974385) (lf 548904) (lf 68723570810925))) (node (node (lf 40134925950983) (lf 100949364644900102929432590) (lf 3482023) (lf 125359358771296)) (node (lf 102815008776339) (lf 68725987057749) (lf 3342691) (lf 102815008776339)) (node (lf 7315234853) (lf 13134568226422340206628) (lf 10201423896) (lf 7315234853)) (node (lf 1581215) (lf 974931) (lf 116560312827956) (lf 1581215))) (node (node (lf 114908697059469) (lf 53331750363153) (lf 3522857) (lf 16913358972)) (node (lf 35736342749213) (lf 121510330736797) (lf 3252619) (lf 35736342749213)) (node (lf 132504104607917) (lf 66528037642313) (lf 10469859356) (lf 132504104607917)) (node (lf 1613893) (lf 1876181) (lf 12885778496) (lf 1613893))) (node (node (lf 46732801122309) (lf 1531270608053633044) (lf 3227975) (lf 46732801122309)) (node (lf 88521357598865) (lf 123710025162911) (lf 3359103) (lf 88521357598865)) (node (lf 8120606761) (lf 62129722662957) (lf 131951999451166) (lf 8120606761)) (node (lf 57729796874311) (lf 2072701) (lf 1597547) (lf 57729796874311)))) (node (node (node (lf 1409359877) (lf 6241787981) (lf 141303956119745) (lf 14227955796)) (node (lf 10330320810210796666888) (lf 136904298930329) (lf 3408215) (lf 10330320810210796666888)) (node (lf 125906229436549) (lf 141302345441489) (lf 86871619387416) (lf 125906229436549)) (node (lf 106115557187741) (lf 13577312605488510992464) (lf 14362001448) (lf 106115557187741))) (node (node (lf 40134926016521) (lf 14027448463) (lf 3326223) (lf 136354475212896)) (node (lf 6936696433977169445004) (lf 68725718556749) (lf 3457381) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 1062977070777794724) (lf 138548666662936) (lf 15906250925)) (node (lf 1441187618913386528) (lf 1007667) (lf 12080472116) (lf 1441187618913386528))) (node (node (lf 7674638256168252833928) (lf 132505178595473) (lf 3326259) (lf 7674638256168252833928)) (node (lf 53328528793617) (lf 1826911) (lf 3449251) (lf 53328528793617)) (node (lf 1482805) (lf 16175145189) (lf 138548935098396) (lf 1482805)) (node (lf 55530236715013) (lf 8121147479) (lf 138551351017536) (lf 55530236715013))) (node (node (lf 117108257235091) (lf 1761367) (lf 3424585) (lf 117108257235091)) (node (lf 88521223381137) (lf 1004422578034032798) (lf 3506559) (lf 88521223381137)) (node (lf 8120705049) (lf 110016824881924623630434348) (lf 12080021539) (lf 8120705049)) (node (lf 12101424440460528091144) (lf 1711436586065690684) (lf 16643981379) (lf 12101424440460528091144)))) (node (node (node (lf 10000343173) (lf 14832771277) (lf 3187075) (lf 138552693194836)) (node (lf 118757994471572) (lf 14967087323) (lf 3375457) (lf 118757994471572)) (node (lf 2751766537) (lf 9445746396616225063072) (lf 105563317338136) (lf 2751766537)) (node (lf 106115557138589) (lf 9445818464107210014928) (lf 1925160) (lf 106115557138589))) (node (node (lf 95118293082253) (lf 16040714383) (lf 3326231) (lf 131956697071716)) (node (lf 1302559) (lf 139103053766869) (lf 3211631) (lf 1302559)) (node (lf 1450033) (lf 15973810374) (lf 105563585773596) (lf 1450033)) (node (lf 1153027620096835744) (lf 13651140118577370775602) (lf 138550545711156) (lf 1153027620096835744))) (node (node (lf 10335977619) (lf 1080987069898670284) (lf 3522869) (lf 10335977619)) (node (lf 35736342732817) (lf 6510338127) (lf 3187075) (lf 35736342732817)) (node (lf 4094074901) (lf 893035) (lf 105563719991326) (lf 4094074901)) (node (lf 1630279) (lf 17249018073) (lf 14228676692) (lf 1630279))) (node (node (lf 117108525703317) (lf 14899937495) (lf 3195211) (lf 117108525703317)) (node (lf 123708011454621) (lf 12986944728738600452128) (lf 98965710602256) (lf 123708011454621)) (node (lf 1548475) (lf 9298226494919463764140) (lf 14362001443) (lf 1548475)) (node (lf 12175328519692063703106) (lf 1720442135784570974) (lf 14227767368) (lf 12175328519692063703106)))) (node (node (node (lf 13221666949) (lf 7449731143) (lf 3326211) (lf 15772336214)) (node (lf 10404369013426366930962) (lf 53332555817045) (lf 3490145) (lf 10404369013426366930962)) (node (lf 10994736881380318609442) (lf 59930430971973) (lf 116558433779736) (lf 10994736881380318609442)) (node (lf 139101174472861) (lf 9445818464106941382832) (lf 105565196386356) (lf 139101174472861))) (node (node (lf 43432789811215) (lf 62127843434569) (lf 3375401) (lf 16108052592)) (node (lf 10671579279) (lf 123709890928797) (lf 3457393) (lf 10671579279)) (node (lf 62126769446953) (lf 62129454227497) (lf 116558702215196) (lf 62126769446953)) (node (lf 680003) (lf 2039989) (lf 116561118134336) (lf 680003))) (node (node (lf 46731190542357) (lf 5704933395) (lf 3350935) (lf 46731190542357)) (node (lf 53330676293657) (lf 6376054863) (lf 3416479) (lf 53330676293657)) (node (lf 4362510377) (lf 1958123) (lf 116558836432926) (lf 4362510377)) (node (lf 12027664488512300269574) (lf 1024123) (lf 15033983072) (lf 12027664488512300269574))) (node (node (lf 99516339626117) (lf 123709622509781) (lf 3359055) (lf 99516339626117)) (node (lf 123708011454609) (lf 1585320401323032608) (lf 9664266256) (lf 123708011454609)) (node (lf 68723570860085) (lf 7449731119) (lf 16643981347) (lf 68723570860085)) (node (lf 1925325) (lf 210014640652382) (lf 876616) (lf 1925325))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x572327c0330019 0x194603f810d0342 0x9ca329c3df07f5 0xeb4131465584b6) (w 0x1384243865787da 0x12b42578425084e 0xd8c0e5833d065a 0xe9c1d683fa8cb3)) (q (w 0x197626f84aa8cb7 0x137232fc4e90919 0x198e24c866189be 0x199e17c866587da) (w 0x992334c3690556 0x1e4006466b84b6 0x13a4273466d80da 0xfec338c4db0cdf))) (q (q (w 0xf44170867387e2 0x198425d467587be 0xefc1e2864c8cef 0x101420185c28cf3) (w 0x6960d281228cf7 0x19f6302828f0bf5 0x13a4264467f8a3a 0x13a4240468189ce)) (q (w 0x137c2304683891a 0x1a1e26c84768d0b 0x1a262c6828b0b21 0x139c345c4e9092d) (w 0x9c434182668d1b 0x130c1db468f84b6 0xa2c2fb44c3885a 0xa1c2fc46918bf6)))) (q (q (q (w 0xec419446938bf6 0x1a5e26f84828d2b 0x1a2c24646998932 0x127a34dc2f70d17) (w 0xf7c1fb469d8942 0x1a8626784848d3f 0x1a8e13883ad07ed 0x120c211849905fd)) (q (w 0x1a9e34c82f68d4b 0x212347c3cf0d1d 0x13a425c4435886a 0x1aae1dc85b68d53) (w 0x1f430a46ad877e 0xf0c30a46af8b6a 0x125423d46b18772 0x1ace08f81f70896))) (q (q (w 0x1ad61e283b90b69 0x181435bc3bf0b49 0x88411286a28d73 0x47c210844c8443) (w 0x108421b422588fa 0x11360958122886f 0x1152351c5f10019 0x17e235dc4890942)) (q (w 0x121a35ec6050512 0xbb235fc4af0982 0xed4134429b8536 0x128424446c182b2) (w 0x16ac07e859e8d87 0x3cc07885c28d8b 0x1b2626784cc8d8f 0xfea365c6970995))))) (q (q (q (q (w 0xebc1fd46cd87c6 0x112e225811e8d9f 0x139a368c29d062d 0x1b4e1fc86a98d52) (w 0x3236ac6cb07a9 0x67c0db455b8ab6 0x133c27046d781e2 0x1b6e15683f08db3)) (q (w 0x10941ef84e107e1 0x1b7e1ef83f08dbb 0xfba370c3a307e1 0xd8c30946718ce2) (w 0xa9c2df860d081a 0x32371c3f107de 0x25c372c07300d6 0x1a1634284dc8dcf))) (q (q (w 0x12da374c2d304e1 0xe061c081f70d0e 0x11ba25bc4cf0921 0x1bae24d8687899e) (w 0x13c2376c2fd03e6 0x131c20d46ef805e 0x106e0fb800508f2 0xfc2332c66505e9)) (q (w 0xfc2378c42309ba 0x1bd617f86f38cc6 0x123437bc3d10dd1 0x98c24086f9885a) (w 0x14bc29282a70396 0x1bee12d83b90776 0x1bf624184df08d9 0xef428f81d70df5)))) (q (q (q (w 0x1bfe34683fa8df7 0xc9220fc421083d 0x12ac13184218762 0x9da380c4230906) (w 0x1bee37d852107ae 0x124421284ed0ca5 0x1472382c2710e07 0xf4438246fb8df6)) (q (w 0xefc28a470584b6 0x136c383c3f10306 0x1c2e16786528e13 0x1c360e583bb0a49) (w 0x121421284e10e0d 0x1c2c1d3870d04c6 0x1474384842d09ce 0x145c29783df054e))) (q (q (w 0xef428f840d0802 0x42432c442d8df6 0x14bc28a85250a26 0x147c1dc83bf0776) (w 0x10b6216852b077a 0x147237dc3df07d9 0xee4297442d885a 0xef428f842d054e)) (q (w 0xaa40328264885b 0x1c260af85128e0f 0x1c2e08483450651 0x12b413183b10a26) (w 0x72c2708425090a 0xeec29282a70a3a 0xee429783bf0a2a 0x48a386c3bd0a3e)))))) (q (q (q (q (q (w 0x1c460a3870f8346 0xd841b1852b0732 0xccc386852907da 0x145c1ef842d066a) (w 0xeec29282a70e12 0xee429783bf0a2a 0x16f2216c3bd0a3e 0xbe2384c5c50396)) (q (w 0x1bcc17c470d8d32 0xe7c09783968e27 0x11ca1bbc39706ee 0x66c0d2439f8942) (w 0x1632072c0e5036e 0xef438ac5a702ca 0x1ae238bc42d077e 0x98a38cc26b0396))) (q (q (w 0x8ec17f471b8396 0x1c7e35084e08e3b 0x12241f883ad04c9 0x1154212842909c2) (w 0x1bf40f7445188a2 0xeec30d41ef84d6 0x1a0c37447218212 0x1a0e12d83d104ca)) (q (w 0xe5a374c1650859 0xc842cc81ed0476 0x13841f6836106c6 0x1214211842508da) (w 0x164c0e5826b0906 0x37417f43218776 0xe5c0a4823b09ea 0x60c1b085850732)))) (q (q (q (w 0x126427083f107da 0x120c2428423084a 0x72c32c826b0b32 0x164a1ccc061054e) (w 0xc841cc87238776 0x1841ef86e90b16 0xa9c19a833303ae 0x7c2190c42d0e2e)) (q (w 0x72c1a287190dfa 0xefc2c185ad0062 0xa9c1dd81d707a6 0xe66190842d0e2e) (w 0x1c72374c34503e1 0xd8c2d983970116 0x137424d83ed06c2 0x11b42378423084a))) (q (q (w 0xd141ef81cb03e2 0xeec2c185ad0062 0xccc0eb8399077e 0x10b438b82a7066a) (w 0x22e19086b70642 0x16b2190c0310dd1 0xfb21ccc5a50396 0x72c2c946b78426)) (q (w 0x10ac22346e98b16 0x5840b585828e2f 0x160a38ec3bf0e33 0x10b2392c325068a) (w 0x1c942d6471d8e3a 0x12b413580610b4a 0xfb42708425090a 0xd8c20685b28e4b))))) (q (q (q (q (w 0x1662393c5ad0b3e 0x1612394c6030e16 0x1ca420685bd0e16 0xd2c31b472b86c6) (w 0x1714018840d03e2 0x12bc39585930bfa 0x121c211842708da 0x1c9c030826b0906)) (q (w 0x75c1d883bb0e4a 0xd8c2cc442787be 0x1c962c28593081a 0xfb41dd872702ca) (w 0x98c242842509c2 0x1ba2212c3df084e 0x10941dd839902ca 0x10ac22b4425854e))) (q (q (w 0x108c23681ec884f 0x16cc26e833d048a 0x1c9c1cc840d07da 0x10ae15385a50b3e) (w 0x1c7404584250859 0x109637582fe8117 0x115e1f6871f04c9 0x18da1d7c3af076a)) (q (w 0x11e40fb43b5868a 0x1ba60c6812288f3 0x11b2045c3bf0115 0x72c0f683ed0cc2) (w 0x14f419e824506c6 0x1c7615385450a96 0xca4393c10702b9 0x6840c981228e57)))) (q (q (q (w 0x1cb62e485370327 0xfc2342c68507e5 0x120c26e8263075a 0x130425f472f8846) (w 0x72c19e81ec897f 0x1cce26084708e63 0x98a39ac6fd04cd 0x10540024737854a)) (q (w 0x5942ce4415882e 0x42431d44178d5a 0x105a39cc3bb0d5a 0x22e216808b0772) (w 0xbe220bc25b0ded 0xb4c382473b8552 0x1cf616782f88e0b 0x108e21184dd0dbd))) (q (q (w 0x1c52214c42909c5 0x22e216808b077e 0x12a216c0370095 0x540064715828a) (w 0x1d06169858e8e7f 0x22a3a1c0a100ad 0xe5c325408b877a 0x7b4196824506c2)) (q (w 0x1234274846b0952 0x1ce40e58345082e 0x1894303859d0c76 0xf5c1dc83bb0c2e) (w 0x163c0af85c0872f 0x16fc0af858c8e8b 0x91423587308e8f 0x1034246864b09d2))))))) (q (q (q (q (q (q (w 0x18ec0af85cf082e 0x185c31286070b3a 0xe5c1ee83b90776 0x7140eb81e30452) (w 0x7bc154854e872f 0x91401280590dca 0x6d4325809b012e 0x57c0e585cf081a)) (q (w 0x185c303859d0c76 0xa241ee83b90776 0x7be0e281d7072e 0x28e05080a30355) (w 0xcd404581ef0d59 0xee432341ef8666 0x7be1de81ee872f 0x96c15486a50e0d))) (q (q (w 0x1d2614483dc8d4b 0x1d2e37280e3012d 0x194371871f04d5 0xeec38485370312) (w 0x1c4a371c2a7077a 0x9923a6c18301a2 0x2f432d809700b2 0x9dc3a240bd859e)) (q (w 0x133c2758485017a 0xfc426e84e109be 0x1d1c0c182a70e0a 0x2f437185be817b) (w 0xf5c3a583bd03ae 0x2f60d383df038a 0x5dc02b873f0165 0x26407881ab02f2)))) (q (q (q (w 0xab429f86e5012e 0x1c4a059c29d054e 0x1b9a371c1890192 0x1cfe2df853f036a) (w 0x120c32d870904c5 0x126425084df09de 0x31407882f9093e 0x1c723a7c6e5012e)) (q (w 0x1cfc3a78537081a 0x75c059874d0dc6 0xf5c1de83bb038a 0xfb2059c2d907be) (w 0xebc0ac471d86c6 0x624032836308a2 0x1d3c20685310ace 0x57c15385630aae))) (q (q (w 0x15821d7c5630212 0xebc16782d304ee 0x2f4059855f0aa6 0x7141dd83bd07ae) (w 0xfb2059c1ef0116 0x36c38940bd853a 0x1d2c1678535030a 0x196c13143af84ee)) (q (w 0x128426f84ef0906 0x34417c849f0932 0xe641d7855505b2 0xf7c15381c50776) (w 0x16b21d7c289077e 0xf7c1d783bb0856 0x169a1d7c3bf03ae 0xefc1d783d7877a))))) (q (q (q (q (w 0xebe05981ef0116 0x169c0f781d70e09 0x2cc1d785a9077a 0xebe0ca86e88167) (w 0x186a059c3bf0165 0x10ae35e86210cb2 0xd8c1ef82ad0cc9 0x184c29f82d3048a)) (q (w 0x114630485f70c1a 0x16a421587210b1d 0xa240eb83d30e0a 0x1aa41c8442b854e) (w 0x127e1be813907ee 0x124419383b10ded 0x13b427484cf0952 0x4241ef83fb09ce))) (q (q (w 0xb4c1e88363068a 0x17dc30686130b1a 0xddc21585a70c12 0x78c10281f90452) (w 0xf741dd83bf0512 0xccc0e281d7077a 0x7bc1f3808b066a 0xe94192408b8166)) (q (w 0x7be17083fa8167 0x19ac19ac71f07e1 0xdde0c480650562 0x1374196815507dd) (w 0x1b1c373442b8956 0xe4636983908953 0x992354c2b10cd5 0x1b1e1ef82b1066a)))) (q (q (q (w 0x6aa369c2b104c9 0x1b6425646e78242 0x1c8619683ef0dd3 0x16a439fc28504f1) (w 0x86a3a5c165077e 0x7540db812f025a 0xc141e583c902b6 0x9e41818301060e)) (q (w 0xb8c10581a30246 0x17c413e82e50c86 0x6dc095815c825b 0xc1c091812d075e) (w 0x9f413c81a3060a 0x3dc05a412d8c86 0x98c02f829d0a9a 0x12ac19483b104ce))) (q (q (w 0x110426084df090e 0xd140e5811d0886 0x41c00e86050062 0x190c1d7421b82ba) (w 0xe82181c5b50603 0x1044388839d0662 0x190c1b083630c92 0xe761d583ec8663)) (q (w 0x7d411d8331064a 0x128423684e10962 0x121424484df099e 0xd140e5826b0906) (w 0x153415886050062 0xc0c10d805900fe 0xf2c31c8615025a 0x16d431186790792)))))) (q (q (q (q (q (w 0x5c40b2874b0b9a 0xc0e38186548437 0xf4433c83cb0c2a 0x69c2b4808105c2) (w 0x5c40b285b50663 0x1d2e1e586148e07 0x86c0b887030b99 0xc401584fe8e07)) (q (w 0x66432383ae8057 0x63c0cd812289ff 0x1ab418185a68e9b 0x20417083d1077a) (w 0xefc181c1a70aaa 0xefc2cf474f82ca 0x86c381874f0ea3 0x1fc351421b82ca))) (q (q (w 0x9ac158854d00e2 0x17c2a6470380b2 0x6dc1d880f704ce 0x1d4e083812b0652) (w 0x68c09183af02ba 0x12c424387030c86 0x11cc23884a10982 0x18541a281cb03e2)) (q (w 0x19e41e483cb0c72 0x1d5601883bf03ae 0x121c08e87030e4d 0x11c425084c1088a) (w 0x18540e581f108e6 0xc41e483cb0c72 0x1d5e1588658888b 0x190c0eb83af0889)))) (q (q (q (w 0x104432686490696 0xefc0b887550812 0x153409880b4888b 0x1c0c14e82b102ba) (w 0x1304270848707da 0xcb425684af099e 0xefc22286048eab 0xf72222c1710436)) (q (w 0x1d3c19985a9050a 0x11142da840f0436 0x1d4210dc17102ca 0x86c0b885cd02ca) (w 0x111626784bc8437 0x1940c482b10d81 0x1d3e3a681b68d83 0x133c25647598e22))) (q (q (w 0x1d7635f83248eb7 0x1d7e0db81470349 0x1d8612d839904cd 0x1d8e12682e50629) (w 0x19d2368c23b0da1 0x1d9e0c487658562 0x4723b4c36307dd 0x1b441ca476b805e)) (q (w 0x1384368c3df07da 0x12b426f84cf0976 0x72c1b18720895b 0x7ae0f5832c8e43) (w 0x1db631282e10ad5 0xcb23b7c1450e9d 0x72c1b1842b095a 0x48a215c3df0212))))) (q (q (q (q (w 0x10ac31a44ad8ede 0x114c360476f8c7e 0x1aec1344453890e 0x1ca41d983b102b2) (w 0x19422984c1095e 0x72c215854b0562 0xccc13c46bb8212 0x12b41bb85448d83)) (q (w 0x1ca61ef86350c36 0x12b42a581890d75 0x17e235dc76f0856 0x14f40c482b10cea) (w 0x1aec300855d095a 0x62433846bb8e52 0xf44170853f0ca6 0x18242af84ad06c6))) (q (q (w 0x1aec30886130c1a 0x12e436846bb87be 0x194c27384e909b6 0x47225cc3d105c2) (w 0x10fe27384e9087e 0x1b4604b80170069 0x3f435d87298136 0x25a35dc1a3034e)) (q (w 0xeac1fd476f81fa 0x128427584b10e16 0x99c241848909be 0xf4412d876f00b2) (w 0x181c312876d0396 0xce435d86170c76 0xef41dc835106a6 0x103c1ee86c1034e)))) (q (q (q (w 0xd8c25c46bb851e 0x16cc2d685a90aaa 0x69c36086bb0d5a 0xce41a98351077e) (w 0xa3c20780fd07ba 0x16407980968973 0x121c22982670a6e 0xcb412d84af0982)) (q (w 0x4240e585c106c6 0x1b042e785bf0b3e 0xef41df85c50b7a 0xf7419c83510772) (w 0x130425746bb851e 0xcb43b9c4530ee3 0x16fc25487090a6e 0x4242dd828f077a))) (q (q (w 0x19ec2e785c506c6 0x12a625c82f10d76 0x19ee04d8017012d 0x102c35dc35307b9) (w 0xcfc25487508eeb 0xeec2e287750b96 0x193a254c4b9051e 0x3ec04d809700da)) (q (w 0xe54222846e8973 0x1116017824903ea 0x11bc196811703e9 0x12f426f84cf0956) (w 0x69208bc3950976 0xebc0d2c1b7028a 0x1d460bc812288df 0x12bc28684c108a5)))))))) (q (q (q (q (q (q (q (w 0x10ac0e5832d01ee 0xf64295851d06c6 0x14bc207833906a6 0x4241de851f0772) (w 0xefc28a83bb0a4a 0x2c40a2875087b3 0xa7402c80f70e9e 0x98c133850d09e2)) (q (w 0x110424384530ed6 0x12ac25784df0982 0x4242948363065a 0x48a215c1cb068a) (w 0x1c440db4441828e 0x1304221811c8e23 0x14342788453005e 0x14ac38880f701fe))) (q (q (w 0xd140e5825b0856 0xf74142867f0a42 0x149428f810907b2 0xee41dd83bd0a5e) (w 0x103c29483d305e2 0x562215c3bf0a2a 0x1c2c25083b308aa 0x130413184af0912)) (q (w 0x72c22982b100ca 0x1d3428644438212 0x19fc290825b0886 0x149428f83dd050a) (w 0xeec1de83d90a5e 0x14a41e982f10772 0x5ec1df8515081e 0x86c25485170856)))) (q (q (q (w 0xfc436c84cc87b3 0x114e1ef842b87aa 0x114a22ac65f0991 0x114a257c3cd0562) (w 0x1a041ea4453879a 0xf5422a82728d03 0x1a04329445584b6 0x1b661708681879a)) (q (w 0x137c3a8c4cb07a9 0x1323b5c3ed09ba 0xbc27880ff028a 0x7b40f8823b004a) (w 0x784250804508e6 0xf5428e84d30396 0x149428f81d70686 0x48c1e483cb04fa))) (q (q (w 0xb3c1e685290346 0x69c28782e10a42 0x1a023bbc1670a2a 0xf2429785250686) (w 0x59c28a8777078a 0x640ae47778a5a 0xd8c2224017802e 0x86c3bb85168ef3)) (q (w 0x1b2c132477787b2 0x96c1e6834907aa 0x19aa365c5ed0bb6 0x1b4c2a6477b8daa) (w 0x1b4a3bec05900ea 0x132c29884df0906 0x96c34083d505c2 0x1b642af4531879e))))) (q (q (q (q (w 0x11561e784548eff 0x19de1f686770729 0x1d422b82b10a99 0x1c7c1f6478180b2) (w 0x9240fa478384c6 0x107e20f80048f0b 0x7d23c3c3df0ced 0x12e43944789805e)) (q (w 0x1e362f880fd0f17 0xd8c0ae83df0f01 0x1c440d18649089a 0x1e0632183af036e) (w 0x90c0fb82a30f05 0xd8c1ef8117047e 0x72c3c084110c92 0xf2412d8639068a))) (q (q (w 0xa1c33f86150c46 0x136423b878d0516 0x19042f7817308b2 0x3f4043814f05e2) (w 0x1ca2121c1ad07b2 0x6dc0d18123028a 0x1e0e07e83af0f03 0x3f43c185e90f15)) (q (w 0x140c0e587788f07 0x1de62fc861b0c42 0x1e361a483430c6d 0x14ec13c82b10d95) (w 0x1d433681c50bae 0x1044365c09700b2 0x90c07e83cb0f06 0x1e3429887788f07)))) (q (q (q (w 0x1de43bf86088ef3 0x5740a2805900ea 0x68c226878d0246 0xebc0db8711034e) (w 0x1a0417085648eff 0x18d430f8343034e 0xcda3bfc3c90efe 0x12c02282370466)) (q (w 0x57401a82338262 0x6c40d980170246 0x1e3e04981a70346 0x13402282010cd9) (w 0x2440d381b30ef2 0x1363c7805900ea 0x57408381eb0239 0xfbc1ca817b0cda))) (q (q (w 0x138425e84470956 0x132c267846309be 0xd8c1ea84cd09aa 0x183430983cf07be) (w 0x1e342eb86910c12 0x17a40f183368367 0x6cc026835f040a 0x1dfc208830f06aa)) (q (w 0x1e0c14582870792 0xf6407e82f10486 0x19b404b404d835a 0x1341e281b38bea) (w 0x19b40ae41e381fa 0x13fc0db81a3089a 0x1341e285f50c8e 0x75c19b41eb81fa)))))) (q (q (q (q (q (w 0x12341ff827106f2 0x133c274876d09da 0xd5426684c9034e 0x18941e4825b07aa) (w 0x78c14582870c2e 0x10443258349079a 0x13433c81eb0812 0x190a026c1ad07b2)) (q (w 0x6340ca8123077e 0x12e4284418d836e 0x17c4324814103c7 0x3f40c6840f0822) (w 0xebc0db418d826e 0x8fc25d838e83d7 0x12ac0fb84df06f6 0x196419682af0546))) (q (q (w 0x18e2121c1cb06c6 0x17bc32082430792 0x7ac20886490cf2 0xa2c33f86430c2a) (w 0x136423b818d051e 0x53c178817308b2 0x4dc07e81ad010e 0x5ce026811b022a)) (q (w 0x18420adc15b012d 0x56c0db418d895e 0xf2c365415b81fa 0x11660a08502888f) (w 0x56c20880fd088d 0x111e026813702e6 0x192c0a084b90a15 0x102420884470bea)))) (q (q (q (w 0x56e026813702b6 0x65c2a4818d0c8d 0x6dc0f5817b0332 0xd41198110831b) (w 0x69c0d8815d002e 0x8ce04983c906aa 0x150431087570c35 0x157a223c5310d26)) (q (w 0x1a04223860905c2 0x1d402c83c9034e 0xf4c08a82f10466 0xa1c0c6830f0822) (w 0x4dc08d81730516 0x111e0ad80fd009a 0x8ca246c1310245 0xc3c22385f50cda))) (q (q (w 0xa2c0c684090822 0x3f40b983d302b6 0x136026811b026e 0x6aa0adc6750ad1) (w 0x5ce02680eb02ee 0x2641e480190221 0xac41f8418d82ba 0x1374373818d0d5e)) (q (w 0xf7c0d7846109be 0x5cc2e68185029e 0x153407580c5009a 0x19e42f8878b01e6) (w 0x5cc09e81e282e7 0x5ce02685cd0be2 0x78e12d86d50da5 0x6ac0bb866d0319))))) (q (q (q (q (w 0x5cc0b685bb0dce 0x1dea0bbc0eb009a 0x5dc394418d853a 0x5cc0b685bb0972) (w 0x1c9a0b9c3bf009a 0xf3c0f1417782f6 0x78e017843e8357 0x1cb2119c1850ec9)) (q (w 0x2d2223c17b095e 0x155c07981a9091a 0xa7415882e10a6e 0xf2438482630d02) (w 0x137c241844702ba 0xf142e783d50996 0xd341e7825b0b92 0xa2c2df82870b82))) (q (q (w 0x5cc14785cd0b7a 0x9241ca4447809a 0xf140d585ce891b 0x111c02c80750a6e) (w 0xa1c2e0828b0b7e 0x1342e685bd069a 0x98a223c173051e 0x64c2a682b1066a)) (q (w 0x78a19ac64302f6 0x15a428481ef027a 0x4f61e880eb01f6 0xd8c02582550c91) (w 0x4ac0988057017e 0xd435186e70eaa 0x4f404980190222 0xf7c19a815d020e)))) (q (q (q (w 0xf2431c83450396 0x21c178867f04b6 0x185433c82870c46 0x1b7205fc28b051e) (w 0x153424281850562 0x19e405f80750efa 0x5b430a862304b6 0xa3c1458287088e)) (q (w 0x1432026c04d02e6 0x2fe0bd8197095e 0x104438880f70a19 0xd8c131852b0562) (w 0x12ac194832d0762 0xf5426584df0906 0x147c05f851d0396 0xf341e483cb0a4a))) (q (q (w 0x2fe29483c50a5e 0x4f627881410a55 0x4540b880bf0a2d 0x2fe02687770236) (w 0x5ce05f83bf0b99 0x78e28081410c25 0x1d4c1b184110c91 0x13042588487065a)) (q (w 0x7c423984710942 0x14b4086812d03ae 0xf2431c81cb0cf2 0x7c437e8702825b) (w 0xc1c0f5433583ae 0xcd413c827d060a 0x18e40e5812d02ba 0x48c09b86790792))))))) (q (q (q (q (q (q (w 0x1d2c30286430346 0xc0429683310c46 0x45408c8173077e 0x2fc02687770236) (w 0x5ac1df852c817f 0x13602680bf02da 0x16c4257874d0a69 0xd342d240bf82f6)) (q (w 0x19ec037800c825b 0xa2c2d1809702e7 0x64409141eb8b4e 0x4b405f4191833a) (w 0x5b42cf81910b6e 0x7ac02681670b62 0x59c0b682f10d8a 0xf041cc40bf809a))) (q (q (w 0xfd4241829d04c6 0x1a0426585b709be 0x4b61e7825b07aa 0x4b42d3828b0e51) (w 0xd241708145025e 0x68c2d985550246 0x167c0db8711034e 0x16c40b682f10d8a)) (q (w 0x2fe05f804d02ce 0x69c34082e10aa9 0x7ae33d800c825b 0xd24204812d0b6d) (w 0x167c05f84110b66 0x2fe026816702da 0xd401d82530e29 0xb94091820b008a)))) (q (q (q (w 0x9dc0d381a305c6 0x4b6143809b0cf6 0x168c2d880bf0b52 0x59c0b6859f0d8a) (w 0x56a05fc04d05e2 0x15340bd82b1034e 0x190c0c8864d0e9a 0x5ce0b9861482b7)) (q (w 0x3f42f8809702b6 0x1342da815f0b9a 0xddc30a415b817e 0x19341ef815b0516) (w 0x190c3a681910a9a 0x1342da815f0b9a 0x190c3c0415b817e 0x57c2e680fd02b6))) (q (q (w 0xb9605f804d0b6a 0x72c180c3c10c71 0x120c26f846d03ea 0xb0c2a680650cd6) (w 0xeda182c3f5053a 0x129421f831902a2 0x20c002841d092a 0x9cc0ed81cb039a)) (q (w 0x131424881f303ea 0x13a426f84cf08d6 0xfec27384eb09da 0x96c182864d07be) (w 0x18541a5802f0492 0x1424172828b0cfa 0x48c1708145025e 0x69c0d186490ad2))))) (q (q (q (q (w 0x56c0db8711026e 0x190c32082f107a2 0x173407e857f0bde 0x2fc02685b502be) (w 0x1d9c372854c82a3 0x15a40b985f1012e 0x56e2f88097034e 0x2d400a80370069)) (q (w 0x68c09186e50126 0x3f42f886430362 0x18541bb854d061a 0x19341ef815b0516) (w 0x173407e81510812 0x2fc02685b502be 0x544096862282a3 0x16d40af85cd01fa))) (q (q (w 0x2fc02686430be2 0xd8c34281ae817f 0x1ab411985a6825b 0x1342cf85550a6a) (w 0x1dd42e54151877a 0x57c25484f90282 0x3ec07980eb02a2 0x3ae05f828f01fa)) (q (w 0xac4244842907e5 0x14d41b18761030a 0x1643ba86e50b66 0x16dc2d685a7012e) (w 0x3ac026859f0b46 0xa3c1de83bb0772 0x110c2de4151817e 0x110a0adc5370312)))) (q (q (q (w 0x1b940ad41738312 0x173c2e2825b012e 0x5440af87470b76 0xef41dd83b901d6) (w 0x14d20a8c0bf051e 0x169c2aa874f0eca 0xee402685b10b6e 0x6dc0bd81a7077a)) (q (w 0x2fc0d684a9026e 0x1dd20adc0eb02a2 0xe3419641b1851e 0x128423684b103ea) (w 0x99c241848909be 0x1d3c0e5854f00ca 0x191c31d864b0c0e 0x152a119c25b026e))) (q (q (w 0x180c31b874f0886 0x96c0db817b0c7e 0x1d3c3b3853c85cb 0xc160d386010aba) (w 0x1c82183c0650d8d 0xcd62a2833187be 0xcd43a783310c69 0x8cc1728305060e)) (q (w 0xeec1dc825b0362 0x46414783dd0672 0x4dc0db817b022a 0x54405f81ad0952) (w 0x10f20adc15b01d6 0x19c4329423388c6 0xf7c0d8861306c6 0x157c30683d105c2)))))) (q (q (q (q (q (w 0x69c0bd815b0c2e 0x6b42548137036e 0xee41dd83bd02a2 0x25a0a8c0eb017e) (w 0x96c0c286c700b2 0xe641b1811682b7 0xeec2d2834b0b5a 0x1ac32784f70492)) (q (w 0x56c29a80970136 0x16dc2d9813f0b4a 0xa3c026859f0b46 0x102c201840f01d6) (w 0x89208bc0bf02a2 0xf7c390824302fe 0x56c1dd85c482b7 0x46c09c813b0b7a))) (q (q (w 0x171c2e785cb022a 0x57c25485710b72 0x102c201840f022e 0x193a08bc0bf02a2) (w 0xeec2d6413980de 0x2fc02683d68277 0x4e404d415b822e 0x172c0a084f9012e)) (q (w 0x57c3a384a90b76 0x103c205811702b6 0x2fc14780eb02a2 0x45e36083dc81d7) (w 0xa3c13b4139851e 0x614158812c82a3 0x14d42d385ad018e 0x7ac035806f0776)))) (q (q (q (w 0xb9c1848555012e 0x16dc2d98151027e 0x16a409c84030816 0xa3c026859f0b46) (w 0x1712063c0eb017e 0x1d1c1dd81890e42 0x16f4035806f0a6e 0xf7c0a084f90c9e)) (q (w 0x173c2e580970136 0x46c201840b0612 0x16ec09c8151022a 0x31c0af87450952) (w 0x31e07580bf051e 0x18841ef87210bf1 0x186c304817b0362 0xeec1de8625036e))) (q (q (w 0x4dc08a811b0772 0x3f420784a90272 0x2fc07580c7035a 0x14540b885b4817f) (w 0x59c0b2852c818f 0x167a063c0c701d7 0x31c28a816b0606 0x16ca096c04d017e)) (q (w 0x13dc0a081398eea 0x5ac2cf821b01fe 0x4e209fc04d050a 0x6dc0bd85a50662) (w 0xeec35685ad027e 0x169c09685a9050a 0x45408d840f077a 0x5ac10d859f026e))))) (q (q (q (q (w 0x13405f80c70a2a 0x14bc0b98524825b 0x143428e83b90776 0xef428f825b01ee) (w 0x134063815f0a2e 0x4e605f812d02ca 0x143c0c887670a5d 0x6dc3a781a70a1a)) (q (w 0xf6409b85290272 0x145c20783bd0a3e 0x59402680c702be 0x4f209cc12d017e) (w 0x147207fc0ff0eea 0x5ec3ba852b0662 0x14bc29280ff036e 0x148414283b90776))) (q (q (w 0x46c1de851f0272 0xf642078137022a 0x4b40af81650a2e 0x13602680bf018e) (w 0x1c4205fc3df03dd 0x72c31d40ff875e 0x4c4088411b8c0e 0x70c0ea401d803a)) (q (w 0x4c61af8384825b 0xdba09cc3b90e71 0xd5c1b6413d86ae 0x536081814c827f) (w 0x7720a8c1bd03bd 0xd6c18c415b837a 0x2fe1e880be83ab 0x8820d2c0ed0349)))) (q (q (q (w 0xab437141dd85be 0x7ae0a0844483bf 0x12b2076c0ed08dd 0x107400241ef81ea) (w 0x1620c80048437 0x53208fc449023d 0x11d40fb414d889e 0x89623b81f68443)) (q (w 0x7da121c47b03ed 0x11fc11341f788fa 0x75625381d4844f 0x89a172c4c5076d) (w 0x137c172422789d2 0x47e26b811e85cb 0x12110c4d70441 0x1364112400589b2))) (q (q (w 0xc0e2638466844b 0x90a10dc4950435 0x117c2174243892a 0xc1e22f843a860b) (w 0x1172184c45f0865 0x117c0a6431988be 0x806100800c829b 0x320e1c1c30019)) (q (w 0x6e400643318bce 0x7160e2800c8373 0x320fdc1fb0019 0x16240064207840e) (w 0xd6e2f1800c866b 0x321b6c5d30019 0x16ec006436f8bae 0xe362fa800c870b))))))))) (q (q (q (q (q (q (q (q (w 0x321dbc5ed0019 0x146c00643d98bb6 0x10662ef800c8807 0x3220ec5a30019) (w 0x14ec006442989fa 0x2e005820a801b 0x752004c0090415 0xf440ee41d5820a)) (q (w 0x7ae1a581ea83bb 0x17f2105c1090659 0x1a8a217c34d0686 0x10ce32180090016) (w 0x10ee037807b0669 0x10f60a183630919 0x10fe19d83470bf9 0x110e0c181850a69))) (q (q (w 0x11162d283410b59 0x1c3a223c771064d 0x644224c1b7028a 0x57400e80b4889f) (w 0x19841ce832688bb 0x97420d439d8cba 0x17c135441b84be 0x118e12281f488bf)) (q (w 0x98c02c83b10e55 0x119e34b865d04d6 0x1b32237c1450245 0x1c43a1447185a2) (w 0x190c237850888e7 0x11de34682f888eb 0x11ee14f82d108e2 0x98a23ec1a70ad1)))) (q (q (q (w 0x196c132447f853e 0x126424b86970cde 0xc74261448385f2 0x12260958110890b) (w 0x1236004800b0709 0xdec1f282a50d65 0x11c41ff83fb05ea 0x414193857a88e3)) (q (w 0xd8c19244918202 0x6ec0e085e10be6 0x12861ef8768892b 0xe7222dc45b0315) (w 0xfc2252c363054e 0x6060c083e187c2 0xfe2253c3630df5 0x6ec13144a9826a))) (q (q (w 0x4d41ff44ab837e 0x884259813c895b 0x90e12184b48973 0xf8225ac3570971) (w 0x1dc4268417d82fa 0xd741ac83f687c3 0x12ee16c82f88973 0x12f6004800b06b5)) (q (w 0x134a260c2d90d01 0x172424644c5873e 0x8341088700891b 0xe0c0f08238841b) (w 0x10e1758043049e 0x187c005800907b1 0xbf437581f48473 0x131e12e82628707))))) (q (q (q (q (w 0xff61ff83a307f9 0x194a13dc1d704f5 0xb642b543ff88ee 0x133e1ef8712899b) (w 0x17c24144d785b2 0x97423f44d98552 0xed61a583b484bb 0xbe223fc22904ad)) (q (w 0x126417b44dd854e 0x119c0bd872e89bf 0xa9c1b1870089cf 0x11c61be847089d3) (w 0x13e617c869904c9 0x4c227ec69d05f1 0xa9c32c422d845a 0xda40e8865689ff))) (q (q (w 0x174228dc6610d2e 0x14c60de81bb03da 0x10ae1d383ad0855 0x126c1d186c907a9) (w 0xfba1d1c2f90e26 0x7f416543ef8306 0x1a7426941fd859a 0xb3620683dc8597)) (q (w 0xe461b183df0721 0x52e1fa812f0295 0x1b5c0cf82c30e22 0x165c07e8409089e) (w 0x14ee21d80968587 0x6da2a4c3c30b19 0x165c22781910296 0x155e0c887108297)))) (q (q (q (w 0x16640a583470319 0x1a242c780650aae 0x14cc1e68729050e 0x3f4204844f0586) (w 0xee42cd81630b0a 0xbc42cb83c50b06 0x10f42cc414b8b16 0x19ac2438353097e)) (q (w 0x63603283390562 0x164c0c686c10b1d 0xf741df83bb0b06 0x52c2ce858b051e) (w 0x3ec27a80f30a66 0x1b820c6c0fd0b0a 0x132c36183d509c6 0x10ac0e584e704c6))) (q (q (w 0xd041e485928587 0x58c2c1842b895e 0x6142c5818d0b36 0x3cc29980fd0b0a) (w 0x160a0c6c14b0b3a 0x16140b1843d8796 0x113e0c6858d01fa 0x163422783bd0b35)) (q (w 0x1da4391418d831a 0x50c0d784610cc2 0x50e205859907be 0x12bc205c3cb0b19) (w 0x160c1e485930682 0x6340a1859b02c6 0x14cc27a8585030a 0x31407980fb01fa)))))) (q (q (q (q (q (w 0x3ee0a5859d0b16 0x25a0a1c40b0b05 0x12bc0c6c53300ea 0x113c0c2818c889f) (w 0x164c1a085830286 0x28419a41438b16 0x24c0c980b1002e 0x2fc2a940b18b2e)) (q (w 0xac402c85330162 0x139c3378267053a 0xf5426584c90d2e 0x163c0e583cf04b6) (w 0xd040a182870d12 0x160c2c582f10b26 0x2fe1e485828163 0x58c2c183c90161))) (q (q (w 0x2c607d814b0b3a 0x163a0a1c3bf0b05 0x1ac13c853306ee 0x10ec19a83330b1a) (w 0x1d6c2108268831b 0xac41f984e10d42 0x1ac19e83630a66 0x72c3ba83350b32)) (q (w 0xeec1de85930b1a 0x60c147809700b2 0x166c147867b0286 0x52c2ce858b0162) (w 0xa3c04d40b181f6 0xf72134c0fb06aa 0xf52199c28f081e 0x2ce364875b0166)))) (q (q (q (w 0xac40ae80750a65 0x41c0aa83ed0b06 0x5ec192832d0756 0x10ee143809682ab) (w 0xf3c133858f00b2 0x1b0c26583d5074e 0x12840aa84b10cba 0xccc2cd80b309c2)) (q (w 0x3ec2c581cb04d2 0x164c1b180b10b0a 0x2ce0a5859d0b32 0x2cc0aac6890135) (w 0x552059c0fb05e2 0x26a0aac0fb05e2 0x1cc19a426981f6 0x163c0d5853300d6))) (q (q (w 0x167402c8269050e 0xeec2cd80930296 0x2ce07d80b302aa 0xce41a383330b35) (w 0x16142c585990166 0x1d3429940b38162 0x55607f858306ee 0x161420880fb0b2e)) (q (w 0x52c2ce83df0162 0x104407d85970e22 0x6ae2c780b10b0a 0xf7c2cb81550e21) (w 0xa1c344858f0822 0x52c2ce82f10136 0x2c42c280b301f6 0x2c40d385848167))))) (q (q (q (q (w 0x9a6035833482ab 0x63404b444f8a66 0x3ec1df85830cf6 0x166c199828f07be) (w 0x16740aa85530db2 0x55605885850296 0x1b020c6c1cb03e1 0x2c42c28333050e)) (q (w 0x882250c1550b1e 0x4fc2a984b305ba 0x4a40e481cb0ebe 0x114c1f681f502f6) (w 0xc4c18a829d0476 0x161c2cb85990822 0x132c33083df0b2a 0xf341ea84d3073e))) (q (q (w 0x9ec0f94129859e 0x162c14380b3004a 0xe2405e831084f7 0x88c094827b0476) (w 0xe7c34082cf07f2 0x132426986610cde 0x166c1e683d50996 0x5542c782870942)) (q (w 0x2c42c280fb0b16 0x16741ef80b3004a 0x95436840bd8296 0x4a61438411062a) (w 0x95412880090069 0x241b8832e8297 0xe820aac0190036 0xcd40a4800b06e2)))) (q (q (q (w 0xb8c0a58155006a 0x165c14387630252 0x16642c981ab0822 0xccc2cd83470682) (w 0x3ec2c580bd0672 0x2c605980b10b0a 0x2ce1a083c70b25 0x1a242c680fb0a75)) (q (w 0x562058c2f10162 0x198c17d40bd884e 0xbe4345827281f7 0x52e1e683d48253) (w 0x55617c849b0d92 0xb3c16a82770b1d 0xab40c483a28357 0xf5416582fc8447))) (q (q (w 0xb641ef81de84f7 0x154c1e1859d03bf 0xb76078853301d2 0x194c1ef86f109d5) (w 0x161217dc2ad0312 0xef42cd816305ba 0xb7605885910a76 0x155a188c34707a9)) (q (w 0xcbe2cc8315880e 0x9ee1a3824504f5 0x120a1b8c3b90b39 0xf7c153871302ae) (w 0x7bc06784f48743 0x165c0ef85330742 0xb640d182dd0b1a 0xee42ce81a70aa6))))))) (q (q (q (q (q (q (w 0x9a2250c0b10b22 0x14cc134c0970cf6 0x16740d3855303be 0x6d405885910772) (w 0x31413441b58942 0xb640ef83a10a66 0xb742c681a70aa6 0x113a134c0b10b22)) (q (w 0x9ec19743a18192 0x25c33d83a10b16 0xcbe1e682d90b2e 0xe8603282a90905) (w 0x113e06280f10a66 0x166c134859d065e 0x69c2a982d9036a 0xb742c680b10b22))) (q (q (w 0x9a60e58722836b 0xa9c1b8432f84ce 0xcba257c2f90943 0x19bc24c86970cb6) (w 0xcbe06884af092e 0x167415382690e5d 0x126419781570772 0x166c16e858d095e)) (q (w 0x2c42c880d102c6 0xb642c581b50b0a 0x9e2197c0b10b22 0x36c24144af8116) (w 0xcd403585330552 0x1d0433d809700b2 0x12643a082f88a77 0x14cc15487070d2e)))) (q (q (q (w 0x96c29d80c501c6 0xcbc2a984af0b1e 0x6d42c281630b36 0xb742c680b10b22) (w 0xb760788096836b 0x74c263432f80ea 0xfc22586b30436 0x2e40be8021007a)) (q (w 0x1a5c330851b0176 0x128c24c809d0466 0xbe40288057024a 0x5740d583350222) (w 0x64c2a984f5002e 0x26406280e301de 0xf142ce82a7012e 0x16542c3856d0b2e))) (q (q (w 0x161403a80b10b22 0x164c0da8583065e 0x6d405f40218b1a 0x39c04b40218042) (w 0xfe0da8142807b 0xf403c806d0669 0xb3c13b8740807b 0xf14329859c80a3)) (q (w 0x27639d84970cde 0xfc2cd83cd00a2 0x36c2c681b50b06 0x8429980b10b22) (w 0x154c01e84f4807f 0x154a01ec0c901b2 0x1b416c809701d2 0xcd4074867a80a3))))) (q (q (q (q (w 0x27416c80510aa6 0x16142c683cd007a 0x160c0108533007e 0x860588591036a) (w 0x160c01083bf0b35 0x6d42c183cb036a 0xdf41f286b28043 0x9c41fe83fb043e)) (q (w 0xff201ec65f0cde 0x134c337869d08e2 0x15241e683d50992 0x16542c3856d068e) (w 0x68c0918125048a 0x69c2a982d90b2e 0x1461dc859a807f 0x2c42c58591007e))) (q (q (w 0x2761e28582807f 0xd1c0d384c10aa5 0x162c05885910b36 0x98a071c03f0b3a) (w 0x1264073c69704d2 0x44612d82a705ea 0xa342c7858d0e82 0xfc2ce80e30512)) (q (w 0x840588591048a 0xbec299403f8b16 0x52407f874f0b06 0x38e12384f501f2) (w 0xf4420685970222 0x163c2c6874106e2 0xf52088c289051a 0xbf424d86c90166)))) (q (q (q (w 0x5f6088859b018a 0xab417a84230931 0x1c440bd87590a66 0xf0c2ce859702fa) (w 0x165c1e1859d01c6 0x166c2c783cf0522 0x162c01f85990222 0x38e05885910042)) (q (w 0x4442cd80b30d01 0x38c2cc84070b3a 0xfc2cc81110522 0x2c42c880210b16) (w 0xf1422785828167 0x90a071c597062a 0x8f40f4813f098e 0x1a741f682f50422))) (q (q (w 0x13bc09286970cc2 0x194c091834109d6 0xf7c15381a30d02 0x161c2cb80e30b3a) (w 0x166c141858d0b2a 0x2cc1e685990222 0xfc2cc81110b36 0x2c42c880210b16)) (q (w 0xb640d38552807f 0x2c42c8803f0167 0x166c0b1809c807f 0x38e01f85850772) (w 0xcda088c2890e81 0x4fe1bc808b8116 0x5ec0c9842b0a65 0x1dc4194417d8b2e)))))) (q (q (q (q (q (w 0x57438d8107090e 0xf5403a83a5074e 0x139c0c284cb0a66 0x164c1a081cb0586) (w 0x102c153817d0792 0x58c2c1859d0b0a 0x1614071858b0b36 0xfe0588591007e)) (q (w 0x5f603980330125 0x164401f81110041 0xf4432941118162 0x39c0dac4eb0357) (w 0xa342c682a704b6 0xfc01082890b1e 0x16442c580e30b3a 0x50a010c1110162))) (q (q (w 0xfe0b7859b02c2 0x117a058c0210a26 0x5a421e40e38396 0x392073c0210a26) (w 0x1632072c18f08de 0xbe2073c2a701ce 0x5a404e41118dfe 0x13f204ec0210a26)) (q (w 0x194c2a984ef019a 0x16740738161834e 0x2c42c283cd013a 0x2762cd80210a26) (w 0x272073c3510115 0xef42c641438286 0x840b08512831f 0x63a0b0c0b10b0a)))) (q (q (q (w 0x55c0b083a704ca 0x1a5c04e87130286 0x50e1ef82f90932 0xdc20abc37901cd) (w 0x89a0a1c09d0286 0x197c1bd81d903ba 0xef414941618cde 0x12842c641dd87ba)) (q (w 0x50e0a1809d077a 0x6da0abc15707ed 0x63a108c0f508de 0x162c1228665054e) (w 0xf7c20685990e4a 0x2c42c284050b3a 0x27604e83bb013a 0x274072c0e50349))) (q (q (w 0x37427a80d50a66 0x144c0a180cd0aa6 0x2c42c285970042 0xfe01f8584813b) (w 0x272058c0210a26 0x1daa04ec0b10166 0x16741b183cd07be 0xf242c9833b078a)) (q (w 0xcd2058c3bf0b36 0x3dc22e807f00e2 0x2c414e82b10a66 0x16741e4809d0b22) (w 0x1fe1e5858d078a 0x132c34b80e30b15 0x14cc15883c90b26 0x1664208871101ee))))) (q (q (q (q (w 0xf2c2c6859700fe 0x84289809d0b22 0x162a03fc3c50b3a 0xf3403f83d50682) (w 0xefc2cd83c90b26 0x7ca03fc597075e 0x62433940b188d6 0x142059c3df0562)) (q (w 0x144c03f858302d2 0x1a1c27640518042 0x92419e865303ea 0x1d6427a8599005a) (w 0x14cc07b819b0422 0xef42c681cb0166 0x166c04e8591081e 0x165c0d1812302d2))) (q (q (w 0x84289807f0b06 0x5a42cd87230b16 0x84289807f0b06 0xb4028859c805b) (w 0x163c1428276805b 0x166c0d3855305c2 0x144c03f858302d2 0xb3c04e85910042)) (q (w 0x1d74133402d805a 0x16741b1858b0396 0xee42cc85930672 0xa143ba83bb07ba) (w 0xe941d383d10b1e 0xef42c68061005a 0x166c04e8591081e 0x160c010851302d2)))) (q (q (q (w 0x84289803f00fe 0xb60e5826a8043 0x137201fc3e107a9 0x14624c80cd05b2) (w 0x1fe0db81790899 0x12aa04ec40f0625 0x1be426440b3854e 0x5e61a183288287)) (q (w 0x6e20c7c4c503e1 0x130a0d1c00b0012 0x5e20d2c48107be 0x5e60e081bb0212) (w 0x572108c0e9012d 0x8c413c407f80fe 0x1342c3421b84ee 0x2ee06280ba844f))) (q (q (w 0x90e0df81bd0ded 0x15a124c0c505f1 0x17940d1426980da 0x6f40c783d48347) (w 0x1bc0dc42938376 0x3bc27d41b980f6 0x7b439d82470a72 0xf54269839f0d3a)) (q (w 0xb0e06281bb037a 0x17ca170c34d0b0d 0xb84340432f8782 0xcbc0d3855905b2) (w 0xf242d0432f8b72 0xcbe197837182c6 0xcbc113c2270bb9 0xcbe1dd85ef0ba2)))))))) (q (q (q (q (q (q (w 0x16821f0c4250a61 0x50c1ea440b82ce 0xf541a085d08287 0xb4c138865f0992) (w 0x108e1e781bf037a 0x6f41dc87050be5 0x108c2f783bd0baa 0x14e2212c32f0bc2)) (q (w 0x17cc0d18223058e 0x25c1e18297018a 0xb3c1e585a104da 0xa0c13b82790462) (w 0x17441a084250bb2 0xbb20d1c32f0bc2 0x6e40d14223852e 0x17cc1e285a08347))) (q (q (w 0x1a5c32e80b302f2 0xd042ea814b0996 0x17840d185d10b0e 0xa242574179865e) (w 0x17640bc85ef0347 0xef42f74179884a 0x5e60bc8226865f 0x7e00d801f0131)) (q (w 0xcba0dcc1b9012d 0xf2c2d0422782c6 0x89e2dc8227065f 0x1764212c2cf04ed) (w 0x161c1a184230746 0x3c429c82ad018a 0x6e411380fd0bba 0x1762113c3bd0bde)))) (q (q (q (w 0xa2c14185dd0846 0xef42f782270747 0x25c07c8034844f 0x102a211c01f0132) (w 0x5e42c3842300fa 0x60c19743a38746 0xef41d185ee8307 0x60e11381830b72)) (q (w 0x17742ec83cf0285 0x6fc0de828b0506 0x17ba0a1c3bd0bde 0x60c2f083bd06e2) (w 0xab412383e08307 0x3e42ee853909f6 0x6e406280fd01e2 0x50c0c185b90ba2))) (q (q (w 0x17441de85ef05c2 0x50c1e185f28287 0x7c1dd812c8287 0x4b60a18179003f) (w 0x177405983b90be5 0x1b0c096828f0167 0x17aa096c1430baa 0xa3c1dd8775092a)) (q (w 0x90c2ee81838772 0x2ca096c12d0962 0x1a5c0a185d50306 0x2ce096848f0cba) (w 0x2cc2ec8289003d 0x161a00fc14302f2 0x7c2e885e1068a 0xb0c049401f8776))))) (q (q (q (q (w 0x98c298805905e6 0x9434b839f04ce 0xf5414984cb09a6 0x50c2ea81bb037e) (w 0x7c2f785d105c2 0x7e00f85ef079a 0x161c00f804d0bb9 0x2960528056803f)) (q (w 0x2ce036807906dd 0x4b6035807306dd 0xaa438380c90e19 0xa9c1ef86668287) (w 0x174033841e82f3 0x6e6153872e8307 0x14a4004800b0805 0xf7c0c486da844f))) (q (q (w 0x91c06782fc8487 0xb0e14880968527 0xb8615681850e25 0xfb2197c2d907f5) (w 0x15ec1b184910dd2 0xe8e0e5857286e3 0x4041f0c1cb0651 0xf142c0440b820a)) (q (w 0xd0c1e4857a8847 0x10ae2b683bf0afe 0xaa421ec0c90905 0xb6434084228897) (w 0x15e42b881a70aa2 0xefc2bf804d02da 0x10f2211c42b0ada 0x572215c2a905b2)))) (q (q (q (w 0xb4c1fb443d80f2 0xa9c335444f87be 0xd04273875088bf 0x59c2b644718396) (w 0x15fa248c4230ade 0x12562ba8491077a 0x15b2250c1690afd 0x12ae211856f02ca)) (q (w 0x55c17a838b06e1 0x12641ef82d3089e 0x55e24a82a709d6 0x15ec2b981a50e35) (w 0x96c08281030776 0xccc2bc8495054e 0x55a0d2c4910afe 0x41408183df05ca))) (q (q (w 0x6941a9857d04b6 0x55e24a84910afe 0x15b40ab804d0af1 0x15bc0af856c82af) (w 0xdc62b881a58846 0xfa4195415782ae 0x109c261877102b2 0x99c2458481090e)) (q (w 0x15bc08281010206 0xeec2bd83a30846 0x108c2b7806104b6 0x128424a81570a22) (w 0x108c2b781570a22 0xd0401f840a80c3 0xfe1e0857b0ae6 0x1602081c17b02b1)))))) (q (q (q (q (q (w 0xfe2bf8061007e 0xbd2082c4ab0a21 0xcae122815785a6 0x1842c083b9007d) (w 0xfc1e18574807f 0xfe1e880610b02 0xf7414481650a21 0x15c4206803f0aee)) (q (w 0x108c2b7856d034a 0xa24360406186a6 0x416082803f0aee 0x6962bc84ff0ae5) (w 0x1842be8101081e 0xeec2bd83bd0aea 0x6921c5c3b90b02 0x16041c583dd050a))) (q (q (w 0x4041dd83b90af6 0x1842be803f0aee 0xdc408283bd0aea 0xfc248857e807f) (w 0x7e00f8518807f 0x2ca030c1c103a9 0xf3c3bd40b380fa 0x41616f81608203)) (q (w 0x820b0c0d509b1 0xf4422741a582da 0x756107820c8383 0x7da082c23f0209) (w 0x1472106c29f054a 0x832015c02b0dde 0xfc38d82670306 0xa7e31a84bc841f)))) (q (q (q (w 0x9e413b82310535 0xf5416582fe8537 0xabc35b82628597 0x1a21b8c6610d2e) (w 0xe2e01f84150862 0xb2a1d1c06d012d 0xd0430143e9848e 0x1aca205c43f0c6e)) (q (w 0xca4193821306ce 0x11a40ad4213807e 0x1601f8004864f 0x107a20ac03f0835) (w 0xfc08f441b807e 0x107e01f86b2823f 0x60a01ec03f0079 0xea4367403f807e))) (q (q (w 0x14b414186228307 0xa0414685208847 0xa2428f44238846 0xa34309443f8c12) (w 0xee430b444f8a56 0x12460af802088d3 0x125603580730d45 0x10fa250c3bb0c75)) (q (w 0xe4a21fc3d30846 0x2420c4393848a 0x7da255c62b0016 0x7640f644bd8836) (w 0x8226cc23d098b 0x1421a44e7818e 0x10d6029838a800b 0x13fa25ec1c90979))))) (q (q (q (q (w 0x13431544ef8212 0x13ee0b3859689eb 0x159227ac4f50b2d 0x13ec2d844fd834e) (w 0xc9e20d832689f7 0x1446199808b0955 0x8228cc3c50c8d 0x1bc04b451b809a)) (q (w 0x14e603780988a63 0x71229dc1a50c85 0x3bc04a807300d6 0x28e0518056812b) (w 0x82410281ff0a21 0x5942cb41ff86be 0x7fc29483bf0b62 0xefc24885b083ff))) (q (q (w 0x16c20ffc1ff0b92 0xef430883bf09de 0x18041a886350b2e 0x146c31583530c7e) (w 0x25a0ffc39703fe 0xd9420f420580ee 0x1c7c38d420986ce 0xd96153847086bf)) (q (w 0xa8e0e582a3098d 0x13f21b3c11f0965 0x96c1b8439785b2 0x6e00d826c86e3) (w 0x7fc32186810a31 0x17240ff853a8967 0x190c25984fa898f 0x3c410244b383fe)))) (q (q (q (w 0x13ee0e58694840b 0x131c259839709e9 0x12ce1418276872f 0x7fc321834d0c01) (w 0x98a0ffc597072e 0x5c401041d183a2 0xf7c1b881f6872f 0x117216dc2db05be)) (q (w 0x65c22e41a18342 0xf142e742df80ea 0x14541e2852e86e3 0x3c416f44c7854e) (w 0x3c407c84f285bf 0xac41e2863089eb 0x148c14e82df0a86 0x13f618d8101072e))) (q (q (w 0x170c27e83c90c4d 0xf142a744fd8b56 0xc6c1b884c705be 0x131e15482a7053a) (w 0x87c041841b0419 0x8c0d383fd0aaa 0x12e40e984c70b3e 0x197c337826704e2)) (w 0x115426584c90d2e 0x7c12d83cf07aa 0x1340d284fd072e 0x838202))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19948382936384840604368900),(4,1053962173398220933),(5,1053962173398220947),(6,85771705942044),(11,103366240837765),(13,8117540287059636330629),(14,15302172813),(15,548888),(16,40),(21,83572547723273),(22,12544240884268099248148),(30,562166078558502926064665007891044213735468),(31,15089819494550180372486),(33,1085485721589112977),(38,1843241),(40,15348254072611786711065),(48,27381235811),(63,633896029395852145253445492884),(65,2454429084098868805409940795891732),(69,136905171468385),(74,7969889742490304651400),(78,75263934305763913476087968),(81,105563653570707),(82,120407060545683),(88,15200585535083281694728),(89,99516071190612),(93,10552262741380997267470),(94,15975150612950527803412),(95,15368355880),(99,136351522684969),(113,102762421323924269040902169),(114,9445786914165638799505),(115,136905171443809),(117,136349642825769),(118,9445786914167115210897),(125,14056855885013754445856),(127,9445818461905300660384),(128,4464580490782332067860),(129,11364045558875070693396),(130,1860048774350102601),(136,4501537032073783246880),(139,140754200232151),(141,1135032458745126981),(143,1751958533056086060),(148,292183169190877664491052728342),(150,954849442934202452),(152,16108085454),(156,136897519493157),(157,136901278072884),(158,13429788193594314162220),(159,136904767823969),(161,29319919496391666742583325),(165,25233924200),(166,1842004136921817106),(168,1468220762757849094),(170,4464580493531580956704),(171,1585320401323090000),(173,1468216364308684806),(176,436900846605934617),(185,309515538334606165947242061853),(187,99515734925349),(188,4612172460519766794272),(190,720662262310903941),(192,1711436584052023325),(193,25636356147),(198,99135754586077220420763656),(199,13909313446075121041416),(200,139103925969085),(201,128655545507997),(208,68916889100672946209530004),(209,136903627317345),(210,991297),(213,210015110283351),(216,136905372737689),(217,9298131890185667027068),(218,228706807955543),(220,15385147560759206117436),(224,1720443784515035223),(225,13221642372),(226,13355860100),(232,12544240884268099321933),(234,15385052987366054699085),(238,9445854489604888641688),(239,563003283292282909),(241,8855391997672062066729),(245,4169450589554852831249),(247,9445786914167450738833),(251,15053020595190753755202),(253,13758513284),(254,1135030266232471708),(255,235),(256,13892731012),(258,972894630453682329),(259,14698037380),(260,2292182188181463838263381710028846),(261,107598382910851808959569961),(262,123314344747336099095494722),(263,3791270980257251462960290220463081835398078470),(264,972883633055670420),(265,3969686470582679748221268326546125840978395172),(269,14497276111),(272,14352044320389790793794),(273,1008928926910234782),(274,14499618272979467206722),(275,981897982155882520),(278,16108085457),(281,3547423),(284,981902380337037398),(289,1711436584387518493),(292,1585355586030780508),(302,1531277205727518788),(308,99516138332307),(317,36574359983904018504687648),(329,12986944728737324982289),(333,1008925078216491163),(335,1026940575633997924),(337,12544348975607361216585),(353,74961665921338909939409044),(357,36574359943371621724192800),(358,1121528813937426625),(365,1032565307809771293662220296258),(366,972883632921452692),(367,8412706195644597117081),(368,37783433305411992103944221),(370,15385134061506068627506),(381,4612217496516040237085),(384,139104864895076),(385,3252551),(386,3350799),(387,3350811),(388,3350805),(392,1693419988264558665),(394,1139543212580937888),(396,3350845),(400,99135643779503741924089881),(403,23576710133423741717233668),(405,12987016787981905879113),(407,1720442135784464415),(408,9798975595),(409,1121523865665151129),(410,9798975528),(429,125354124542052),(431,14056873898312282554441),(434,448172077617814162800781205577),(435,1643872141999194156),(438,9798975560),(439,116558031519828),(440,105565263986752),(443,4612235505416387600413),(448,277332120402534598015944507438),(449,257520848090832965900827885576),(450,105562915242048),(453,163423802254450952530827460612),(454,138548264075388),(456,37783285803525795176292400),(457,111225344864159682557190192),(459,991257),(460,1026919676791791668),(462,126035128867289459990429732),(463,3514697),(464,3579091735397427052573),(465,972877036053012627),(471,128655814009013),(474,1080989261941514281),(475,131951194308720),(491,136901277941812),(492,117657543147606),(496,107598235323386772274618404),(500,299617156656100325164117655569),(503,14020088513050138124341),(510,25636487262),(511,4612217496516040556576),(513,83572682686488),(517,131956697145449),(522,262468981064678267941168398340),(523,1540284404713824326),(524,123155101286496),(526,98965845475380),(527,262470492037476332793191841836),(528,13134568226422340083780),(529,977398225181523992),(530,14497275999),(531,3547445),(532,80274013585424),(533,436895895179730964),(534,62870636653085369849487502),(535,125352446599209),(537,1117012568181407864),(538,163423802254450953630540414980),(539,3350807),(541,1013428124397019284),(542,846776246755074181),(543,1121515609998917656),(544,1085496166010273969),(545,810733703222796349),(546,1026919679208005684),(547,15680218908594258329636),(548,9445786914167584981137),(549,3579091735395950632980),(550,128655344148645),(551,9187559531922454118424),(552,594280135524861878253524885588),(553,563016480854868028),(554,4464580491881843695638),(555,37783433354950489835978772),(556,7895855044022208176169),(557,117268165960611931365933084),(558,68916889132202541647634580),(559,12544348973408069525524),(561,99136086640987943144554504),(563,1032498818955718821412696924228),(564,136903425753172),(567,1053948428160475281),(568,448172077617814162800445661257),(569,99516473909395),(570,9150454357554480742416),(571,1724931989905834016),(572,14610298737421724516418),(573,531478088451268640),(574,136352394838046),(575,1080987069898653895),(577,3579091739247865233428),(578,1022575349041144902542183407666),(580,125356205187204),(582,981897982156210240),(584,532533),(586,1116979029519540344),(591,302093037066762025235068084265),(592,138555176222820),(594,1032479775865302696979031826468),(595,1711436585461653596),(596,1720442135784071215),(597,1008926177124515936),(598,1720439935150202927),(599,136903694934113),(601,122060220833945),(602,307042983687519092713074475052),(603,3449175),(604,210014640627806),(605,1585320401322639391),(606,17614096571487847391846150224063021060),(607,3481969),(608,563016480854908959),(609,15237560108916392214578),(610,99135754523024077261185092),(614,1134993975838253151),(615,4612122919274463854624),(619,4612122918172804513823),(620,99135754568063921825587268),(622,12987070831177568526368),(623,15348127970173423058976),(627,16644472984),(628,1032479775865302696979031826500),(631,309519165702428380786294431785),(634,869283249036427280),(636,29319919527918515347783700),(637,107598235323379625314820132),(638,4543559364143094713693121773207572),(639,37783101282034714451451940),(653,225),(664,972894628239057043),(668,972894627769245832),(685,86871217569822),(808,99517413433477),(810,12618104422856248696854),(812,37783101282031965672382500),(813,25636356179),(814,3416421),(815,3383639),(816,3416445),(820,37783433323428041827393568),(821,1531274456680013844),(823,3383679),(827,309521886228293921513503588400),(828,12147720312),(829,118757994471557),(832,68727597760606),(833,3579082729299831734292),(835,3449161),(838,3137889),(839,36573474423088291454156820),(841,977365238222078024),(843,3416405),(844,2892117),(845,12654903335411828523040),(846,3514721),(847,1720443785052012638),(848,3449173),(849,136349240819832),(850,29319661241973535297241117),(851,12581116359116990316576),(852,12544348967910376710164),(853,136901278269492),(854,16711122996),(855,9150274193224595308596),(856,16979525716),(858,16979525684),(860,8053653556),(861,140754200436952),(862,977365239832690760),(863,2924885),(864,15638134999),(865,3514709),(867,4612068869479717904404),(868,3449209),(870,210014640521307),(875,9445872482559699689625),(879,208915598639164),(886,257520848090832965900962103304),(889,1589839396126556220),(890,37783433305410893599178784),(891,1540284404713799750),(893,208915598770268),(898,563003285574426694),(899,12544222866021097578525),(901,107598124629397786098835497),(903,15705055404),(907,3547433),(908,12080128025),(909,12544240884268099321929),(910,14020088513050473963612),(919,15385147558010427047996),(920,99136086627470547662479430),(921,3481929),(922,1481731012152557588),(923,12544222866021097775172),(925,12986944728738130296861),(926,1585389670891225120),(927,136904298913990),(930,117660629778485),(931,116561118134325),(932,1153058409375522969),(934,128655814008989),(935,9445786914166779674781),(940,9445818461905300488349),(941,3449189),(942,12581165904211053658180),(945,77380144799408473029337248),(948,14020088513050473963580),(951,1013428676367425684),(952,3481957),(953,107901241469467436509331485),(962,99136086640974748669059080),(963,37783101313563760603562032),(964,99135754491495030840434705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2654326,get4 s2654326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2654326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151220dc3c90a49 0xe5c20d83c905be 0x20c1b882a9053a 0x1340d284fd054e) (w 0x131e0ff870e8837 0x16dc288c3c10b59 0x69427e82a70836 0x20e0808083009a)) (q (w 0x106e2a783c905bd 0x1341e286810c61 0x14661f283fa89fb 0xfec10f83e303ed) (w 0x59c2d543e387fa 0x1227ec4fd009a 0x7c39d80630192 0xdc42cf400580a6))) (q (q (w 0xdc61e2851480c7 0xa9425c801f07c5 0x14a6161837087c7 0x106e2db841b0a5d) (w 0x14a2256c4ad0239 0x56a020c0410176 0xbc425680410526 0xdc427a85288083)) (q (w 0x89423280408177 0x10601184b9003e 0x104067821d05f9 0x27c042841b0176) (w 0xf8c1828307086e 0xa9415380630a32 0x44131825d053a 0x14c1c5800f0026)))) (q (q (q (w 0x59c041800500b2 0x1a741388023034a 0x8cc34b865f0cde 0x132c26484d30e2e) (w 0xbc41ea845509aa 0x9bc13083d309fa 0xe5c00f825b079e 0x76c01381f0800b)) (q (w 0x18c41e285aa8023 0x14e16980048083 0x64a031c1ff0245 0x7fc1d7408383fe) (w 0x27e0ff874c810b 0x7ba05dc1ff0e9d 0x7fc07f412383fe 0x56e0ff844c81ff))) (q (q (w 0x220c8c1ff0321 0x7fc224400983fe 0x7be0ff846e8327 0x3b2005c1ff0015) (w 0x7fc22040ed83fe 0x8960ff8314843b 0x1fa182c1ff0eb1 0x7fc072407f83fe)) (q (w 0x7fe042815c81cb 0xc1e31383c90b55 0xc560298167009a 0xdc607880fd0a85) (w 0x107207fc41101fd 0x5dc1f943af8012 0x5342424177873a 0x6041ef82db0df6))))) (q (q (q (q (w 0x132434b866104c6 0xf3c12d83d50996 0xe5c00f8167000a 0x130a02dc05b062a) (w 0xc2418e806900aa 0x74c1ef82db0df6 0x132434b866104c6 0xf3c12d83d50996)) (q (w 0xe5c00f8167000a 0x156080805b062a 0x16ac2e182df0a85 0x47c22d405b8a46) (w 0xac428d805a8203 0x59c02a829d054e 0x15618a831b072e 0x154169851b0c51))) (q (q (w 0x102002c1a5000a 0x140b3804d00a6 0x132c3308176800b 0x1c6a020c36307aa) (w 0x2c1d740538d2e 0x47e1b1832c80ab 0x10620a6c3c90341 0x14da0bbc06b00e6)) (q (w 0x18a079c0fd01e6 0x2c00640638352 0x73425e41818012 0x6a620883048343) (w 0x82030c06105c9 0xefc2d54005800a 0x17c29641cd8c5e 0x1ab42da405f8a9a)))) (q (q (q (w 0x76405842db8cf2 0xd7c1f840b1820a 0x1d4041815c83b3 0xb9634c871a8107) (w 0x98a094c0cd0251 0xb5409443098eba 0x84e1d582128253 0x416082846b09b1)) (q (w 0x152184c1cb0611 0x1cc215ac2b50582 0x91c35342c188da 0x3e42a685090e0e) (w 0xbd218ac0c501e2 0x1a9218ec2650d32 0x94418b432d81b2 0x2ee07880ba862f))) (q (q (w 0x18ba1afc73508c5 0xe762e6840905a6 0x1ccc10781db03d9 0x96c24784930d2e) (w 0xb9417a43af8396 0xcaa1f1c29d05cb 0xfc34b820d0932 0xebc37b81db041e)) (q (w 0x72c12d8245020a 0x8360178784820b 0x82a107c2470f11 0x1342d543af8d7e) (w 0x106e0b2802087e7 0xf20d0c1bb0341 0x125c14e869703a2 0x11ec17e83f50932)))))) (q (q (q (q (q (w 0x33c1258125025e 0x64c3248509098e 0x96c07886d7044a 0x69c2b483d105a6) (w 0x4960a1854c807b 0x96c0d3803d0ad2 0x14b400f819105a6 0x16d201ec3b9000a)) (q (w 0xee4002803d078a 0x3c4154854c807b 0x134317412f862a 0xee4002859b007a) (w 0x6461dc8604807b 0xf418041bb800a 0x84a01ec3b9000a 0xff41fd837d06f6))) (q (q (w 0x9404d41d18a32 0x96c08281cb06be 0x7c12d812f0602 0x101c324839d0a5a) (w 0x6ec14880050c5e 0x9bc01e840904c2 0xf600286b50772 0x137a082c51b0c5d)) (q (w 0x4be16a86970496 0x166c1e083450c71 0xcf432441bb8772 0x6ec0c842138c72) (w 0x59c0104191807a 0x111218ac1910377 0x64401e83c1078a 0x126417a403d862a)))) (q (q (q (w 0xc562ff803c8323 0xc541a083c10c65 0xee401e8641000a 0xf404380c6807b) (w 0x31e1dc859b0772 0x5a418ac3c10889 0xf1401e80c7000a 0x31e1e085c4807b)) (q (w 0x31a1afc03d0b79 0x1734002835f0682 0x57c01ec3b9007a 0x31e1dc85b50b36) (w 0x14e2096c0770259 0xf3434f435f8506 0x6fe0df8414873b 0x10d21c5c01f0715))) (q (q (w 0x6f41934409803e 0x6a607b81a8837b 0x822106c34b0419 0x8fc058420986ae) (w 0x20604081288163 0x99a020c33b0081 0xdec0de41298396 0x31e1e280c6837b)) (q (w 0xc9e29e80650b49 0x164a20ac42f0b15 0x105621784150682 0xf606381a50079) (w 0x1244010816b0a29 0x13c40cf8192818f 0x143c06480cf0a1a 0x1ac20cfc0c5034e))))) (q (q (q (q (w 0x7bc025442f807a 0xadc162843283df 0x180c19f85fc886b 0xb1402a43b5876a) (w 0x124428b42b7856e 0x5c429142c58836 0x110607c8224886f 0xa601481cf08c5)) (q (w 0x73e06d80e109e5 0x13a20e8c6cd03a1 0x9e2224c33d0396 0xa9c314444d8512) (w 0x19ec035833088ab 0x6242a380f3012e 0xa1c1ae835707de 0xf541a685fe81e7))) (q (q (w 0xfe427686c90b2a 0xcc61e6835906ba 0x1da438e80f308a9 0x103431e40f386ba) (w 0x183c1f785c701e6 0xefc1de86330b5e 0xff427586610776 0x19141ac835d06ae)) (q (w 0x45c14484250772 0xcc432040f38512 0x3dc04e40f381e6 0x45e0b88594813b) (w 0x149c08b83bf0c81 0x45c20d85ae822f 0x3ce30e80f30a4e 0xe4a08bc36302f1)))) (q (q (q (w 0x6741fa43318696 0xf42d4419d86ea 0x10bc31143578b4e 0xf0c01e836e86b3) (w 0x188c1a1861a86bb 0xdec1fe43758b1e 0x77c234439385ae 0x169c0d3874687df)) (q (w 0xea405e43f5877e 0x62412182fb09ca 0x2f616c83b90c2e 0x2f41d4c51b0c15) (w 0x183408483f50abe 0x1634096853f0776 0x2f602c83bf0b4e 0x33c04980330a01))) (q (q (w 0x19bc0e8412d818a 0xbf424c84970cba 0xf4430785d5025a 0x24a096c24505a6) (w 0x48c07881d1806a 0x157c09683ef0a7e 0x2f42638121034e 0x17dc1a986130672)) (q (w 0x169c1a8860d0212 0x21c21f858d077e 0x1142096c28f0c16 0x185c1a9835105ba) (w 0x4b436080bd0772 0x1e1a096c5bf0752 0x14fc0f183a9855a 0x91404b82dd01f2))))))) (q (q (q (q (q (q (w 0x103c30b860b06c6 0x16fc09683db080a 0xd4c3098339017a 0xd4430685f70b1a) (w 0x2f61df85a70922 0x78c26380f10859 0x8dc1c885bf026e 0x4c4116815f067e)) (q (w 0xeec045860d06f2 0xe1c05e83bf0b4e 0x1a7a096c58d07a2 0x90c26d866f027e) (w 0xefc2d3812d0a7e 0x11a416983d1017a 0x4b40d18608825b 0x182c1998746825b))) (q (q (w 0x2f41df85a7025a 0x2f41668746825b 0x4b430983bf0b4e 0xefc24885a6817b) (w 0x2ec17d853e8263 0x16fc20684c7028e 0x185c1df85a70262 0x10fc16983d10772)) (q (w 0x6c43058087017a 0xc1205dc12d0c26 0xd5a05ec0f1081a 0x624006412d8786) (w 0x4de0b583348263 0x91415384490321 0x6460b4841c827f 0xc4a0d8c3ab088d)))) (q (q (q (w 0x9d20f1c2e30566 0x5bc201422d850a 0x71411686a3050e 0x9e20b7c1c504ea) (w 0x156c0658227050e 0x714103816f05ce 0x10720b7c1fb0402 0x1a041c683c502c6)) (q (w 0xa24351836d068e 0x71413e8279059e 0x5bc25580df044e 0x58e0fd8201040e) (w 0x1a8c1b683cd04f5 0x58c14382890956 0x8040fd8137044e 0x71413c4137840e))) (q (q (w 0x4de167813702c7 0x4dc0b7c1c504f9 0x9f40d382ec826f 0x4dc24681c505e2) (w 0x4de0fd82070402 0x71409b873f0955 0x4de0fd82070402 0xa7a0adc15b036d)) (q (w 0x5ba116c33b0792 0x8b40b7c681059e 0x1a8c103820103f6 0x8b61e2838d026e) (w 0x1a8c11681bb0839 0xa9c17a4137826e 0x115c0d88486845b 0x112416041b184ca))))) (q (q (q (q (w 0x57c19a427b848a 0x27407282ee850b 0x89c207828f053a 0x12ac32c81810852) (w 0x4240b981eb02ca 0xa1424681cb09de 0xe341dd835b06c6 0x4dc11c825b007a)) (q (w 0x107410381fb0402 0x27619a836d077e 0x27604e83bd06dd 0x642072c355066d) (w 0x141b784030796 0x80409b8239068e 0x274351820703f6 0xde4072417386da))) (q (q (w 0xf1c1ad8363071e 0xdbc0e28387048a 0x134425f8347000a 0xf3c1ae838d0622) (w 0x7ec10081370472 0xdb404e86a3040e 0x340c487688303 0x9b41e3807706b6)) (q (w 0xe3418884cb0cc2 0xf2c20e83cf06ba 0x5cc0c084ab0516 0xdb41a3800506de) (w 0x4dc11c809d0d46 0x70c10381fb0402 0xafc09883f082e7 0xf2c20e8173053a)))) (q (q (q (w 0x141b781810956 0xc442658661068e 0x8e41e7835d071a 0x81c0fd8201026e) (w 0xf7c1b6809d0d46 0x4dc11c835d071a 0x276103820103f6 0x4c61d683ab0611)) (q (w 0xf6209bc2b108e1 0xd0c1ea41738066 0x197427d82628303 0x8bc02441918d2e) (w 0xc5a024c0f5009e 0xa64055404f857a 0x36415683e88157 0x7ae17182768387))) (q (q (w 0xc020fdc28d012d 0xb4c26742018772 0x8ac10b8054844f 0x38c288422f852e) (w 0xb642aa42398552 0x9341288054850b 0x1a841d38262849b 0xfc427584e107f2)) (q (w 0xf7c0db817b0e5e 0x1aac09f813a84a3 0x4c408a86768517 0x9141a582a709fe) (w 0x31423b413186c6 0x51c16c825107fa 0xa9c0d384c70aaa 0x169c0e581310b66)))))) (q (q (q (q (q (w 0x1aac1dd83bd0b5a 0xde42c1851b0b56 0x16cc1a9808a84a3 0x169c07385ad0262) (w 0x146c2d586ab077a 0xf5a073c2510b06 0x39c20685b30516 0x1552073c51b0b56)) (q (w 0x39c128c2d9034e 0x39e2da851b0b56 0xa2e153825b09f1 0xbd2073c0e70b49) (w 0x1aea147c2a70de6 0xde434f4297881a 0x27e04f8192853f 0x9f215ec3c70889))) (q (q (w 0x9d215fc229045e 0xafc09642c18506 0x7b40e58510857f 0xb360eb823b0b4a) (w 0xe9c34b871b0a21 0x36c17f82cb0932 0x96412b84410b3e 0x14d414e823b0b4a)) (q (w 0x169c10b80550576 0xafc15a85ab056e 0x1ccc1664257862a 0x8bc11c8275090e) (w 0x14d42d582b70b4e 0x85c2d280550576 0xf4c14a8315056a 0x95c28a82b7025a)))) (q (q (q (w 0x102211cc2bf056a 0x195400982578046 0x197c132826304e2 0xbd424c84970d2e) (w 0x160a138c25b05a6 0x55a15ac5a5069a 0x55e1ea84d30d3a 0x85c117847f04f9)) (q (w 0xadc1858276856f 0xcac2d542b7845e 0xf54269869d0a36 0xa7415b85a9079e) (w 0xade2d285b3056a 0xe7c0f9802f0b05 0x9d41ea81d709a6 0x169c00285a9079a))) (q (q (w 0x9342d284f70566 0x8bc11d830b04aa 0x81a126c2b7056a 0x11c057806b00e6) (w 0xbd416c85550186 0xf540bd84d30d3a 0x3bc14c83cd08a6 0xad42d58277052a)) (q (w 0x8ec14e822f0b6e 0xb24101825907a6 0x93411c81fd042e 0x3542598514808f) (w 0x1452061c2b90a6a 0x10c16084f701ba 0x155406180550452 0x134c34e82f505b2))))) (q (q (q (q (w 0x8ec1e683d50596 0xad410b822f053a 0x11c12685ab056e 0x16a41e781568087) (w 0xad414e823b0086 0x16aa021c24d0b56 0x1c642cf40478a36 0x6aa061c04301ce)) (q (w 0x125c33786ab05a6 0x376144827681ab 0x145417f80d50b52 0x16a41e8827081ab) (w 0x14d415c85a701ba 0x30c28a80d501b6 0x11c117829d0476 0x10c073859f0b6a))) (q (q (w 0x30c1de82c88187 0x11c17883e7042e 0x10e02185b50d56 0x30e073816b0b3d) (w 0x35606f80dd0a29 0x12d409e837f06cd 0xe4c1be820881bb 0xc94194812701ba)) (q (w 0x4f6174855481bb 0x55e17482eb00a9 0x1cda0fec1a50b3d 0x87c1fe41c98392) (w 0x12d416b823d03da 0xf9c2d283870b42 0x8260eb827c840f 0xbd40f68229859e)))) (q (q (q (w 0x49c10382a503aa 0x197409683e1064a 0x1a741cf84c90cde 0x132c34b825d09a6) (w 0x16941a083cd07aa 0x49e1f386ab0b6a 0x5440f682f307f5 0x10c418180690006)) (q (w 0x7b2001c22108f2 0xb5c11e83f7043e 0x3c0a881f080d3 0x11e400183030002) (w 0x1c6c09482a900d2 0x49c1d583b10392 0x16bc2d0839904ba 0x132c34b812d04de))) (q (q (w 0x134c1cf84c90cde 0x16b41a083cd07aa 0xf9c35585b50b4a 0xb5c11e82f48003) (w 0xa9c12d80808007 0x6e03d801a801f 0x1a6141815704ed 0x29c060821d0095)) (q (w 0xbd41c480570b66 0x1074167806f073a 0x13dc074803304ee 0x14d422181c30b3e) (w 0x1bec03482c70432 0x134c330866f0d3a 0x114c1ea84cb0992 0x1554021829d057a)))))))) (q (q (q (q (q (q (q (w 0x10e1e185b70506 0x12cc13c81e10445 0x1a617880b70506 0x13dc04b80f903f9) (w 0x7c4399849d0526 0x9e413b81d7059e 0x1bc034826d038e 0xaf40128283083a)) (q (w 0xb3c37640698b4a 0x33c13c827703ae 0x1a401984f7048e 0xaf401282830b4a) (w 0x75c0c74047808e 0x9b40e3827907aa 0x1a4037841c80d3 0x16ac2d280430036))) (q (q (w 0xaf402383cd0a36 0x16d2021c0250506 0x712021c043077a 0x9e41af809900f6) (w 0x1a02021c0430506 0xf0c2db82cf057a 0x11e13b83bd0b6a 0x11c140804309cd)) (q (w 0xd8c2108128808f 0x1a632e86970396 0xeda040c0db05c1 0x69428b40a7813a) (w 0xf431140c18a5a 0xd040c641278c2a 0xa61a2802882a3 0x16720abc1cb0321)))) (q (q (q (w 0x16920c6c607069a 0xd3405f418f8792 0xc640fb40bf831e 0x70e12d81288323) (w 0x120e2c04d0b39 0xe320e3c64d031a 0x12820e4c07900da 0x16740e38607068a)) (q (w 0x7f612282e483ab 0x142c154812f0e0d 0x3a407c854f0ad6 0x18c412d80c501e2) (w 0x1ab40e3412f8a36 0x8662ce8165040f 0xa7430381fd0941 0x66c1c6806b016a))) (q (q (w 0x50c2a7817d006e 0x96c0d384c70ad6 0x18c432582d3038e 0x1ac0e841438a36) (w 0xf8c05a41d1800e 0x131c1dd819b0c76 0x1cc04980150c0e 0x18c416981c704b6)) (q (w 0x7441c640738a36 0x18c4285824b00e6 0xcb42a740738a36 0x50c285824b00e6) (w 0x4bc28d86310c96 0x192c10c852f040e 0x40c0c940738b9e 0x19428583b301f2))))) (q (q (q (q (w 0x1ab409c820f0e16 0x121c21387330ee2 0x153c154871b0916 0x96c05e86070236) (w 0x7542ce851b0c62 0x1cc1dd863b081a 0x14ba039c5cf038e 0x1ab42ce807302ca)) (q (w 0x57c1034073838e 0xbda039c59d00e6 0x197c24c841703ce 0x40e16984810d2e) (w 0x7940f4869b082d 0xb4c12d810304c6 0x4be0d285ce8207 0xff41d583e501b9))) (q (q (w 0x90413e82cf07f6 0x9740a881f503ae 0x1a5c32e866f073e 0x52c26584c909a6) (w 0x18c4303863b0236 0x24c14380250792 0x19141e681c9012e 0x185c03986250be6)) (q (w 0x6ca06ec18d0796 0x189406e864d0512 0x3761e5861700e6 0x55208dc12f0cf1) (w 0x18c42a782a9099a 0x46c07e80e901e2 0x3740628679031a 0x6fa06ec3cb0c2e)))) (q (q (q (w 0x72c1358129042a 0x4a602385a68237 0x1692097c1810b05 0x16ac1de85a70262) (w 0x39209cc6ab0a36 0xde408c81f303ae 0xe7c25f838f072a 0xf3c09784d309a2)) (q (w 0x4c42d380470b52 0xe1c18d85a5048a 0x16d428d85ab067e 0x52a072c3630272) (w 0x1694106839f09a6 0x1641bd811a825f 0x46404983950662 0xa42318025004e))) (q (q (w 0x13443998697097e 0x13dc07c814b0996 0x169c12281cb025e 0x16dc09680470b4a) (w 0x139c0b6859f01ca 0x146c2d581390b6a 0x30a014c33f0b5e 0xa9c09440c387a6)) (q (w 0x160c061851481cb 0x354068813c8187 0x16ac07286aa81ab 0x113406340e58a36) (w 0x4661e980e70b3e 0xe2a014c0290b65 0x42c0f8825f004e 0x55c343871b005a)))))) (q (q (q (q (q (w 0x20424c849b0d2e 0x16941cc834505f2 0x39c2cf851b0b56 0xc6c35580e507a6) (w 0x4640eb82cf0b06 0x1aac02385a707be 0x2ba085c0c3010e 0x284035872f02f6)) (q (w 0xcc0f8841d08da 0x75c3558095004a 0xe42d28399068a 0x15417684f70a6a) (w 0x31406a80e101b6 0x39c2cf831b0216 0x39428d85ab07a6 0x169c08c82310b06))) (q (q (w 0x9dc09d80c3008e 0x7e410182c88073 0xeec1cc85a6808f 0x1a6426e4055877a) (w 0xa9c12d82d304c6 0x37c35583bd0b4e 0x16ac1e980e70b3e 0x15401c85a90a36)) (q (w 0x19540e9825680ab 0x1a5c25b826304ca 0x13b4153825b0e0a 0xef40d585a709d6) (w 0x16ac16983d100aa 0x1aac01c85a90a36 0x89a02ac3bb0b5a 0x39c2cf818501b6)))) (q (q (q (w 0x1aac02a82ad07a6 0x146c2d580390b52 0x9cc00984088073 0x1a5c25b866b04c6) (w 0x76c1fd84eb09da 0xf4416987050102 0xf4c073859f07be 0x1aac15380870b4a)) (q (w 0x169c12d851b0b56 0xe414485a9051a 0x21c27340138186 0x401440398026) (w 0x5b42da40018b5a 0xa141fd40298026 0xf7c014859f034e 0x16b40c084c90cde))) (q (q (w 0x169c00085b7079a 0x4c2da803907e6 0xa9c1e085b68003 0xa7c2db405585ea) (w 0xdcc0a384410736 0x91c2d984f7069e 0x94402a823b048a 0x134c337869d098e)) (q (w 0x169405f83d50992 0x169c014859f0002 0xfcc01c8515079a 0xf1c000c0130b6a) (w 0xa422286808053 0x16dc1f985a905a6 0x16d40008043025a 0x160c01c85150026))))) (q (q (q (q (w 0x2009c0850003 0x66400040298792 0x10e13f81e28073 0x150202ac2a90c2d) (w 0x1bd2040c56103be 0x1a5c0c48707075a 0x21615382ff0932 0x112404283bb0a89)) (q (w 0xa9c12282ff0932 0x159a042c0f1018a 0x3a4042854b03be 0x1342fd408581e2) (w 0x1ae40d3855d03be 0x2f41dc853d0c0e 0x256301858b07a6 0x28631280730c2d))) (q (q (w 0xa2a061c41b0a39 0xf441ff40d585a6 0x30a06fc2a705a6 0xefc00040c3812a) (w 0x184a061c0c301cb 0x2073c3c3007a 0x372085c1950376 0x44419383df078a)) (q (w 0x3141e682d90906 0xaa40d381b70aba 0x42e0a3810b0a7a 0x2fe20a81bb017d) (w 0x105408cc4c10ab9 0x181c0dd818f034e 0x42e263810b080e 0x181c26081a70ab9)))) (q (q (q (w 0x17ec08580f1044a 0x2fe301851b017e 0x6ec085c3cb0001 0x42a05fc0bf0bee) (w 0x44415385f702d2 0x157416c80cd07be 0x208dc3cd034e 0x181c0b48129878a)) (q (w 0x17ec05f851d0236 0x37429740bf8a36 0x436086843c8237 0x4b615382ad0a7d) (w 0x4fc18e825b0c35 0xeba097c2a7048a 0x70c1b181cb067a 0x17ec30c86270b22))) (q (q (w 0x4ee05d851e8273 0x18c209ec41b0001 0x8a409f4143838a 0x127c20f413f84f6) (w 0x4243b9820a828f 0x4f61df813c8297 0x18b41de80df0c25 0xa9c0ab81b482ab)) (q (w 0x113c102416585aa 0x3242a581650176 0x69c1a2856702aa 0x4084862d0c06) (w 0x192c2cc8637077e 0x172a073c52b01ce 0x4f407381558922 0xeec28d83bf0002))))))) (q (q (q (q (q (q (w 0xefc0aa800081cf 0x7c40eb827882ab 0x55c04d846d004a 0xee432582a7010a) (w 0x106c0e5852b0512 0x180c1a283bd0c26 0x18b4073862102aa 0x146c1df80010212)) (q (w 0x2162cc83bb0c6e 0x31a073c15709d5 0x196c17240c7877e 0x48c337850d0552) (w 0xe0c17e802b092e 0x131c0cf812105b2 0xae28e81cb080a 0x12bc14480c70a2d))) (q (q (w 0x10fc01083b50056 0x9141dd852504de 0x21425782890a3a 0xac09f852e8057) (w 0xa2421f85250a3a 0x9bc04283bb095e 0x31e1de813a8057 0xefc00081a70589)) (q (w 0x4f40d1802b0a1e 0x195401181bc8057 0xb4c1e884170382 0x123c275805d00ce) (w 0xd8c15384a50362 0x98412d803d0142 0x8e08485f9018e 0x17601e83c30275)))) (q (q (q (w 0x17f2033c15f0b79 0x31a011c3b50046 0x12442e241238836 0x28401e8744827f) (w 0x48c130813f09de 0x214015841b0046 0xef405041238776 0x31a09fc05d0056)) (q (w 0x106c011813f0262 0x4c61dd80850056 0x5cc15684590ced 0x1504037836307be) (w 0x8140fd86250136 0x14841e983b90846 0x5561dc8624827f 0x91409f813b09de))) (q (q (w 0x5541b183a8827f 0x3c428185410282 0x4c4290813f01f2 0x106c0118245076a) (w 0x48c04283bb0056 0x31e06f80c68263 0x31c06781a70ac5 0xfc0308498818f)) (q (w 0xa3c0ed81530656 0x96c382812f054e 0x186c1e882d3048a 0x1bc04e406187be) (w 0xa34037c09700f6 0x141c07c80610276 0x186c292801f018e 0x4c430d805d0c76))))) (q (q (q (q (w 0xeec20d80230246 0x4ea011c02b010a 0x8c010402b8836 0x5dc16e402381ca) (w 0x131202ec5430512 0xfc15781f7047e 0x96c00882630546 0x1b0c02e86190272)) (q (w 0x52c08f84b1073e 0xcfc31485dd0396 0x57c2e183630212 0x42fd86270b22) (w 0x106c2914011877e 0x461df80010022 0x4600883b90c61 0x21400883bd0c15))) (q (q (w 0x46011851b0776 0x1862011c0ab015d 0x2f4144854306ee 0xf7c305841b0a46) (w 0xa5c1dc8143077a 0x39400884910b86 0xbc40ee403f8a36 0x1760088353007e)) (q (w 0x702030c0670b15 0x17041a2810901ce 0x18424885850b8a 0x14c2754061854e) (w 0xddc0e0825b0a8a 0x2f404083df054e 0x2ec03080c3034e 0x41c383bb00ba)))) (q (q (q (w 0xfc0458379077e 0xef4050801106a6 0x92418240538772 0x77c0ab850d0932) (w 0x143c1a2810905b2 0x106c15385130a4a 0xb141c380c3034e 0xeec1ee82890056)) (q (w 0xd4c1df8001007e 0xae0298011077a 0xac20d87490a5d 0xefc00083b900a6) (w 0x6aa015c01106a6 0x1c6c24080538cde 0x17615382d304b6 0x16f402e81a30b81))) (q (q (w 0x4f428b83bd0176 0xfc1dd85c50b9e 0x44015840d0802 0x1ca008c0e50922) (w 0x11b2015c03d08be 0x1ba01fc20f02ae 0x5ec0dc406181d2 0x1a2033c2a708ce)) (q (w 0x1aa4039406980b2 0x65c000406f807a 0x1d603a800080f7 0x2040c4070339) (w 0x65400040858ca2 0x1f603e80008117 0x204ec15d0001 0x1b4000407180e2)))))) (q (q (q (q (q (w 0x1e603c800080db 0x44a050c10f0001 0x5c00040ab829e 0x2ee2398000802f) (w 0x205ec4670001 0x117400040c381da 0x1fe03f8000818f 0x2073c2690001)) (q (w 0xe8c00040b38166 0x43e238800081db 0x2089c3650001 0x104000412385be) (w 0x4be0ff80008083 0x207fc0ff0001 0x20c0004131829a 0x37606e80008107))) (q (q (w 0x209bc1370001 0x434000411b8236 0x60338000821b 0x188a033c51b0c31) (w 0x85c21941398022 0xab407d82428277 0xf601e807281f7 0xc740f481e70d1d)) (q (w 0xf4153800504b6 0x14064810280e7 0x144a081c03d054e 0x9bc148853305ba) (w 0xb5403980590206 0x146c1e7803d001e 0x1644002834d04c2 0x1ce002834d0a36)))) (q (q (q (w 0x3142968495012d 0x77c06f800f0a9a 0x3e01e802907a2 0x3c31c805d0079) (w 0x98413782f10522 0x48c2a6400f820a 0x3a02ec29d0562 0x4a4326400f80e6)) (q (w 0x37e07182b100e7 0x6a406380690c91 0x1934153862f01ee 0x1ec05e829d0252) (w 0x10e434b80df0a9a 0x1a631c83450396 0x9d206fc2a70209 0x126419081d70e7a))) (q (q (w 0x17c03d80bd08da 0x18bc14a80cd011e 0x72c13080df009a 0x18e41a28031010e) (w 0x188c2cd807300d2 0x9aa018c029001e 0x13625886c301be 0x6a434b80510c5d)) (q (w 0x47c1d8864904ce 0xd140e5804d07c2 0x193404e81070112 0x22c351812900e2) (w 0x21401486390b36 0x582018c031098e 0x153428d862f05b2 0x10ac31740318062))))) (q (q (q (q (w 0x3f407f40518a36 0x18bc1d2832e80bf 0xa1c02683e109d6 0x25c08383df017a) (w 0x1d4041811b053a 0x153409480f10246 0x14b400981cb00a2 0x10b2026c639068a)) (q (w 0x7d4023823b008a 0x25c0128035050e 0x131c07881230126 0x32425d40478252) (w 0x18bc07e843a80a3 0x1264023854d00a2 0x122402e80bd08da 0x164094812f0236))) (q (q (w 0x2dc1308345009a 0x43401486390396 0x3c3118013098e 0xc62cd80310a5a) (w 0xd4129803b03dd 0x26c10d80450866 0x48407e828703d6 0x112c2a6403b898e)) (q (w 0xb6404b8059092a 0x11e05b803b0c5e 0x13616c80650895 0x176022813b0859) (w 0x9f411582350859 0xdc05a805d03c2 0x1a8c0488035014a 0x17424a809280bb)))) (q (q (q (w 0x18bc026854d0336 0x131c02380b70076 0x125432d8124808f 0xd424b80930cde) (w 0x11c23a81450526 0x18bc16c84c70242 0x1532023c0b70076 0x11c06280f10742)) (q (w 0x2dc01d862f05b2 0x66c01180b48077 0x24c00a84c70242 0x1e00380b7092a) (w 0x18bc003804d0a99 0x1e01d867b050e 0x126434b802d0401 0xb640ef82f70c9a))) (q (q (w 0x15341548065018a 0x3e4284824701e2 0x188c00380fd0c5e 0xa9c0334007801e) (w 0x561a68452801f 0x8b2011c3970181 0xf4c011402d848a 0x4b402a854e8047)) (q (w 0x4e41e983748077 0x129c05f40478052 0x132c089800f0cc2 0x186c09c804707aa) (w 0x42c304400f8052 0x3e09c83cd001e 0x19c00781290c49 0x11e03c8098801f))))))))) (q (q (q (q (q (q (q (w 0x150c15880150399 0xe403d85fb01ba 0x11c00b802102f6 0xa7402d40158c16) (w 0x284313810f026e 0x1e40d68087013a 0xf3409480dd0026 0x5434982890c5e)) (q (w 0x146c085800f0c16 0xd04014835a802b 0x11e1a083068073 0x544183404d8d02) (w 0x134c1cf827d03ae 0x37402683d5059e 0x11c04980250252 0x1a4c30583cd00da))) (q (q (w 0x5428d841901da 0xa6a023c00f0216 0x189c1e681370d26 0x11c07483710052) (w 0x39c09480dd0c16 0x42c00a851b0832 0x5628d81cd001e 0x11e1a4834d017d)) (q (w 0x12a42b183690701 0xb5c26083f90df6 0x4741ef868105a2 0x21c00f812f020e) (w 0x132c33084d50e2e 0xf341ea84c90cde 0x2440b1401f808e 0x4c401d404d80da)))) (q (q (q (w 0xe1c026801f053a 0xd407c81930826 0xa404580170216 0xf4c17881a7098e) (w 0x3cc01283e70042 0x156a007c015001e 0x1b403c81a70982 0x5e0108015008e)) (q (w 0x42c0d384c10abd 0x24a00fc021008e 0x44c2b1402581d2 0xa408c83cd0982) (w 0x5c00f8047004a 0x3e0108015001e 0x3c00ac12901b9 0x5e0188568801f))) (q (q (w 0x18141a281cb007d 0x18140d38016803f 0x44007810b0c2a 0x5e08582c2801f) (w 0x5c02c802b0d5d 0xf7c1fd84eb0d2e 0x3a417884070c9a 0x30c00782d304de)) (q (w 0x5c1ac8412802f 0xf4413782f10186 0xec0204017801e 0x96305860d0c26) (w 0xf3c012840b0009 0xb4c0648116804b 0x15a42a686150c72 0x42c014862f0c92))))) (q (q (q (q (w 0xae00a800f01ca 0x3c08580290049 0x5600a83e70056 0xa403f801d015d) (w 0x104a012c0f1013a 0x4a400a802501ca 0xc3401480c6802b 0x3f404b802501fa)) (q (w 0x1dbc00a4025802a 0x2a410180448057 0xd402b830f0096 0x48409580a702b6) (w 0x7404984c70032 0x3f404e802b0052 0x560d38025002a 0x3c137810b0521))) (q (q (w 0x26200ec0e5012e 0x3c137810b0522 0x27400c8034804b 0x39400e80f9004a) (w 0x4e009801500be 0x32428480170ad1 0x1abc06e80d501b2 0x2fc31781270a9a)) (q (w 0x1d402c800f04de 0x5604a801300fa 0x5e01e812d0d05 0x4c03680790071) (w 0x1b403c80a6803b 0xe1c00a40258026 0x5628d801d004a 0x17c30280290425)))) (q (q (q (w 0x79c17a401d802a 0x74317801705a6 0x181403786970932 0x16400a854d0562) (w 0xf4009807d00ea 0x143514015801e 0x1b403c800f002a 0x4400980b30026)) (q (w 0x3e16c80fa800b 0x5f4009c0bb0d45 0x106406d800c802b 0x141406b8542801b) (w 0xcc00c8083039e 0x146c06280790126 0x660d281cc802f 0x1b4006401d8a36))) (q (q (w 0x3600b851b00ea 0x39406d81a50a99 0x542844025803a 0x10540b740158ad2) (w 0x39416180290146 0x42c00a812901ba 0x38400680e5004a 0x146c0d680c5003a)) (q (w 0x34400c400d802e 0x8a006c51b001a 0x14b200ac00d035a 0x5e00a800d01ca) (w 0x15a403180850025 0x5400b80cb0022 0x1534069852c8027 0x3400980150022)))))) (q (q (q (q (q (w 0x4e077817c801b 0x14200ac0f5013d 0xa0c0304017855a 0x5b400283848033) (w 0x1a8a00ec02102ce 0x7600e80238022 0x8c00e83970805 0x25c33d806b003b)) (q (w 0xd404c402381e2 0x9600e853101f2 0x2600580090039 0x9fc3b18043009e) (w 0x9e01381a08017 0xae2e280050a49 0x7ca018c037098d 0x82013c1ed004e))) (q (q (w 0xe6008803581d6 0x193201dc0070ad1 0x69c2e6403f8d62 0x10e01d84910083) (w 0x12442e6826f0d7a 0x1532022c03f0072 0x173401c82a90046 0xfc022862f0922)) (q (w 0x15342118022808b 0x11415382ad0c2a 0xe4043826f0c5e 0x4428d84910b9a) (w 0xb1c15c80088073 0x11617382768013 0x1ac430280430069 0x6401a40478b9a)))) (q (q (q (w 0x3e064800e8033 0x193400780190ad1 0x15343178605048a 0x97c1048026801f) (w 0x1b1c00182cf05a2 0x3c30a8065005a 0x138427186870d3a 0x91432080390486)) (q (w 0x18bc326854d0312 0x11c01086050696 0x146c24885cd0c92 0x3e21a80808007) (w 0x84404c82230035 0x60c0ac8059004a 0x139426d84270cde 0x108c10d862f0486))) (q (q (w 0x12cc167826f010e 0x3c3268189006a 0xf1c10d86390212 0x1534043826f0846) (w 0xd426380030042 0x3c0218614801f 0x3e2e68605006a 0xd414380450075)) (q (w 0x3f4208800b0c2a 0xc01a85cd001e 0x1732001c4910c0a 0x1042b4400b800e) (w 0xd414186150016 0xd42e680230c0a 0x44010815f0006 0xa8415581468007))))) (q (q (q (q (w 0x136a005c3df05a6 0xf401f400f80a6 0x6e00186230033 0x6ac284868d0525) (w 0x66c05a80370047 0x1dc0d38569098e 0xab430a854d01e2 0x64169829d054e)) (q (w 0x188c01a86050b9a 0x3c1f840258006 0xb4c00c83df004a 0x2a007c0030c46) (w 0x33c058811107d6 0x69c2848569005e 0x61c209854d002a 0xf9c1ef818902fe))) (q (q (w 0x17bc324834b0036 0x181400785cd0c82 0x188c16983d105e2 0x8a005c0210006) (w 0x2d40d385690062 0xa74153861500ee 0x5607882d30c0a 0x142400dc0cf07fd)) (q (w 0x185403b80b50062 0x18140d38569000e 0x153400a80f105a6 0x5ec1e880190312) (w 0x188c01a85cd001e 0xb4c00d40238006 0xe6c1a780aa8037 0x19841f683610266)))) (q (q (q (w 0xcc11b81ab09d6 0x93c024804b098e 0x6c28481490062 0x15a400386150012) (w 0x3c400a8023034e 0x641ef81890a9a 0xd41e882d30016 0x1814007817b0b9a)) (q (w 0x41424880030c46 0xff2001c1bb0022 0xc085400785b2 0x2e00180288013) (w 0x4a2007c0030315 0xc16d40158006 0x6e00181128033 0x20a011c0030201))) (q (q (w 0xc08d40258006 0x60018000804f 0x12014c00300e9 0xc00640058006) (w 0xe001802a801b 0xae0d280090c29 0xae01580090b7d 0xa400980a30039)) (q (w 0x16f400d80268027 0x2c2e283cd002a 0x6c0b885848037 0x6e01581a50b86) (w 0x41c28482a7003d 0x540128013004e 0x2c010852d0c72 0x1d6c08a83e08027))))))) (q (q (q (q (w 0x11841d884e1035e 0x61400081d90dbe 0x72c1a2801907be 0x4c2a682a90c0a) (w 0x18e42e6800d0042 0x5ac01040018016 0x6c2e6862f0002 0x5401340018056)) (q (w 0xd0c0d3850f0982 0x140d681710006 0x1401084370016 0xdfc0c840038002) (w 0x36011800f000e 0x5d424180890171 0x472007c2d9019a 0x4d418f8323011a))) (q (q (w 0x34003825d0906 0x1a5c337800f0046 0x126424b87170466 0x137426b836b0946) (w 0x2430a82a702f2 0x19042f781ad015a 0x14b406682d90cd2 0x2c1ef8639000a)) (q (w 0x18540718604800f 0x5c24c86970012 0x11f4003854d055a 0x18bc31c864d0042) (w 0x400280030a5a 0x146c00880150016 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h63 h64 h75 h91 h100 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u95 := (R (R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92) u123 123)
  have u83 := (R (R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u81 := (R u85 (R u83 (R u65 Z868 65) 83) 85)
  have u19 := (R u83 Z936 83)
  have u84 := (R u115 (R u91 (R u83 Z971 83) 91) 115)
  have u87 := (R u115 (R u91 (R u83 Z980 83) 91) 115)
  have u67 := (R u115 (R u91 (R u83 Z982 83) 91) 115)
  have good : Claims4 f s2654326 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1894 101),Z3301,(R Z4109 u100 100)⟩,⟨Z519,Z2252,Z3707,Z519⟩,⟨(R u21 (R u1 Z836 1) 21),Z2462,Z3907,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1510,(R Z2829 u51 51),Z4013,Z1510⟩⟩,⟨⟨(R u1 Z99 1),(R u37 Z1971 37),Z3328,Z4129⟩,⟨Z645,Z2332,Z3763,Z645⟩,⟨(R u85 Z1062 85),Z2554,Z3930,(R u85 Z1062 85)⟩,⟨Z1543,Z2911,Z4036,Z1543⟩⟩,⟨⟨(R Z323 u5 5),Z2022,Z3509,Z4156⟩,⟨Z765,Z2369,Z3830,Z765⟩,⟨Z1201,Z2661,Z3951,Z1201⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u122 (R u121 Z2977 121) 122),Z4069,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z475,Z2117,Z3615,Z475⟩,⟨Z797,(R u63 Z2401 63),Z3876,Z797⟩,⟨(R u28 Z1406 28),Z2753,Z3971,(R u28 Z1406 28)⟩,⟨(R u115 Z1808 115),(R u57 Z3112 57),Z4087,(R u115 Z1808 115)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 Z1901 101),Z3306,Z4114⟩,⟨(R u28 Z568 28),Z2259,Z3713,(R u28 Z568 28)⟩,⟨Z898,Z2471,Z3915,Z898⟩,⟨Z1519,Z2862,(R Z4021 u84 84),Z1519⟩⟩,⟨⟨Z157,(R u101 Z1985 101),Z3337,Z4135⟩,⟨(R Z668 u69 69),Z2342,Z3775,(R Z668 u69 69)⟩,⟨(R u21 Z1085 21),(R Z2565 u58 58),Z3935,(R u21 Z1085 21)⟩,⟨(R u95 (R u91 Z1591 91) 95),(R u57 Z2922 57),Z4040,(R u95 (R u91 Z1591 91) 95)⟩⟩,⟨⟨Z400,Z2030,Z3517,Z4162⟩,⟨Z781,Z2376,Z3858,Z781⟩,⟨Z1228,Z2665,Z3956,Z1228⟩,⟨Z1723,(R u122 (R u121 Z2981 121) 122),Z4074,Z1723⟩⟩,⟨⟨Z480,(R Z2142 u58 58),Z3651,Z480⟩,⟨Z809,Z2421,Z3881,Z809⟩,⟨(R u28 Z1410 28),Z2770,Z3978,(R u28 Z1410 28)⟩,⟨Z1830,Z3167,Z4094,Z1830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1908 37),Z3310,Z4119⟩,⟨Z606,(R Z2270 u100 100),Z3719,Z606⟩,⟨(R (R Z932 u81 81) u84 84),Z2483,Z3920,(R (R Z932 u81 81) u84 84)⟩,⟨Z1530,(R Z2881 u64 64),(R Z4025 u84 84),Z1530⟩⟩,⟨⟨Z161,(R u101 Z1995 101),Z3412,Z4139⟩,⟨Z720,Z2348,Z3782,Z720⟩,⟨(R u85 Z1108 85),(R u115 (R u83 Z2627 83) 115),Z3940,(R u85 Z1108 85)⟩,⟨(R u95 Z1636 95),(R u57 Z2926 57),Z4045,(R u95 Z1636 95)⟩⟩,⟨⟨Z406,Z2051,Z3566,Z406⟩,⟨Z787,(R u63 Z2385 63),Z3862,Z787⟩,⟨(R u28 Z1290 28),(R u115 Z2675 115),Z3961,(R u28 Z1290 28)⟩,⟨Z1729,(R u63 (R u57 Z3011 57) 63),(R Z4079 u100 100),Z1729⟩⟩,⟨⟨Z491,(R Z2191 u44 44),Z3656,Z491⟩,⟨Z815,Z2435,Z3895,Z815⟩,⟨(R u28 Z1414 28),Z2791,Z3987,(R u28 Z1414 28)⟩,⟨(R Z1842 u44 44),(R (R Z3181 u58 58) u64 64),Z4098,(R Z1842 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1940 101),Z3319,Z4124⟩,⟨(R (R Z615 u75 75) u92 92),(R u101 Z2311 101),Z3759,(R (R Z615 u75 75) u92 92)⟩,⟨(R u28 Z1006 28),(R Z2511 u51 51),Z3926,(R u28 Z1006 28)⟩,⟨Z1539,Z2907,(R Z4030 u84 84),Z1539⟩⟩,⟨⟨Z288,Z2009,Z3433,Z4145⟩,⟨(R Z747 u31 31),Z2362,Z3826,(R Z747 u31 31)⟩,⟨Z1189,Z2647,Z3947,Z1189⟩,⟨Z1659,(R u122 (R u121 Z2973 121) 122),Z4065,Z1659⟩⟩,⟨⟨Z459,(R Z2059 u100 100),Z3582,Z459⟩,⟨Z792,(R u63 Z2392 63),Z3868,Z792⟩,⟨(R Z1313 u58 58),(R u37 (R u21 Z2716 21) 37),Z3967,(R Z1313 u58 58)⟩,⟨Z1770,(R u122 Z3092 122),Z4083,Z1770⟩⟩,⟨⟨Z499,(R (R (R Z2220 u75 75) u105 105) u123 123),Z3665,Z499⟩,⟨Z820,(R (R Z2458 u44 44) u64 64),Z3903,Z820⟩,⟨(R u95 (R u85 Z1487 85) 95),Z2806,Z3999,(R u95 (R u85 Z1487 85) 95)⟩,⟨(R u101 Z1889 101),(R (R u63 (R Z3233 u31 31) 63) u64 64),(R Z4104 u100 100),(R u101 Z1889 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z1895 101),Z3302,(R Z4110 u100 100)⟩,⟨Z525,Z2253,Z3708,Z525⟩,⟨(R u21 (R u1 Z847 1) 21),Z2466,Z3908,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1513,(R u115 Z2838 115),(R Z4017 u84 84),Z1513⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1972 37),Z3331,Z4130⟩,⟨Z650,Z2335,Z3764,Z650⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87),Z2560,Z3931,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87)⟩,⟨(R u95 (R u91 Z1580 91) 95),(R u57 Z2919 57),Z4037,(R u95 (R u91 Z1580 91) 95)⟩⟩,⟨⟨Z335,Z2023,Z3512,Z4157⟩,⟨(R Z772 u75 75),Z2371,Z3833,(R Z772 u75 75)⟩,⟨Z1202,Z2662,Z3952,Z1202⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u122 (R u121 Z2978 121) 122),Z4070,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z477,(R (R Z2138 u44 44) u58 58),Z3620,Z477⟩,⟨Z804,Z2409,Z3878,Z804⟩,⟨(R u28 Z1407 28),Z2764,Z3973,(R u28 Z1407 28)⟩,⟨(R (R Z1813 u67 67) u100 100),(R u63 (R u57 Z3117 57) 63),Z4088,(R (R Z1813 u67 67) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R Z1904 u69 69) 101),Z3307,Z4115⟩,⟨(R u28 Z577 28),Z2262,Z3715,(R u28 Z577 28)⟩,⟨Z899,Z2472,Z3916,Z899⟩,⟨Z1521,Z2865,(R (R Z4022 u84 84) u100 100),Z1521⟩⟩,⟨⟨Z158,(R u101 Z1986 101),Z3339,Z4136⟩,⟨(R Z670 u69 69),Z2343,Z3776,(R Z670 u69 69)⟩,⟨(R u85 Z1103 85),(R Z2566 u58 58),Z3936,(R u85 Z1103 85)⟩,⟨(R (R u95 (R Z1603 u87 87) 95) u127 127),(R u57 Z2923 57),Z4041,(R (R u95 (R Z1603 u87 87) 95) u127 127)⟩⟩,⟨⟨Z403,Z2031,Z3524,Z4163⟩,⟨Z783,Z2378,Z3859,Z783⟩,⟨(R (R Z1231 u84 84) u87 87),Z2666,Z3957,(R (R Z1231 u84 84) u87 87)⟩,⟨Z1726,(R u122 (R u121 Z2982 121) 122),Z4075,Z1726⟩⟩,⟨⟨Z486,(R (R Z2143 u44 44) u58 58),Z3652,Z486⟩,⟨Z810,Z2426,Z3882,Z810⟩,⟨(R u28 Z1411 28),Z2771,Z3979,(R u28 Z1411 28)⟩,⟨Z1831,Z3178,Z4095,Z1831⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1911 37),(R Z3311 u127 127),Z4120⟩,⟨(R (R Z612 u75 75) u92 92),(R Z2271 u100 100),Z3721,(R (R Z612 u75 75) u92 92)⟩,⟨(R (R Z933 u81 81) u84 84),Z2484,(R Z3922 u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1532,(R Z2884 u64 64),(R Z4026 u84 84),Z1532⟩⟩,⟨⟨Z178,(R u101 Z1997 101),Z3420,Z4142⟩,⟨Z722,Z2356,Z3810,Z722⟩,⟨Z1128,(R u115 (R u83 Z2630 83) 115),(R Z3943 u84 84),Z1128⟩,⟨(R u95 Z1641 95),(R u57 Z2927 57),Z4046,(R u95 Z1641 95)⟩⟩,⟨⟨(R u1 Z408 1),Z2052,Z3568,(R u1 Z408 1)⟩,⟨Z789,(R u63 Z2388 63),Z3863,Z789⟩,⟨Z1294,(R u115 Z2678 115),(R Z3963 u84 84),Z1294⟩,⟨Z1732,Z3052,(R Z4080 u100 100),Z1732⟩⟩,⟨⟨Z496,(R Z2193 u44 44),Z3658,Z496⟩,⟨Z816,Z2437,Z3896,Z816⟩,⟨(R u28 (R Z1417 u27 27) 28),Z2792,(R Z3993 u100 100),(R u28 (R Z1417 u27 27) 28)⟩,⟨(R Z1843 u44 44),(R (R Z3184 u58 58) u64 64),Z4099,(R Z1843 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1957,Z3321,Z4125⟩,⟨(R (R Z616 u75 75) u92 92),(R u101 Z2317 101),Z3760,(R (R Z616 u75 75) u92 92)⟩,⟨(R u28 Z1007 28),Z2541,Z3927,(R u28 Z1007 28)⟩,⟨Z1540,Z2908,(R Z4031 u84 84),Z1540⟩⟩,⟨⟨Z289,Z2011,Z3449,Z4146⟩,⟨(R Z748 u31 31),Z2365,Z3827,(R Z748 u31 31)⟩,⟨Z1195,Z2658,Z3948,Z1195⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2974 121) 122),Z4066,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z466,(R u57 Z2067 57),Z3598,Z466⟩,⟨Z793,(R u63 Z2394 63),Z3873,Z793⟩,⟨(R u122 Z1333 122),(R u37 (R u21 Z2719 21) 37),Z3968,(R u122 Z1333 122)⟩,⟨Z1774,Z3095,Z4084,Z1774⟩⟩,⟨⟨Z500,(R (R Z2221 u75 75) u123 123),Z3668,Z500⟩,⟨Z821,(R Z2459 u64 64),Z3904,Z821⟩,⟨Z1500,(R u63 Z2814 63),Z4001,Z1500⟩,⟨(R u101 Z1890 101),(R (R u63 (R Z3234 u31 31) 63) u64 64),(R Z4105 u100 100),(R u101 Z1890 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1896 101),Z3303,(R Z4111 u100 100)⟩,⟨(R Z533 u27 27),Z2255,Z3710,(R Z533 u27 27)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2467,Z3909,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1516,(R (R Z2856 u87 87) u127 127),(R Z4019 u84 84),Z1516⟩⟩,⟨⟨Z141,(R u37 Z1974 37),Z3333,Z4131⟩,⟨Z651,Z2340,Z3773,Z651⟩,⟨Z1076,(R Z2562 u58 58),Z3932,Z1076⟩,⟨(R u95 Z1582 95),(R u57 Z2920 57),(R Z4038 u100 100),(R u95 Z1582 95)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z2028,Z3514,Z4158⟩,⟨Z777,Z2372,Z3835,Z777⟩,⟨Z1222,Z2663,Z3953,Z1222⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u122 (R u121 Z2979 121) 122),Z4071,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z478,(R (R Z2140 u44 44) u58 58),Z3644,Z478⟩,⟨Z806,Z2413,Z3879,Z806⟩,⟨(R u28 Z1408 28),Z2765,Z3976,(R u28 Z1408 28)⟩,⟨Z1821,(R u63 (R u57 Z3118 57) 63),Z4092,Z1821⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R u37 Z1906 37),Z3308,Z4116⟩,⟨(R u28 Z579 28),Z2265,Z3716,(R u28 Z579 28)⟩,⟨Z926,Z2473,Z3918,Z926⟩,⟨Z1527,Z2875,(R Z4023 u84 84),Z1527⟩⟩,⟨⟨Z159,(R u101 Z1987 101),Z3341,Z4137⟩,⟨Z671,Z2345,Z3778,Z671⟩,⟨(R u85 Z1105 85),(R Z2567 u58 58),Z3937,(R u85 Z1105 85)⟩,⟨Z1606,(R u57 Z2924 57),Z4042,Z1606⟩⟩,⟨⟨Z404,Z2045,Z3525,Z4165⟩,⟨Z784,Z2381,Z3860,Z784⟩,⟨(R Z1256 u27 27),Z2667,Z3958,(R Z1256 u27 27)⟩,⟨Z1727,(R u63 (R u57 Z3000 57) 63),Z4076,Z1727⟩⟩,⟨⟨Z488,(R Z2165 u105 105),Z3653,Z488⟩,⟨Z811,(R Z2432 u127 127),Z3883,Z811⟩,⟨(R u28 Z1412 28),Z2776,(R Z3981 u84 84),(R u28 Z1412 28)⟩,⟨(R Z1839 u44 44),(R (R Z3179 u58 58) u64 64),Z4096,(R Z1839 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 Z1913 37),Z3317,Z4121⟩,⟨(R Z613 u75 75),(R Z2275 u100 100),Z3756,(R Z613 u75 75)⟩,⟨(R u28 Z1000 28),Z2486,Z3923,(R u28 Z1000 28)⟩,⟨Z1537,(R Z2885 u64 64),(R Z4028 u84 84),Z1537⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R u101 Z1999 101),Z3424,Z4143⟩,⟨Z723,Z2358,Z3816,Z723⟩,⟨(R u21 Z1133 21),(R u115 (R u83 Z2639 83) 115),Z3944,(R u21 Z1133 21)⟩,⟨(R u95 Z1642 95),(R u57 Z2928 57),Z4047,(R u95 Z1642 95)⟩⟩,⟨⟨(R u1 Z414 1),Z2057,Z3569,(R u1 Z414 1)⟩,⟨Z790,Z2389,Z3864,Z790⟩,⟨(R u28 Z1299 28),(R (R Z2699 u84 84) u100 100),Z3964,(R u28 Z1299 28)⟩,⟨(R Z1762 u100 100),(R (R (R Z3073 u44 44) u58 58) u64 64),Z4081,(R Z1762 u100 100)⟩⟩,⟨⟨Z497,(R (R Z2217 u105 105) u123 123),Z3661,Z497⟩,⟨Z817,(R (R Z2456 u44 44) u64 64),(R Z3900 u84 84),Z817⟩,⟨(R u21 Z1455 21),Z2794,Z3995,(R u21 Z1455 21)⟩,⟨(R Z1844 u44 44),(R Z3208 u125 125),Z4100,(R Z1844 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u37 Z1959 37),Z3325,Z4127⟩,⟨Z618,Z2329,Z3761,Z618⟩,⟨(R Z1012 u19 19),Z2547,(R Z3928 u100 100),(R Z1012 u19 19)⟩,⟨Z1541,Z2909,(R Z4032 u84 84),Z1541⟩⟩,⟨⟨Z308,Z2016,Z3467,Z4154⟩,⟨(R u95 Z760 95),Z2366,Z3828,(R u95 Z760 95)⟩,⟨Z1199,Z2659,(R Z3949 u100 100),Z1199⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2975 121) 122),(R Z4067 u100 100),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z469,(R u57 Z2070 57),Z3604,Z469⟩,⟨Z795,(R u63 Z2398 63),Z3874,Z795⟩,⟨(R (R Z1335 u89 89) u92 92),(R u37 (R u21 Z2720 21) 37),(R Z3969 u100 100),(R (R Z1335 u89 89) u92 92)⟩,⟨(R Z1788 u51 51),(R (R Z3103 u92 92) u123 123),Z4085,(R Z1788 u51 51)⟩⟩,⟨⟨Z501,(R (R (R Z2222 u75 75) u105 105) u123 123),Z3670,Z501⟩,⟨Z822,(R (R Z2460 u44 44) u64 64),Z3905,Z822⟩,⟨Z1504,(R u63 Z2815 63),Z4009,Z1504⟩,⟨(R u101 Z1891 101),(R (R u63 (R Z3235 u31 31) 63) u64 64),(R Z4106 u100 100),(R u101 Z1891 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1898 101),Z3305,(R Z4112 u100 100)⟩,⟨Z565,Z2256,Z3712,Z565⟩,⟨Z883,Z2468,Z3910,Z883⟩,⟨Z1518,Z2859,(R Z4020 u84 84),Z1518⟩⟩,⟨⟨Z151,Z1983,Z3335,Z4133⟩,⟨Z656,Z2341,Z3774,Z656⟩,⟨(R u21 Z1083 21),(R Z2563 u58 58),Z3934,(R u21 Z1083 21)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R u57 Z2921 57),Z4039,(R u95 (R u91 Z1585 91) 95)⟩⟩,⟨⟨Z383,Z2029,Z3515,Z4159⟩,⟨Z780,Z2373,Z3854,Z780⟩,⟨Z1223,Z2664,Z3955,Z1223⟩,⟨Z1712,(R u122 (R u121 Z2980 121) 122),Z4073,Z1712⟩⟩,⟨⟨Z479,(R (R Z2141 u44 44) u58 58),Z3645,Z479⟩,⟨Z808,Z2415,Z3880,Z808⟩,⟨(R u28 Z1409 28),Z2766,Z3977,(R u28 Z1409 28)⟩,⟨Z1824,Z3158,Z4093,Z1824⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1907 37),Z3309,Z4118⟩,⟨(R Z587 u44 44),Z2268,Z3718,(R Z587 u44 44)⟩,⟨Z929,Z2478,Z3919,Z929⟩,⟨Z1529,(R Z2880 u64 64),(R Z4024 u84 84),Z1529⟩⟩,⟨⟨Z160,(R u101 Z1988 101),Z3390,Z4138⟩,⟨Z718,Z2346,Z3780,Z718⟩,⟨(R u85 Z1106 85),(R Z2590 u113 113),Z3938,(R u85 Z1106 85)⟩,⟨(R (R Z1630 u31 31) u64 64),(R u57 Z2925 57),Z4044,(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z405,Z2047,Z3561,Z405⟩,⟨Z786,Z2382,Z3861,Z786⟩,⟨Z1288,(R u115 Z2674 115),Z3959,Z1288⟩,⟨Z1728,(R u57 Z3002 57),Z4077,Z1728⟩⟩,⟨⟨Z489,Z2170,Z3654,Z489⟩,⟨Z814,(R Z2434 u127 127),Z3885,Z814⟩,⟨(R u28 Z1413 28),Z2777,Z3983,(R u28 Z1413 28)⟩,⟨(R Z1840 u44 44),(R (R Z3180 u58 58) u64 64),Z4097,(R Z1840 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1933 101),Z3318,Z4122⟩,⟨(R (R Z614 u75 75) u92 92),(R u101 Z2304 101),Z3758,(R (R Z614 u75 75) u92 92)⟩,⟨(R u28 Z1003 28),Z2487,Z3925,(R u28 Z1003 28)⟩,⟨Z1538,Z2906,(R Z4029 u84 84),Z1538⟩⟩,⟨⟨Z287,(R u101 Z2000 101),Z3430,Z4144⟩,⟨Z724,Z2361,Z3820,Z724⟩,⟨Z1182,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3946,Z1182⟩,⟨(R Z1658 u92 92),(R (R u57 Z2929 57) u58 58),Z4048,(R Z1658 u92 92)⟩⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R Z2058 u100 100),Z3570,(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨Z791,(R u63 Z2390 63),Z3866,Z791⟩,⟨(R u28 Z1300 28),(R u37 (R u21 Z2710 21) 37),Z3966,(R u28 Z1300 28)⟩,⟨Z1765,(R u122 Z3090 122),Z4082,Z1765⟩⟩,⟨⟨Z498,(R (R (R Z2219 u75 75) u105 105) u123 123),Z3663,Z498⟩,⟨Z819,(R Z2457 u44 44),Z3901,Z819⟩,⟨(R u95 (R u85 Z1475 85) 95),Z2804,Z3997,(R u95 (R u85 Z1475 85) 95)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R u63 Z3232 63) u64 64),(R Z4103 u100 100),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1970 37),Z3327,Z4128⟩,⟨(R Z643 u5 5),Z2330,Z3762,(R Z643 u5 5)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2553,Z3929,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1542,Z2910,Z4035,Z1542⟩⟩,⟨⟨Z309,Z2017,Z3508,Z4155⟩,⟨(R u95 Z764 95),Z2368,Z3829,(R u95 Z764 95)⟩,⟨Z1200,Z2660,Z3950,Z1200⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2976 121) 122),Z4068,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z472,(R u57 Z2074 57),Z3613,Z472⟩,⟨Z796,(R u63 Z2399 63),Z3875,Z796⟩,⟨(R u28 Z1405 28),(R u101 (R u85 Z2742 85) 101),Z3970,(R u28 Z1405 28)⟩,⟨(R Z1791 u51 51),(R u63 (R u57 Z3106 57) 63),Z4086,(R Z1791 u51 51)⟩⟩,⟨⟨Z502,Z2250,Z3680,Z502⟩,⟨Z823,(R (R Z2461 u44 44) u64 64),(R Z3906 u100 100),Z823⟩,⟨Z1507,(R u63 Z2826 63),Z4011,Z1507⟩,⟨(R u101 Z1892 101),(R (R u63 (R Z3236 u31 31) 63) u64 64),(R Z4108 u100 100),(R u101 Z1892 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
