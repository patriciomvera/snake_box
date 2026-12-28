import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2045150 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026915284316102788) (lf 118210990497927) (lf 1080992019110461640)) (node (node (lf 95118293049477) (lf 10200989720) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 14966972615) (lf 958547)) (node (node (lf 87421443301511) (lf 12080144436) (lf 87421443301511) (lf 87421443301511)) (lf 31339772796967) (lf 119311441666201) (lf 2072827)) (node (node (lf 8117288054694580748428) (lf 15435874388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953575611) (lf 123710025212113) (lf 3449251))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (lf 10920724715757726105608) (lf 114912455614661) (lf 139104396091621)) (node (node (lf 6493974569610265067656) (lf 98966515908636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 132505178579145) (lf 2007251)) (node (node (lf 88520954929301) (lf 688182) (lf 88520954929301) (lf 88520954929301)) (lf 4362543157) (lf 68725718605909) (lf 141304224653501)) (node (node (lf 8191210140627843104910) (lf 126459138850916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 141300197744829) (lf 9445746397715736690848) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 1794253) (lf 16175194343)) (node (node (lf 1220629) (lf 10603888670) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 6107586579) (lf 958549)) (node (node (lf 7969822190145161576596) (lf 126456722931776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16845873339) (lf 1008927827197264028) (lf 1153058960071049406)) (node (lf 88521357598865) (lf 9445602263833815416992) (lf 130307766132901) (lf 3473717))) (node (node (node (lf 84122371432581) (lf 86871082516496) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 15906480325) (lf 13577380161132188794928)) (node (node (lf 810733705035423890) (lf 16107044899) (lf 810733705035423890) (lf 810733705035423890)) (lf 93091568025198314593337364) (lf 12618104419007622332438) (lf 7986798679)) (node (node (lf 981886983952629915) (lf 15436636262) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 123710025097375) (lf 17249050817)) (node (lf 303139) (lf 125907840344261) (lf 131407143297191) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 127007486173319) (lf 909419)) (node (node (lf 918828892453707908) (lf 109961363914776) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 16040714383) (lf 974931)) (node (node (lf 118208171532423) (lf 117659824472116) (lf 118208171532423) (lf 118208171532423)) (lf 93696104730989123407855638) (lf 6376104027) (lf 2056379)) (node (node (lf 34636696870935) (lf 123159664394326) (lf 34636696870935) (lf 34636696870935)) (lf 12819325087) (lf 123710025113761) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (lf 101716705222823) (lf 128107668906183) (lf 139104396091565)) (node (node (lf 7674638256168252850312) (lf 10469670940) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 132506252353737) (lf 2023635)) (node (node (lf 88520954929289) (lf 15435874358) (lf 88520954929289) (lf 88520954929289)) (lf 4362543145) (lf 68725987057693) (lf 9445872513900345000124)) (node (node (lf 18144022470673) (lf 15772467302) (lf 18144022470673) (lf 18144022470673)) (lf 141300197744817) (lf 15504023779) (lf 3375401))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 1925327) (lf 16175194287)) (node (node (lf 29138736029701) (lf 131951999451166) (lf 29138736029701) (lf 29138736029701)) (lf 8855301943827497320592) (lf 981902380672499858) (lf 8389566517)) (node (node (lf 17044376608787) (lf 138551351017536) (lf 17044376608787) (lf 17044376608787)) (lf 16845856923) (lf 1826911) (lf 1126035162746568894)) (node (lf 123708011454623) (lf 680003) (lf 8707908163813707907236) (lf 3408183))) (node (node (node (lf 110512261111941) (lf 9664225296) (lf 110512261111941) (lf 110512261111941)) (lf 12684992677) (lf 15906480269) (lf 132507192074449)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (lf 103915996995749) (lf 122610110881943) (lf 2023639)) (node (node (lf 51129237069845) (lf 16107724912) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472861) (lf 14967038159) (lf 141304224686305)) (node (lf 55528088969221) (lf 918844288368394372) (lf 9076870068535266164902) (lf 3195211)))) (node (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 8486466157489704943750) (lf 1958123)) (node (node (lf 113809185431687) (lf 125354526933016) (lf 113809185431687) (lf 113809185431687)) (lf 16040583343) (lf 53331750363153) (lf 1007667)) (node (node (lf 963857191810515078) (lf 12080472116) (lf 963857191810515078) (lf 963857191810515078)) (lf 1515577) (lf 14832853203) (lf 70926889607229)) (node (node (lf 88521357615247) (lf 131955757547606) (lf 88521357615247) (lf 88521357615247)) (lf 70922862583865) (lf 123709890961569) (lf 3178773))) (node (node (node (lf 4764803079) (lf 3539303) (lf 4764803079) (lf 4764803079)) (lf 128104984289445) (lf 7969930299079227113608) (lf 130307497500845)) (node (node (lf 82814444134824463330082835) (lf 15771861020) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390276241) (lf 8265082710607389065360) (lf 2056371)) (node (node (lf 88520954912905) (lf 16912449590) (lf 88520954912905) (lf 88520954912905)) (lf 106115288703129) (lf 139103322218715) (lf 17248936159)) (node (node (lf 53328528793617) (lf 16912449643) (lf 53328528793617) (lf 53328528793617)) (lf 141300197728433) (lf 13134604257418382426180) (lf 3162411))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (lf 1925307) (lf 1679437) (lf 16040714415)) (node (node (lf 46732801187861) (lf 442403) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 12544308438262509879316) (lf 16980549861)) (node (node (lf 102815008792731) (lf 1597524) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 12913153249393756454942) (lf 8658067521)) (node (lf 123708011454621) (lf 1728707) (lf 1892455) (lf 3473729))) (node (node (node (lf 110512261243017) (lf 123154966773776) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 7449747535) (lf 9445818464107210014928)) (node (node (lf 30238650327059) (lf 117659019165736) (lf 30238650327059) (lf 30238650327059)) (lf 134702859460773) (lf 9076798002144061571270) (lf 70376663973944)) (node (node (lf 85837127663781805736230924) (lf 117661166649416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905906333) (lf 8265145767599913156766) (lf 3162371)) (node (lf 125905692598437) (lf 47834058006599) (lf 128108608659625) (lf 3375445)))) (node (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 126455515504774) (lf 1477224663142154308) (lf 68727060930661)) (node (node (lf 927837190414786694) (lf 131951596797976) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941189333009) (lf 132505178595529) (lf 111830139851395718072385586)) (node (node (lf 10330320810210796666888) (lf 12885426230) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362543159) (lf 14698569883) (lf 114852675792889672658288700)) (node (node (lf 122608365609119) (lf 15033262176) (lf 122608365609119) (lf 122608365609119)) (lf 96718788228420168508112928) (lf 141302345441441) (lf 3490073))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 10603642910) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 1728595) (lf 9224480056518695862450)) (node (node (lf 101715631349897) (lf 12885590080) (lf 101715631349897) (lf 101715631349897)) (lf 1531963) (lf 123709890863261) (lf 16577847487)) (node (lf 53328528744465) (lf 9445602264933595545776) (lf 130307766132963) (lf 3391789))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 14832771277) (lf 62129856946225)) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286629) (lf 1761367) (lf 2023543)) (node (node (lf 120407194820755) (lf 15033983072) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665309) (lf 123710025162959) (lf 8657838145)) (node (lf 123708011454609) (lf 55531042054213) (lf 13208400242012120989734) (lf 3227973))) (node (node (node (lf 15944059559941) (lf 86871619387416) (lf 15944059559941) (lf 15944059559941)) (lf 3288719399) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 47832447049751) (lf 131952670539816) (lf 47832447049751) (lf 47832447049751)) (lf 9002857885867424759956) (lf 9076798002144061472918) (lf 8389615707)) (node (node (lf 121508719730843) (lf 138551887888456) (lf 121508719730843) (lf 121508719730843)) (lf 9298010295745849426076) (lf 12986944728738600452128) (lf 3293443)) (node (lf 99517413499013) (lf 118211393167559) (lf 132506789388489) (lf 3490133))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (lf 1026919682362613892) (lf 127007083520135) (lf 1080992019110461608)) (node (node (lf 774704907479523460) (lf 105563317338136) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819243183) (lf 16040714439) (lf 958515)) (node (node (lf 118208171548823) (lf 13087703092) (lf 118208171548823) (lf 118208171548823)) (lf 34638441930791) (lf 123709622395033) (lf 16980599003)) (node (node (lf 8117414157133615939732) (lf 1925204) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691307167) (lf 123710025212065) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3506533) (lf 11074117765) (lf 11074117765)) (lf 10920724719606218145800) (lf 119311039013063) (lf 132507057823949)) (node (node (lf 7674566190327676371080) (lf 10469425180) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 132506252353741) (lf 2007219)) (node (node (lf 84122774184073) (lf 14362001462) (lf 84122774184073) (lf 84122774184073)) (lf 31339638497305) (lf 51133398294557) (lf 139104664527069)) (node (node (lf 8191210140627843072142) (lf 15772450916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691389105) (lf 9445746396616225063072) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 483373) (lf 1925325) (lf 132507192058063)) (node (node (lf 46731190509587) (lf 117658348077086) (lf 46731190509587) (lf 46731190509587)) (lf 7084346957107568115856) (lf 14698602707) (lf 958517)) (node (node (lf 7969822186296669536392) (lf 12885778496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819325107) (lf 1135030266232520860) (lf 1153058960070918334)) (node (lf 106113677910169) (lf 1597507) (lf 130307497435301) (lf 3506485))) (node (node (node (lf 92918464454789) (lf 98965710602256) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 13758931085) (lf 132507192107241)) (node (node (lf 810731505810817156) (lf 16912449571) (lf 810731505810817156) (lf 810731505810817156)) (lf 93091568007182266614972436) (lf 12618104422856248573974) (lf 7986798647)) (node (node (lf 981886983818403986) (lf 1925187) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 15101321375) (lf 17248952545)) (node (lf 1351717) (lf 112713432342661) (lf 9076870068535266394310) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 127008023044231) (lf 876643)) (node (node (lf 25840603766799) (lf 10201235480) (lf 25840603766799) (lf 25840603766799)) (lf 11745419407) (lf 8781650092566125265038) (lf 974899)) (node (node (lf 711652314142883974) (lf 123157382692916) (lf 711652314142883974) (lf 711652314142883974)) (lf 93696104703966975552176150) (lf 8255152219) (lf 16846119099)) (node (node (lf 86441664369572614550798358) (lf 125358687682646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819226783) (lf 141302345490593) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (lf 97318121824393) (lf 119310502109321) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 123709085524113) (lf 2023603)) (node (node (lf 101715631349911) (lf 876598) (lf 101715631349911) (lf 101715631349911)) (lf 4362543129) (lf 68725718556749) (lf 9445872513899808129212)) (node (node (lf 53328528793629) (lf 131956831289446) (lf 53328528793629) (lf 53328528793629)) (lf 106115557171377) (lf 1053968771944571074) (lf 3408169))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 1794243) (lf 132507191861423)) (node (node (lf 46732801155093) (lf 138549069316126) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 51132995510293) (lf 7852564565)) (node (node (lf 32437673631771) (lf 13422362691) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150620029082) (lf 53332690001951) (lf 2105473)) (node (lf 106113677893785) (lf 811075) (lf 9003056068993060733092) (lf 3473719))) (node (node (node (lf 92919001391241) (lf 109960827043856) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 8707854109071898083468) (lf 132507191877809)) (node (node (lf 30238650343447) (lf 11274838056) (lf 30238650343447) (lf 30238650343447)) (lf 103915996995733) (lf 135804250415303) (lf 16577781975)) (node (node (lf 51129505521685) (lf 16912449603) (lf 51129505521685) (lf 51129505521685)) (lf 103915996946589) (lf 122609976598687) (lf 141304224686273)) (node (lf 88253503491431971867082756) (lf 1026930679425286276) (lf 9076870067985174806694) (lf 3244363)))) (node (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 1646665) (lf 1925347)) (node (node (lf 113810124972175) (lf 126454038577176) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 62127843385361) (lf 811091)) (node (node (lf 1253401) (lf 15772057652) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 16846135515) (lf 70926889492573)) (node (node (lf 105014166282395) (lf 138552827412566) (lf 105014166282395) (lf 105014166282395)) (lf 70922862567481) (lf 141302345474257) (lf 3375385))) (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (lf 128105521160357) (lf 8560226109437932765320) (lf 139104127393965)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 8855378520966094717072) (lf 1859795)) (node (node (lf 119307817394325) (lf 12885450816) (lf 119307817394325) (lf 119307817394325)) (lf 101716973658265) (lf 123709890977949) (lf 17248936127)) (node (node (lf 53328528777241) (lf 16913358972) (lf 53328528777241) (lf 53328528777241)) (lf 141300197728417) (lf 13134604257418382426148) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (lf 128655344124076) (lf 7315497029) (lf 8855513644349823500462)) (node (node (lf 83417800140907063963435012) (lf 12885426211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824083) (lf 12544308434414017740820) (lf 16980549813)) (node (node (lf 120407194837147) (lf 14362001475) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 123710025195735) (lf 70926889525345)) (node (lf 106113677861009) (lf 1859779) (lf 13208400242012121219142) (lf 3522881))) (node (node (node (lf 7379382255801213173892) (lf 131951059927056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218125) (lf 6375989319) (lf 9445818464107210014896)) (node (node (lf 47832446984211) (lf 123156577386536) (lf 47832446984211) (lf 47832446984211)) (lf 134702859460757) (lf 8191327264458147414166) (lf 7919796280)) (node (node (lf 88521223397525) (lf 123158724870216) (lf 88521223397525) (lf 88521223397525)) (lf 7084401006900703232156) (lf 1843297) (lf 3187075)) (node (lf 99517145063557) (lf 56630151028807) (lf 132506789404873) (lf 3391829)))) (node (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 1477220814650114056) (lf 68726792429645)) (node (node (lf 927837191354318991) (lf 138548666662936) (lf 927837191354318991) (lf 927837191354318991)) (lf 26941055115281) (lf 132506252353743) (lf 2023669)) (node (node (lf 10330428900450345598996) (lf 548918) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339772715033) (lf 16846119067) (lf 114852675792889672121417788)) (node (node (lf 7010483411371519295630) (lf 15772418144) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115691421881) (lf 9445746397716005191888) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 105563719991326) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 5839167571) (lf 2007157)) (node (node (lf 119307817394313) (lf 117660629778496) (lf 119307817394313) (lf 119307817394313)) (lf 4228358203) (lf 139103322218653) (lf 16577716415)) (node (lf 88521357631641) (lf 9445602264933595545760) (lf 130307497681093) (lf 3375413))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 15906513101) (lf 13577380161132323242064)) (node (node (lf 99516071190661) (lf 15033172003) (lf 99516071190661) (lf 99516071190661)) (lf 33538930286613) (lf 12618104422856248672326) (lf 974951)) (node (node (lf 120409073901723) (lf 15301640259) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021045) (lf 15101321431) (lf 70926084087873)) (node (lf 7084274890716363292816) (lf 55531042086981) (lf 131407277777095) (lf 3293509))) (node (node (node (lf 24740957921293) (lf 10200834072) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 14966989007) (lf 974965)) (node (node (lf 47832446984199) (lf 138549740404776) (lf 47832446984199) (lf 47832446984199)) (lf 9002839869819446395028) (lf 9076798001593970114710) (lf 8389615675)) (node (node (lf 121506840682645) (lf 14362001492) (lf 121506840682645) (lf 121506840682645)) (lf 9298023808193998979228) (lf 12987084341976450695200) (lf 3326211)) (node (lf 125906229502117) (lf 127007486189767) (lf 132506789388457) (lf 3539285))))) (node (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 127008023109831) (lf 1080992019110232232)) (node (node (lf 918820095555379332) (lf 10201096216) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702671) (lf 13893165199) (lf 1007735)) (node (node (lf 118207768879239) (lf 109963242962996) (lf 118207768879239) (lf 118207768879239)) (lf 93694038668630720082395158) (lf 119311374549144) (lf 16980598971)) (node (node (lf 8117414157133615890572) (lf 16107044948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953575599) (lf 123710025179345) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (lf 97318121824421) (lf 128107132035271) (lf 132507057823917)) (node (node (lf 7674638247921714299016) (lf 105563585773596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 123709085556881) (lf 2056439)) (node (node (lf 101715094462613) (lf 15033172022) (lf 101715094462613) (lf 101715094462613)) (lf 3825639465) (lf 68725987057749) (lf 9445872513900345131228)) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (lf 106115691389089) (lf 1859683) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3539315) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 1695939) (lf 132507192058031)) (node (node (lf 29139004497941) (lf 123155906297886) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320616) (lf 14430134419) (lf 8389566565)) (node (node (lf 7969822190145161576584) (lf 15772155968) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819325083) (lf 1135028616763637916) (lf 1153058959534047422)) (node (lf 123705863954585) (lf 565315) (lf 9003074085041039229124) (lf 3522869))) (node (node (node (lf 92919001325701) (lf 9664118800) (lf 92919001325701) (lf 92919001325701)) (lf 11879686285) (lf 15906611405) (lf 132507192107217)) (node (node (lf 810733704834072708) (lf 98967321215016) (lf 810733704834072708) (lf 810733704834072708)) (lf 93091568025196665124454420) (lf 119311441748167) (lf 7986667575)) (node (node (lf 981886983952621714) (lf 1925315) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 14967070935) (lf 17248952513)) (node (lf 55528357437477) (lf 125907571875973) (lf 9076870068535266394278) (lf 3490121)))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 7896134315035445444742) (lf 1007723)) (node (node (lf 43432789811215) (lf 117657945423896) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 1712209) (lf 1007715)) (node (node (lf 963857191877664914) (lf 125356405981236) (lf 963857191877664914) (lf 963857191877664914)) (lf 93696104730989123407757334) (lf 6376087579) (lf 2072701)) (node (node (lf 86441664369572614550765582) (lf 126458199326806) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 864796144299262110) (lf 123709890961617) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289447) (lf 119311039013001) (lf 139104127590605)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 132505178546321) (lf 2056419)) (node (node (lf 119307817394327) (lf 1925174) (lf 119307817394327) (lf 119307817394327)) (lf 3825541145) (lf 51132995575837) (lf 9335178535360133824700)) (node (node (lf 18144022437905) (lf 138553901154406) (lf 18144022437905) (lf 18144022437905)) (lf 106115557171361) (lf 1876069) (lf 3457321))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 1925339) (lf 16040911055)) (node (node (lf 29139004465157) (lf 11274616867) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 12544308438262509879364) (lf 7852564533)) (node (node (lf 50029859676187) (lf 13423370312) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 52232909938719) (lf 8658067569)) (node (lf 123705863938201) (lf 1614019) (lf 9003074083391570215076) (lf 3506487))) (node (node (node (lf 110511187435657) (lf 9664364560) (lf 110511187435657) (lf 110511187435657)) (lf 15906218149) (lf 5436465223) (lf 132507057856721)) (node (node (lf 47830836387863) (lf 13087604776) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 119311441649815) (lf 8590901364)) (node (node (lf 33537050976269) (lf 16913031292) (lf 33537050976269) (lf 33537050976269)) (lf 139100905971885) (lf 14967038111) (lf 141304224555201)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 132506789404901) (lf 3293515)))) (node (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (lf 127005338427527) (lf 44535120453701) (lf 2056427)) (node (node (lf 96217938911367) (lf 10201423896) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 62128917192721) (lf 811059)) (node (node (lf 31338296188949) (lf 131953475846196) (lf 31338296188949) (lf 31338296188949)) (lf 31339772813337) (lf 14832853147) (lf 70926889492541)) (node (node (lf 105014166282391) (lf 125359358771296) (lf 105014166282391) (lf 105014166282391)) (lf 70922862534689) (lf 123709890896033) (lf 3408153))) (node (node (node (lf 4764917767) (lf 3342701) (lf 4764917767) (lf 4764917767)) (lf 128105521160329) (lf 8560262138234951729288) (lf 9298240007368016167084)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 8855446076609906933904) (lf 1859763)) (node (node (lf 119307280490633) (lf 13087801408) (lf 119307280490633) (lf 119307280490633)) (lf 106115288604825) (lf 139103053766813) (lf 17248805055)) (node (node (lf 53328528777233) (lf 138554572243056) (lf 53328528777233) (lf 53328528777233)) (lf 106115288670369) (lf 13134604253569890156580) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 40134926016521) (lf 40134926016521)) (lf 4094042157) (lf 7315628109) (lf 1974385)) (node (node (lf 99516071190675) (lf 1597475) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 102762974726246480931749908) (lf 16443547829)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187741) (lf 15101321435) (lf 8657969249)) (node (lf 123705863905425) (lf 1613893) (lf 13208400242012121219110) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 138548129792016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488437388) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 30238650327047) (lf 11275165736) (lf 30238650327047) (lf 30238650327047)) (lf 6936804533563976614036) (lf 9076798002144061571222) (lf 8590901304)) (node (node (lf 103914654638235) (lf 15772221512) (lf 103914654638235) (lf 103914654638235)) (lf 9298023808194401697948) (lf 70925010329693) (lf 3227907)) (node (lf 125906229469349) (lf 56630687899719) (lf 132506789404841) (lf 3424597)))) (node (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (lf 31338833158153) (lf 1477224663142154248) (lf 68726792429613)) (node (node (lf 927837191354310790) (lf 86871887822876) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446953) (lf 123709085573265) (lf 2056437)) (node (node (lf 10330428900450345598984) (lf 1597494) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825655849) (lf 9224371956933029675162) (lf 114852565098911132447113276)) (node (node (lf 8191075032088930599054) (lf 131956428636256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691421873) (lf 9445746397716005191840) (lf 3440925))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 1695949) (lf 1957999)) (node (node (lf 12013756563) (lf 10603749406) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 6107603027) (lf 1024117)) (node (node (lf 6789122479188201341064) (lf 123158187999296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819341499) (lf 139103053652125) (lf 16040845503)) (node (lf 106113677910173) (lf 9445602264933595480224) (lf 130307497681061) (lf 3391797))) (node (node (node (lf 92919001325703) (lf 83572547584016) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 14027432077) (lf 13577380161132323242032)) (node (node (lf 99516339626117) (lf 15301640227) (lf 99516339626117) (lf 99516339626117)) (lf 93089501971846011145191444) (lf 12617996332616565440534) (lf 974935)) (node (node (lf 837756402579759250) (lf 15302418532) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 123710025162911) (lf 17249050865)) (node (lf 8264866511433774596240) (lf 55531042021381) (lf 131407277777063) (lf 3375433))) (node (node (node (lf 42333143965709) (lf 92369177608216) (lf 42333143965709) (lf 42333143965709)) (lf 7449485359) (lf 16040730831) (lf 1007733)) (node (node (lf 87421443301523) (lf 12080037940) (lf 87421443301523) (lf 87421443301523)) (lf 9002857884217955877012) (lf 123709622509769) (lf 8255135803)) (node (node (lf 121506572181645) (lf 15033172052) (lf 121506572181645) (lf 121506572181645)) (lf 1564735) (lf 106390194929471084095471648) (lf 3350935)) (node (lf 125906229436549) (lf 113812943986823) (lf 128108474212521) (lf 3359063))))) (node (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 118211393151111) (lf 893035)) (node (node (lf 918828892453732493) (lf 13087473688) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040468655) (lf 16040845519) (lf 974947)) (node (node (lf 118208171532435) (lf 12080283700) (lf 118208171532435) (lf 118208171532435)) (lf 93696104730989123407855654) (lf 123159866572952) (lf 2056411)) (node (node (lf 1302559) (lf 16912449620) (lf 1302559) (lf 1302559)) (lf 12953575583) (lf 123710025179297) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 114912455614601) (lf 139104396091597)) (node (node (lf 7674638256168252850316) (lf 10469531676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 132505178579089) (lf 2023651)) (node (node (lf 119307280507029) (lf 15301640246) (lf 119307280507029) (lf 119307280507029)) (lf 3825639449) (lf 53332555767837) (lf 9445872513900345131196)) (node (node (lf 18144022470681) (lf 138553766936676) (lf 18144022470681) (lf 18144022470681)) (lf 106115691323553) (lf 6913040483) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 1794255) (lf 16175194319)) (node (node (lf 46731190542357) (lf 15771877406) (lf 46731190542357) (lf 46731190542357)) (lf 8855234388183685070992) (lf 14698569875) (lf 8389566549)) (node (node (lf 7969822190145161560200) (lf 131954281152576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16845889723) (lf 1135030266232406172) (lf 1153056760510791870)) (node (lf 123705863954577) (lf 581699) (lf 9003074085041039229092) (lf 3359031))) (node (node (node (lf 110511187370117) (lf 105562780467216) (lf 110511187370117) (lf 110511187370117)) (lf 15906250925) (lf 14832738445) (lf 132507192107185)) (node (node (lf 810733705035423876) (lf 11274731560) (lf 810733705035423876) (lf 810733705035423876)) (lf 93091568025198314593222676) (lf 122610110881991) (lf 2023655)) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 14967070879) (lf 17248821441)) (node (lf 55528894308389) (lf 125907840311429) (lf 9076843046387410583718) (lf 3162443)))) (node (node (node (node (lf 106662426886276) (lf 3408225) (lf 106662426886276) (lf 106662426886276)) (lf 96218610196615) (lf 8486430125394151096454) (lf 1941739)) (node (node (lf 87420906365063) (lf 123155503644696) (lf 87420906365063) (lf 87420906365063)) (lf 12819226767) (lf 62128917192777) (lf 1007699)) (node (node (lf 963857191877664902) (lf 126455917625396) (lf 963857191877664902) (lf 963857191877664902)) (lf 93696104730988573316399126) (lf 14967087323) (lf 70926889607277)) (node (node (lf 88521357615255) (lf 15772336214) (lf 88521357615255) (lf 88521357615255)) (lf 1581121) (lf 141302345474265) (lf 3522835))) (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 8560262142083443769540) (lf 139104127590573)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 132506252353681) (lf 2056403)) (node (node (lf 119309428007063) (lf 16107044918) (lf 119309428007063) (lf 119309428007063)) (lf 106115288703145) (lf 68725718556701) (lf 9445872510601273245884)) (node (node (lf 53328528793625) (lf 16108052592) (lf 53328528793625) (lf 53328528793625)) (lf 106115557105825) (lf 59930162520101) (lf 3522857))) (node (node (node (lf 40134925950983) (lf 3309947) (lf 40134925950983) (lf 40134925950983)) (lf 1925295) (lf 1053962173398220994) (lf 16040911023)) (node (node (lf 46731190509573) (lf 12080021539) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 12544200348022960848916) (lf 7852433461)) (node (node (lf 87421711769747) (lf 688195) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311901) (lf 52232641437727) (lf 8658067553)) (node (lf 123705863938193) (lf 1630403) (lf 9003074085041038983332) (lf 3522871))) (node (node (node (lf 110512261177481) (lf 117657408552976) (lf 110512261177481) (lf 110512261177481)) (lf 12684992653) (lf 6376005711) (lf 132507057660081)) (node (node (lf 47832447000599) (lf 11274977320) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 122609976533143) (lf 70376663973944)) (node (node (lf 85837127663781805736280084) (lf 13422461000) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971869) (lf 14966972575) (lf 141303419248833)) (node (lf 95119098552453) (lf 1630279) (lf 128108608659657) (lf 3342667)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 95668787273862) (lf 40136939708425) (lf 1941613)) (node (node (lf 113810124955783) (lf 15771828248) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 123709085573321) (lf 679987)) (node (node (lf 31337759285257) (lf 138550545711156) (lf 31337759285257) (lf 31337759285257)) (lf 3825655861) (lf 14967070875) (lf 114852675792889672658419804)) (node (node (lf 122606352326807) (lf 126458870415456) (lf 122606352326807) (lf 122606352326807)) (lf 96718788228421268019740704) (lf 123709622460577) (lf 3473689))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 8855504637150434525356)) (node (node (lf 14161191059) (lf 98966650126366) (lf 14161191059) (lf 14161191059)) (lf 132504104607917) (lf 8855446076609772716176) (lf 1728691)) (node (node (lf 119309428007061) (lf 109964048269376) (lf 119309428007061) (lf 119309428007061)) (lf 101716906541208) (lf 139103322218701) (lf 16846282943)) (node (lf 53330676293661) (lf 7121298999747529801888) (lf 13134604257418382180388) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 14027432133) (lf 70926084202605)) (node (node (lf 99516339626131) (lf 688163) (lf 99516339626131) (lf 99516339626131)) (lf 31339638579237) (lf 12544308438262509764628) (lf 138554908639412)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472891) (lf 123710025195679) (lf 8657969217)) (node (lf 123708011454617) (lf 55530505183301) (lf 13208400238163494748198) (lf 3178821))) (node (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 47830836371463) (lf 15771959336) (lf 47830836371463) (lf 47830836371463)) (lf 9002857885867424759972) (lf 9076770979996205891734) (lf 8590884920)) (node (node (lf 121506572230805) (lf 131954818023496) (lf 121506572230805) (lf 121506572230805)) (lf 9298023808194401632412) (lf 12987084341976450695248) (lf 3252619)) (node (lf 125905424130181) (lf 56630687883271) (lf 128108608430249) (lf 3473749)))) (node (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (lf 10920724719606218145828) (lf 1477224663142137864) (lf 110016824881924623630434348)) (node (node (lf 82209907429036952849055752) (lf 92369446043676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695639569) (lf 123709085556937) (lf 2007267)) (node (node (lf 10330428900450345582600) (lf 13422362678) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825655833) (lf 1810525) (lf 114852675792886373586534460)) (node (node (lf 8191210140627843104918) (lf 138553498501216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691421857) (lf 9445746397716005126304) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 1679555) (lf 62129856897103)) (node (node (lf 7748434236364146507923) (lf 109961766567966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 5704933395) (lf 958565)) (node (node (lf 7969714099905612644488) (lf 125357211287616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107355) (lf 1135030266232520908) (lf 1153058960071049438)) (node (lf 123705863954589) (lf 9445602264933327044768) (lf 130307766132933) (lf 3424565))) (node (node (node (lf 110511187370119) (lf 85771570872336) (lf 110511187370119) (lf 110511187370119)) (lf 90673421238059478307602444) (lf 14832738501) (lf 13577380161132323012656)) (node (node (lf 702645114753925252) (lf 1925155) (lf 702645114753925252) (lf 702645114753925252)) (lf 93091568025198314593337380) (lf 12618104422856248672278) (lf 974903)) (node (node (lf 981871590655615122) (lf 15435874371) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 15101321423) (lf 17249050849)) (node (lf 8265006124671624773776) (lf 97926090784102505085681668) (lf 131407143526599) (lf 3408201))) (node (node (node (lf 95117487743109) (lf 98966247473176) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 14027448463) (lf 958563)) (node (node (lf 118207768879251) (lf 105565196386356) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424645268) (lf 123709622509721) (lf 13946297033705294348346)) (node (node (lf 6936696433977169445004) (lf 15301640276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691405471) (lf 12987084341976316379168) (lf 3416479)) (node (lf 810742502202318980) (lf 127008023060679) (lf 132506789159081) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239a306c60d0dfd 0x3a37fc3290632 0xbfa4dbc05b00c2 0x137a17ac2f50d46) (w 0x1a3c26649b98976 0x1e0c42a87f70e2e 0x16dc40f88210f02 0x94a3c0c61907b2)) (q (w 0x3a4ddc381070a 0x168a4dec05f00ce 0x214c40e49bf8ece 0x138c34484dc9383) (w 0x1cbc34e872a89bb 0x1ba42b484f089c7 0x1cbe42d87fc8e57 0x1f342eb86950615))) (q (q (w 0x20143c18785105a 0xfd410484dd1006 0x216c3e344dd8dca 0x46c18487930f07) (w 0x21424e1c0cb059a 0x271e40789c590a6 0x17262e4869f0b9d 0x1cfa04cc2930131)) (q (w 0x5722e7c6a90d5e 0x1c924e4c173016a 0x12ec26849cb8e02 0x273e37484f4939b) (w 0x36c00749d18206 0x40400749d381aa 0x3e427049d581fa 0x276625d86e513af)))) (q (q (q (w 0x13ce27986a909f1 0x20da27cc55907f2 0x276e32d8717138a 0x26144c3862112fd) (w 0xccc19888e893bb 0xdfc1c1825293bf 0x27860e1814486ff 0x1ca24f1c5a70ba5)) (q (w 0x1fc24f2c7010ec2 0x133c4f3c7fd10b6 0x23124f4c4bb09b6 0x166a4f5c1d70386) (w 0x1c0439449ed8952 0xd8c36989e493df 0x27ce42d880c93e3 0x136c4fac9e709a5))) (q (q (w 0x1a624fbc4bb0d82 0x1672420c7891082 0xdb439449f98ece 0x94a4fdc75f0e02) (w 0x140c4b749fd8716 0x21243df49ff92fa 0x25cc28089888f7f 0x13fc28189709403)) (q (w 0x10040254a019402 0x20b441e88029407 0x281e34985b4940b 0x203c504c8530fe5) (w 0x283631085c49417 0x283e48c833511cd 0x27cc3fe4a119102 0x284e18b82e293e7))))) (q (q (q (q (w 0x13da40ac8171029 0x21243fa4a1587fe 0x13543cec79d0feb 0x157427a4a1782e2) (w 0x135c50585789433 0xcbc4414a1b8d82 0x24f250ec9df10fa 0x1c9a50fc9370a06)) (q (w 0x268c1294a218e02 0x13ca511c1ed03ea 0x1b744fb4a258802 0x289e2ad8a2493ef) (w 0x1352514c75f13dd 0x7b41294a2b8d82 0x28be35582f8945b 0x26ea518c2af04a5))) (q (q (w 0xaf41e04a339306 0x28de0dd819c946b 0x168a3e3c7c7060d 0xb345094a398952) (w 0xb9c34182dc9427 0xb9e31084e285bb 0x28ee35186b10e4d 0x23923c2c7850f3d)) (q (w 0x1e7e4ef88ff066a 0x1fb251ec6d3120d 0x91421d87b51016 0x18443248252947f) (w 0x1c9c339835706ce 0x290e16882f89483 0xee2522c9bb077d 0x10040074a47857a)))) (q (q (q (w 0x292e35f86f09493 0x293636983630e51 0x133e267868109ad 0x293e0e18387077d) (w 0x1ede122877d0f6d 0x294636f83170de1 0xee2529c3870345 0x29561b181ed1376)) (q (w 0x295e1b786d30e51 0xe5a52cc70504a5 0x15b44e8439786fa 0x29463618a5093a3) (w 0x296e45480d9120d 0x297647e833311cd 0x297e21a8457086d 0x1ef2530c26104a5))) (q (q (w 0x189c2714a6390a6 0x205c3e14a658a7a 0x29a61718a678ff2 0x29ae410883d0fed) (w 0x15fa536c5b509a6 0xc843784a6f9416 0x1a5c26a4a718d86 0x29bc26b4a7385ca)) (q (w 0x1fe640b87f894eb 0x29de48581d711fd 0x24e2524c3cf1491 0x24ea53cc97d03ae) (w 0x90253dc98903ae 0x72c49e4a7d857a 0x162c3944a7f839a 0x7340dd88c48b17)))))) (q (q (q (q (q (w 0x2a0e36086f09503 0x94a542c5531449 0x216c4134a8784ce 0x2a2e381851c9513) (w 0x166a546c6dd1505 0x1ed41224a8f8a6e 0x7142b185a08f6b 0x2a4e28a859c9523)) (q (w 0x113a54ac53b14ad 0x168c240850f08be 0x55428e4a978b42 0x209c2e94a99898e) (w 0x1d5c44c4a9b8f12 0xabc0f68240953b 0x2a8615e83be953f 0x294e0e4856314a5))) (q (q (w 0x2a8e08280ff001d 0x1ef4184877f0f91 0x1b0c5098317059a 0x3640a34aa58dbe) (w 0x27544604aa78396 0xaf411f49d592a2 0xda41e04aa98bfe 0x1efc42a4aab8396)) (q (w 0x2ab60da857c8f7f 0x1ae2557c6850e31 0x21243f0470b8e16 0x2ac620e88119022) (w 0x2172559c7010e7d 0x211c3ba4ab580aa 0x2ae600087b3156f 0x17142e5826d0c71)))) (q (q (q (w 0xd6c1b682529577 0x455b87ea957b 0x271c38c4ab78876 0xbea55fc57f138f) (w 0x214c3ef4a2d945a 0x2b0e20c8ac18fe6 0x1712562c2cf04a5 0xb341834ac78c5a)) (q (w 0xd741b882529593 0xdc63be877a86bb 0x16c23bdc2d1017d 0x2074266877d8d26) (w 0x2012565c77f0fe6 0x2b3e3e68acd902e 0x87a06bc0d71485 0x1c0c35c4a4383ce))) (q (q (w 0x149c06884d095a3 0x79c2da4ad38d9e 0x24fc1ec893695ab 0x249c30c892e95af) (w 0x2b6e247857e95b3 0x19cc23c862b089d 0x15ea56ec3cf0cee 0x99c33849c7938e)) (q (w 0x19c431d8adf8cee 0x2b8e384825295c3 0x1f92572cacf0615 0x1e1c3cd47e5902e) (w 0x2b9e1ec84cc8f37 0x15fa574c0c71141 0x1fd442a4aeb891a 0x1ddc3ba80008feb))))) (q (q (q (q (w 0x1dde3c487c68eeb 0x19cc33b845b0c75 0x1f1e261870a8f13 0x2bb648283d91219) (w 0x2bbe49383d9123d 0x1eba578c02b07d5 0x1e1c3e747af8f0e 0x2bce168800e8f9f)) (q (w 0x107257ac21104a5 0x1e1c3e24af7891e 0x2ae655c82448f8b 0x172a408c8110afd) (w 0x1ecc1224af987aa 0x1c5c3fa84d08f67 0x2bee36386850d12 0x94a3f5c7eb0875))) (q (q (w 0xd641294afd86a6 0xd04516436b86d6 0x1c621a0c6150d62 0x1fcc42884cd0d1e) (w 0x20f441d477f8efe 0x1062409c8131077 0x214c3ca485187b2 0x27043ef47bd8f7a)) (q (w 0x2bfe3f28418945b 0x1f4c3308787107d 0x2c0613482f88f0f 0x2c0e36780cb05c5) (w 0x1e5c3f1c83d0fc5 0x2ba60658ae8960b 0x21aa583cb05023d 0x171a584c48f092a)))) (q (q (q (w 0x28243ca4b0b8c5e 0x1dcc3b88000961b 0x1dce41e87ac8ee3 0x13823d6c5270af5) (w 0x1f145814ae595ca 0x2b8e30a8ae29607 0x1d02587cb0d09a1 0x1a2c1824b118e02)) (q (w 0x149c4514305861a 0x2c4e07688b8861b 0x1ea258ac3890e91 0x1b945724b1790b6) (w 0x2c563848b1495cb 0x138258cc071028d 0x2b3c2704b1b81d2 0x2bf2187c6e5061e))) (q (q (w 0x9a41bb4acf86be 0xdd4124837a84d3 0xdee34385b086eb 0x19ca57ec85b1035) (w 0x27258ec67708b6 0x984100428b8516 0xeec1548ace963f 0x31c4514b21877e)) (q (w 0xeec31789ba9647 0x2c9638083630e4e 0xeec1e082b51375 0x1ac413082f6964f) (w 0x1342594c2670e4e 0x53451f4b2b8a5e 0x12a4301414b8296 0x180e27e8431086a))))))) (q (q (q (q (q (q (w 0xb1a596c64f04a5 0xefc1dd828704c6 0x2b06560841e965f 0x2cc6261855309e1) (w 0x2cce1e0826105e9 0x2cd64dc89e709a1 0x21ae02b805110d5 0x2cde1b189b3159d)) (q (w 0x2ce61aa836504a5 0x59259dc5630e85 0x9940bf81850a66 0x46259ec1d10782) (w 0x1b2c2694b0f961e 0x2d0649f8ad7167f 0x2d0e2ec8a0509c1 0x924167820105ed))) (q (q (w 0x2d1e0e883c0968b 0x46620e8b050231 0x20ac32e88491071 0x279c270441d8baa) (w 0x12ec37083f5139a 0x51c00e82fa8cbb 0xaac1df482b81b6 0x205c41785d6939b)) (q (w 0x29ca402c8050d2a 0x29ce06883510a5e 0x1b842708805061d 0x14dc24f85a2861f) (w 0x2c163fa871c900b 0x212440f4b4989aa 0x2d2e53585b0903f 0x20b25a6c6170e4d)))) (q (q (q (w 0x15642d0482d907a 0x2c5c4134b4f8936 0x22e045814a904f 0x29ca58bc3ef0bd5) (w 0x16da539c7f70f82 0x1fc440d84cd0e26 0x208641e882096a3 0x20f60a2801b0281)) (q (w 0xbec17c833d04d1 0x2d4e06c82f484d3 0x5140a080d5136d 0x87420f4b5583aa) (w 0x212440e87e10b6e 0x198441b883910a6 0x2b3c15a83c0843b 0x76459083851376))) (q (q (w 0x1ac45a685b68fc3 0x207617f82f903c6 0x164431b82670781 0x20e6393872908ca) (w 0x1db4394853b01bd 0xd2a5a6c0030012 0x7417a4b5782a2 0x156c2784b598036)) (q (w 0x2d762f0874896b7 0x2d7e196831d1101 0x24b25b0c7670775 0x1d9c1df4b63863a) (w 0x1af4360898696cb 0xa24022821696cf 0x2dae15b89ba96d3 0x24b4376874d125e))))) (q (q (q (q (w 0x20e25b6c6dd0d82 0x26ec5928701056e 0x18843934b6f8782 0x2dce39389b296e3) (w 0x1ff25bac31d1245 0xf6427085b515fa 0xf0257ec5a707ea 0x1d9c4dd835f16da)) (q (w 0x2dde49081d716db 0x24c43b6836316dd 0x2a525b7c1d716ee 0xa0c5304b778eda) (w 0xc4418e8b6e94c3 0xf0413082fe96df 0xb3c5304b7986be 0xbfe1e082f905fe))) (q (q (w 0x2d8204ac0950345 0x1bb25b0c1d7159e 0x2df61dd8b7b8e96 0x24c25b2c1d716c9) (w 0x1d341dd8b7f86c6 0xaac49786ed0e96 0x24843608b6516c2 0xc4418e86dd16de)) (q (w 0x13fc5ba8b6303ae 0x2dbe36e86ec96c3 0x1884163849d0145 0x8042278089007e) (w 0xa0c133812313a6 0xbfc17b85370a62 0x1ca439383c10776 0x75c3b6836316ee)))) (q (q (q (w 0xf0413089ba807f 0x26ea5bac6ab05ee 0x1d9c5ba4b7786be 0x2dba5bac1d716ee) (w 0xaac5bbc92f0e9a 0x1d9c1dd83bf159e 0x248c01f893116ea 0x1b0448e821b1546)) (q (w 0x75c355882b0d4a 0x18845aa82c696eb 0xd1c5a2803f0e4e 0xa0c5948253059e) (w 0xeec17f83c101b6 0x75c48e893106c6 0x2d84188821b063a 0xc74498403f96c6))) (q (q (w 0xfe01f876d16ab 0x2bce17c8b5915e5 0xd8406c8aa70072 0x13343fa87169703) (w 0x17ac35687409707 0x117c2a24b858dce 0x16842d184310a1e 0x1ad417b4b878952)) (q (w 0x2c7c17a4b898d3e 0x1a7c35a82fa963f 0x1d1c14383be9717 0x2e36374855b1376) (w 0x2c7a5c7c2870e81 0x151258fc3c116b2 0x19b42d085a30a1e 0x116c2d14b918c46)))))) (q (q (q (q (q (w 0x172c5c8863908ca 0x7400f8b8b0b9a 0x12a433b4b918daa 0x11a40444b938bf2) (w 0x1d425780a70cea 0xefc14782911726 0xdc40004b958556 0x5c403d814a86e3)) (q (w 0x17920a5c1a902de 0xa4433a4b978dce 0x13ca5ccc2ab077e 0x1bac2f34b9b8ab6) (w 0x107a5cec5a90bda 0x2e1c48f8aef00aa 0x1c34376874d125e 0x2db43a14b878d7a))) (q (q (w 0x21945c386d516ea 0x11642a287e10e0e 0x15242d0859d091a 0x214c3ef87ff1372) (w 0x1b7425d8b2b0fe6 0x274c55180471246 0x228c06080db1242 0x514553814701d2)) (q (w 0x247435e870d03ae 0xd7c5c68ace8fc3 0x24740eb8aa316b2 0x2e1e3a686ec96eb) (w 0x26ec1df82ab125e 0x2c7c35e835f159e 0x5045ba89230dba 0x2dac1e04b1f83ae)))) (q (q (q (w 0x11945cc8acf0776 0x168c497850f0a8a 0x107c24684930b42 0x135c3f988530fbe) (w 0x14bc48f8aef10ca 0x35445189bd136e 0x75c58f80c101b2 0x13448e86bd0e1a)) (q (w 0x135e3f0821b1242 0x2b3c4918b9516ed 0x2e045c88af31546 0x86c0a08b790072) (w 0x247435e870d03ae 0x135e26b86d50fc2 0xeec1df82ab159d 0x1bb43a6892f16da))) (q (q (w 0xf45cd89230dba 0x135c49089d30246 0x247435e81d70fc2 0x1d041438b6489af) (w 0x24840eb8acf16da 0x8723f0c4ff1246 0x2b64432874d0926 0x26ec15b82b5125e)) (q (w 0x2bbc3f083bb0782 0x1a6c34e86d5124e 0x140c5b08921123e 0x1d9c18e86bd09ae) (w 0x8765b181d70622 0x87401f86d316a9 0xf0426b8b7e807f 0x87614b876703ae))))) (q (q (q (q (w 0xd7c26bcb7b0781 0x248c36086dd1376 0x87427f8b651242 0xfc14b831d16c6) (w 0xbea01fc31103ae 0x62a10ec6d503fa 0x1e8c26984cd02d2 0x200442d88490fe2)) (q (w 0x12ec1ec84df0ffa 0x169c2ea47a38d96 0x1fce36086ec8fc3 0x273a3fecb0105f5) (w 0x1b743f948018ab6 0xca418e89189093 0x1f4e3ea87d290b7 0x175a01fc03f10b5))) (q (q (w 0x1b841fa89b78b4e 0x217414f8898937b 0xfe01f8b5e93a7 0x432551cae30e81) (w 0x37a086c10f0012 0x2caa087c0090006 0x2b8a579c6bd0976 0x1d344244b01850e)) (q (w 0xd9c1ab8252963f 0x1b3c0688b2a96bf 0x91c126837896c3 0x2d962d485e286f3) (w 0x1e9259ac4bb1669 0xc7447e47a58faa 0xfe01f8b6b864a 0x2db6192832d10fd)))) (q (q (q (w 0xd3e498834f1145 0x1d1c3a1864915c5 0x2dde1be874296eb 0x2de63a887571369) (w 0x190458a89fd16e9 0x3e449849fd8dce 0xadc1e04b159196 0x1ab42e64b7f86be)) (q (w 0x1d0a5c6c7251703 0x2e4657182530712 0xbfc358860f0e4d 0xbfe1b183bb05f2) (w 0x1d163a286a50e8d 0x1d1e5948a590e51 0x2e564bc83d9134d 0x2625ccc2d10221))) (q (q (w 0x10414540998912 0x10461e784108517 0x103a329c6110ca5 0xf4c2d5440f879e) (w 0x10361e7840c8b57 0xfb2264c3d10991 0xf341f443ed879a 0xfae1e683ea87d3)) (q (w 0x18da27cc4fd09f1 0x183c31c46378c1e 0x18d630786348c73 0x2bc231dc60f0c75) (w 0x181c30f4af1879a 0x7860f081ea8c3f 0x284a0f5c3c507bd 0x1b4c4fd43df8d86)))))))) (q (q (q (q (q (q (q (w 0x284e27e8a2693f7 0x2a7a513c331154d 0x1b445854a9f865e 0x2c2e3668ad4954f) (w 0x2caa5c6c6d11719 0x1b1c5394b2b8d8e 0x2ca61b68b2894e7 0x2b7254bc3cd152d)) (q (w 0x1a741a04add8496 0x1e0636287808683 0x2d0a4e1c3151385 0x92459e4b438dc2) (w 0x2c963688b24967b 0x20e25a8c6cb16a1 0x1b4c40e48398eda 0x2bf63708afc903b))) (q (q (w 0x2c2000c7790001 0x1ec412240b18f1e 0x97e3dc825e848b 0x10ea3bcc7e70875) (w 0x1fb421d478f8fd2 0x10ee3f7843a8f63 0x1a623dcc8430d31 0x213c3064699908a)) (q (w 0x97e429825e8c1b 0x1e623dcc8530f71 0x1f543d04799902e 0x1e363ea878c8f43) (w 0x912058c7d50161 0x212c3bc42459096 0x1e3e426878e8ef3 0x1f623d3c8470f4d)))) (q (q (q (w 0x202c3ed47d5908e 0x640580008fb3 0x3a3d8c80b0f61 0x111400747db92ca) (w 0xf461e8800e888b 0x3a1e6c3cd001d 0xf0c00747e791aa 0xf3e1e7800e8787)) (q (w 0x3a1e9c3d3001d 0x112c007443f887e 0x1fa6476800e8897 0x3a3f6c95d001d) (w 0x254400747ef929a 0x205e49a800e9017 0x3a421c96d001d 0x2554007484592d2))) (q (q (w 0x212e48e800e908f 0x3a426c961001d 0x2564007484f910e 0x3e481800e90a7) (w 0x113a006c00d089d 0x2c2274007800e 0x113e3698b288017 0x2cf2443c32f14a9)) (q (w 0x1d8459248d586ca 0x12a41f2843891db 0x18941bb49038bf2 0xbd417d85c7059e) (w 0x17ec0fa86d51716 0x188c2518670923b 0x15542af800a926b 0x18dc1388728929b))))) (q (q (q (q (w 0xb2614182c892a3 0x1c243fe837705f1 0xb4417d49558d62 0xc84379495983ea) (w 0x12a42ff843692bb 0x1b0435f897e92c3 0x95c2298a3e92cb 0x25a62d985b50c0e)) (q (w 0x25b618c832111f9 0x28fe2fa86410ce5 0x2acc3a182910719 0xc8448b4a558e02) (w 0x2c9637686f30ea2 0x26e2594c7570ddd 0x1a744aa4b3d8dba 0x25464a8872492ab))) (q (q (w 0x2e7e35e86bf134d 0x2e862af849b0b35 0x2e8e35f86c31219 0x1b2c1ee8079142d) (w 0x62c045818c942f 0x1bc2045c18d011a 0x844571408d8ea2 0x28fc3a085e50c4a)) (q (w 0x17ec2d486e70c82 0x1d141318b00831b 0xe1c1df83bb0e86 0xefa580c6e90ada) (w 0x9c17b4ba5870a 0x2d165a282cf004f 0xeec227828304a6 0x7aa5d3c2ff0782)))) (q (q (q (w 0x12f455b47d78fae 0x31c2674ab7897e 0x2c1e583841e9753 0x47c586cb0d099d) (w 0x2046408841e9757 0x2eb6232826d0c6d 0x1aac393872905ee 0x152427d4baf8d4a)) (q (w 0x1ca41338a589763 0x82c55c4a5989c6 0x1c043a14207840e 0xd8c3698ba68417) (w 0xb3c5a282f8974f 0xad41548252968b 0x2ece35784f68553 0xfb25dac2090fc1))) (q (q (w 0x2d5a5dbc02908be 0x185c5104b57859e 0x2eee374820a9773 0xf2c4ad8bb90b61) (w 0xe1c45c4bb9878a 0x2efe2328636977b 0x134434b86890611 0x1e543c98a090f06)) (q (w 0x1ca25e0c0eb0236 0xe1c5dd4bc38e0a 0x4725e2c7610ada 0x19ec37b4bc781d6) (w 0x8242eb46f58dea 0x2f2623287288def 0x205a5e5c3f90e55 0x2f36003800b001a)))))) (q (q (q (q (q (w 0xef25e7c7610415 0x1d5437a4bd1870e 0x28960848a2497a7 0x256c4b586190b61) (w 0x1d225eac3c50796 0xf142664bd78dd2 0x1d845104bd98792 0x18a44dd8bba97b7)) (q (w 0x187a5eec76b17b6 0x1de630387791066 0x2f425efc4070015 0x95c30f4bd18eca) (w 0x2f863ae8ab28c3f 0x2f764968bdd125d 0x2af25f1c75d1775 0x2b2a5f2c611051a))) (q (q (w 0x2f425f3c61b07b6 0xd42eb4bd1837a 0x9f413c87e097d3 0x2fae36d86f284fb) (w 0x2faa5f6c6df0de5 0xf6c55b4bef8d7e 0x2fc65ec84d1099e 0xbd25f9c6bf0de5)) (q (w 0x1afc5f64bf5966e 0xd8c1b088b497ef 0xce0198be897f3 0x22e25f4c6890de5) (w 0x1d3c4c34bfb8ada 0x2ffe320867697fb 0x2ee2600c5a70b61 0x25ac49986d306c6)))) (q (q (q (w 0x1b4c1b18a209773 0x2c006884a9807 0x143c2328569000e 0xd8c4f28a2117ba) (w 0x24c448c892d0da6 0x1d2c3ac874f17da 0x2f7635f8bd30dea 0x181c30f87b71069)) (q (w 0x26c44f889428f6f 0x1d743b08946906b 0x26d43b28948980b 0x11542d84c07980a) (w 0x3026320874488ab 0x17cc605c3ff0bc5 0x1b6c4db4c0d8c82 0x303e3ac86f4936f))) (q (q (w 0x1bd2608c02b0799 0x18a41004c138e9e 0x305e00b8220982b 0x1c006800b0fd9) (w 0x82c24385651833 0x189c31489bb1622 0x1b4c1b186e91442 0x268c3a5874f134e)) (q (w 0x2694607893f0dea 0x17a25eecbd317ba 0x1bd260dc6e90c82 0x25145e64c1d8e96) (w 0x1d643a78948979b 0x181c30585b0983f 0x182e3238ab28c0f 0x2882610c50f0a81))))) (q (q (q (q (w 0x1b4c1b68c238c52 0x1b4c3ae89ee984b 0x309e00683ce93df 0x3092614c6df1769) (w 0x303c49d4c2b8eba 0x2c4234c2d97ba 0x211e4c7800d000e 0x2dd4617c6d90de5)) (q (w 0x1d9461289bb0d7e 0x30bc3a04c31931e 0x30c428788470c8e 0x30945ed89bb08ca) (w 0x1b4c1b189f10e02 0x26443b28c131326 0x30b44c586bf131e 0x178a5eecbdd17a6))) (q (q (w 0xffc32084fb0d66 0x1ab43a44c138be6 0x306c60985e316d2 0x304e1ff86eb0c82) (w 0x1332558cab10afd 0x26ec5ba4c1b897a 0x1f8c20f4c2d8eca 0x26ec5514c318f2e)) (q (w 0x2a8e3b282b70556 0x175a609c5f31825 0x1b8c2d38bb508ea 0x1c1439344758412) (w 0x2acc1488b90976b 0x1c9a619cc251776 0x30d61298abd0c52 0x30de27880470215)))) (q (q (q (w 0x178a61cc00b1821 0x20c261dc73f0d5a 0xc1e1838c3d8f9e 0x1ea25bac38b16e9) (w 0x15b445e47778eee 0x31060638bc0987f 0x310e15b82ab04a5 0x311630886150e7d)) (q (w 0xbea612cc251375 0x5ec06f4c478d62 0x5ee62183b881bf 0x15e2624c5251261) (w 0x18645654c4b901e 0x16c2565c6cb0a4a 0x10046134c4d9382 0x1b8c37b4c2787f2))) (q (q (w 0x3400588448def 0x204c2be4c4f935e 0xfb421a457d8cc2 0xa3410b4c5194be) (w 0x133a629c5e70bc6 0x184c2d54c559416 0x10dc00f842e8b57 0x15ec50584d098af)) (q (w 0x9e01382f89417 0x2acc62cc2910ca5 0x30dc4e74c5b9776 0x317e26283d098bb) (w 0x1d02570c64715c1 0xe2c3a04c618c92 0x3ac4614c638c92 0x5ee5a2817a98cb))))))) (q (q (q (q (q (q (w 0x1c9c0138c1505ed 0x1e0260ac6a50d56 0x186c2d847818a4a 0x253a1ebc6c507ae) (w 0x11b42e9461b97b2 0x10644a5446d88e2 0x22a2238c3c7078a 0x13c2633c5250a52)) (q (w 0x96c0f04c698aca 0x96e3748c0c83c3 0x1bb259ac6c11669 0x1a243764c0d8db6) (w 0x31b634286ec98d7 0x120c2074c6f938e 0x11042a145db8bb6 0x36417c45478a8e))) (q (q (w 0x31ce24b85a098e3 0x5f40444c758ac2 0x2a4132802108ce 0x120420840218146) (w 0x28e18b88e68113 0xd1c393417d91ca 0x113c16382530c42 0x23dc1b183c10506)) (q (w 0x36c0a342658da2 0xd7c5994c7780ce 0xbfa599c7671376 0x31ee3b68c798da6) (w 0x31f64e28c6d0e31 0x23a22c5c5830b15 0x32060eb8c7f8dfe 0x1d2641c6210e49)))) (q (q (q (w 0x5040a280e50012 0x12740104c85907a 0x994005805b0122 0x35406d83bb0fd2) (w 0x23dc63d8363174e 0x8629b85310eda 0xc44010831711c9 0xa0c3a3402191ce)) (q (w 0x1b4c1b183bb0782 0x23dc010831711ca 0x31fc3b688e70622 0x216455740219902) (w 0x1334048c7f90dda 0x1a343498b4884cb 0x2abe3fc84d48fd3 0x16c43478b499046))) (q (q (w 0x31fe36287e90e3a 0xdee40f837b0dd9 0x1b1c40fc6df0dd9 0x1d34473802111f6) (w 0x23e4477802111f6 0x1b9c3208aa2990f 0x5f6567817c9547 0x320462183810776)) (q (w 0x23a415583110ede 0x5f2644c8f70dfe 0x32241df83c1070a 0x1dbc640831111ee) (w 0x5f637f88e9190e 0x2862640c3d90835 0x172250cc4ff0206 0x188c33c4c878c2e))))) (q (q (q (q (w 0x15ec4f984de9913 0xee43338bda89bf 0x27ce588864916be 0xf42645c7611621) (w 0x204c2bf4c8d80be 0x1b0460648138cbe 0x2f6c310817a991f 0x23e43698363184a)) (q (w 0x1d2c3a7875511f6 0x26ec1dd4c9191ee 0x207c4734c9396fe 0x27146368716992b) (w 0x3e459e4c97901e 0x23bc3608c949933 0x1bfc47488f31922 0x5f418880a311ca))) (q (q (w 0x305660a8bae8147 0x32460a08039028d 0x271e4e3868f09bd 0x207a64acb8b0b95) (w 0x7ec2e34c9b8eaa 0x1af43764c9d8c4a 0x31be35e8c6e993f 0x2b9a650c3870775)) (q (w 0x30944f94ae78d96 0x2ea61ec8ba893e7 0x325a651c31f11cd 0x1faa652c6190d8a) (w 0x28142eb47a78f4e 0x2bae5758432940b 0x45e408811714e9 0x21f2408c9f111f5)))) (q (q (q (w 0x19e2651c0a31946 0xf642674ca78952 0x32ae2d385b29953 0x13f4656c4a90b41) (w 0x32c607784e0995f 0x1b74659c31f0de1 0x32de19386f0996b 0xcbc51a4cb98d82)) (q (w 0xeec1a28a60946b 0x6b45e34cbb8782 0x54443488bd00a2 0x1464b18c430582) (w 0x2f62160cb0d0235 0x46a586c5250d8e 0xf1c6584bc7818a 0x2f6265ec6e50792))) (q (q (w 0xb8265fc6c70a5e 0x3445698cc194ce 0x19243a24cc38d86 0x331e4b38385198b) (w 0xa4c0d14cc98eaa 0x330c4a74ccb8e8a 0xf241a68369114e 0x14544f28317059a)) (q (w 0x7f431b4ccd92d6 0xbd4168826d0786 0x36c1e14ccf85f2 0x1dac66780d519a3) (w 0xcc41b187290e5a 0x146c2208ccd1202 0x30b2666c96b0a2a 0x138c4b38ccf8c52)))))) (q (q (q (q (q (w 0x1bc41a6874b0eaa 0x134c3fd87c505c2 0x334e1e283c912c6 0x258c1298cc90de1) (w 0x6141e180810ec2 0x72c0aa815706d2 0x334c06080d1114e 0x253c48082cd062e)) (q (w 0x333434d86bb0da6 0x1b7c28a851712d6 0x334e35e86f0999b 0x1af440f4cd58e9e) (w 0x33366668cd78e9e 0xf0c05a80b90281 0x1bc266cc33118ee 0x12bc3294cdb8dbe))) (q (q (w 0x1d1437382930132 0x22f452983871676 0x1cbc27089d901d2 0x33763a583c9078e) (w 0x123466e87dd0831 0x252c528874b0b3e 0x13fc2818953129e 0x111c1e283c713f2)) (q (w 0x255c0eb86df0a36 0x246c28b8515199a 0xf141e3841899bb 0x25ac65f88a699bf) (w 0x30445e8c7b02a6 0x282439784d313b2 0x1b0466f87df0fba 0x140c4a9894f1296)))) (q (q (q (w 0x167c2ce848d09fe 0x145c1e283c9078e 0x32fe19881d70a2a 0x255c66e89010ece) (w 0x94a666c91b199a 0x25ac040874d198e 0x295c0e883c3030a 0x229c0aa815706c2)) (q (w 0x1bc406080c70e96 0xf244b187f109a6 0x145428b851b078a 0x1ba46164cc78d82) (w 0x1d340c289670102 0x7441e1896b01ba 0x258c0aa836114ae 0x1d2c28a85170a36))) (q (q (w 0x22f40d38bc08103 0x1ba43a1837d070e 0x1d2c360831f0a5e 0x29344b540dd818e) (w 0x1d2c04088a701ba 0x254c28a85170a36 0xc7c663872f197a 0x1b7c36086f10dbe)) (q (w 0x166a040c94f063e 0x2fb20aac4a909fa 0x33763618cc7863e 0x22140408ce19202) (w 0x253a040c91b199a 0x246c36f8ce39972 0x3352672cccd110a 0x339e18f8cd58dbe))))) (q (q (q (q (w 0x339c674c9f112d5 0x246c28a8ce51202 0x3334442808112ae 0x138c34d8cce999b) (w 0x25ac4b38b5f0e52 0x1d2c3a787551992 0x258c0408957199a 0x20628a85170a36)) (q (w 0x1b7c664ca83129d 0x1c92666c7590632 0x1d646644ccf8eba 0x1afc18c8bec99cb) (w 0x339e392862112b6 0x33ae28a851b0ed2 0x336a676c6c1129d 0x259c3ab8cef8632))) (q (q (w 0x25ac666895719d6 0x1b7c5944ccd99da 0x24cc36f895c99d7 0x33c636989011236) (w 0x246c4b58ccd0d76 0x246a666c0811266 0x33343a886bd19de 0x33ba040c0811266)) (q (w 0x275a666c7510d7a 0x178a4ebc3c9078e 0xfee373864d07f6 0xbd2679c5b512b5) (w 0x1cfa67ac33303ea 0x1bd267bc6e70c82 0x33ee3ac8cf98632 0x33f60e681c502bd)))) (q (q (q (w 0x302a67fc74b0de1 0x13420d4d018dd6 0x24cc18c8a8c9a07 0x341e36086f29a0b) (w 0x342e36f8d09929e 0x343e4998d0d8632 0x8942f24d119236 0x34562af87449a27)) (q (w 0x279c5ec4d178c8e 0x346636086df13ae 0x346e00680070785 0x299e1708a671455) (w 0x68a68ec3e50861 0x49409b85a108fe 0x1db400383bb0ac2 0xb841a8896b0a6e))) (q (q (w 0x1f1448082cd062e 0x1fec06d833f068a 0xf0c0af8163114e 0x30405a81771456) (w 0x147c1e283c912c6 0x1bca092c1d70d82 0x5de36f8137862e 0x163c0a345618d82)) (q (w 0x240419883bb16b2 0x58c19f83450ac2 0x163c65d4a2b83ae 0xcc45ac82f5144e) (w 0x341a2c7c17903ae 0x28ac2c78901062e 0x49436f89630786 0x28ae3608bec8b1f))))))))) (q (q (q (q (q (q (q (q (w 0x2562685c3171a15 0x1f8c20d49598daa 0x140c5ec894b0fee 0xcc409e8141009a) (w 0x163c05c8d0b1202 0xf141e381d7024a 0x4964a786c10a3e 0x21a40e98d030279)) (q (w 0xf141e38cdf0922 0x1d8417f458f8662 0x70c0a785430da6 0x253c28f8d19117a) (w 0xbe217fc331016a 0x150c0b086d306ae 0x140466c81cb0386 0x163c4a582ff12a6))) (q (q (w 0x2f643fb87e30662 0x1b0428f812512ae 0x2f405c80b5129e 0x49609b8900817b) (w 0x253c36086df017a 0xcfc1b08162817b 0x78c0fe8cf285ff 0x36c19882ff05ea)) (q (w 0x2f41e18d0b1202 0x1b045ec87f71042 0x147c1e583c5129e 0x72c0e1815e817b) (w 0xf2c1e28ad48a87 0x20405e458f8d86 0x2aaa040cd111236 0x2f64b388a7057a)))) (q (q (q (w 0x50a56ac2bd149d 0x1bac50a4cd980e2 0x1d5405e896a942b 0xcd43a58b0d0a4e) (w 0x2c365f6891a817b 0x334266fc74f19d1 0x2ccc1df4cd1816a 0x25ac3a68967057a)) (q (w 0x337c4ab81d718f6 0xbd2674c9630e96 0x33a440f4cbb9976 0x28c18b890119a2) (w 0x246c5868311063a 0x20667680811a22 0x2c360fa832f05e9 0x331a668c6211441))) (q (q (w 0x33ce4428ce999da 0x2212040c91b0102 0xcfc0b04d03998e 0x33a6674891a9a17) (w 0x1b4438083670e4d 0xc7c66d4d118c5e 0x338e67189009a3f 0x253a690c6bf19b5)) (q (w 0xc7c5154d2389a6 0x349e1b78a289a4b 0x318a694c6c11a3d 0x1f144124d2b8e02) (w 0x13d424084f69a5b 0xf041418a869a5f 0x1382543c9630776 0x34c61e483c70dca))))) (q (q (q (q (w 0x7060e0806b0279 0xf2436780d114cd 0x2aa533c527078a 0x1d4c56d4d33857e) (w 0x34d631e85d295b7 0xd261a483450e85 0x130c3a1838702c9 0x13d269bc3490d5e)) (q (w 0x13ca69cc4f1008e 0x2c0848d3b880e 0x2429d853702be 0x34fe02284f69a7b) (w 0xf2436780cb09a5 0x128c0054d41878a 0x16742d1851708f6 0x33f408081a29a87))) (q (q (w 0x31643a14d458012 0x147c30d4d478e7e 0x24cc3b0896a8c37 0x1bd437683190d7a) (w 0x352648d874b0dbe 0x258c1bf809504a5 0x1c1428d8162812b 0x353618886f09a97)) (q (w 0x207a6a7c37f076d 0x1b4c4f94d518d82 0x258c18883171202 0xda4173895a9aa7) (w 0x23ac45389010b1e 0x147c05e852719be 0x1b0450489c117b2 0x1d3c4b5875512ce)))) (q (q (q (w 0x25ac6a986f2817b 0x35443aa874f12ce 0x253c37486df0d82 0x24cc18c8ce48b1f) (w 0x352448d86df0b1e 0x2f663608cee8b1f 0xd8c37883171201 0x1b0436f8bd91266)) (q (w 0xb3418b8cc297b3 0xd8c1b48901114e 0xd345ec87591266 0x15246164bd98792) (w 0x27943ff869b09b6 0x24cc4b380bd0c52 0x258c1e387590eaa 0x240205ec4e30792))) (q (q (w 0x1b04378831713e2 0x2f468286df017a 0x328205ec6df17b2 0xc4418c89330a86) (w 0x58a5ecc6df0de6 0x22f45ec833f02f2 0x2f428f85151a32 0x207a05ec6c10012)) (q (w 0x2f44b58bd98e9e 0x163c4a786c112a6 0x2f66a4891b0102 0x33ca2c7c6d319c5) (w 0x32f205ec91b017a 0xf141e480c713ea 0x320e3688c8293eb 0x1674246850308e1)))))) (q (q (q (q (q (w 0x32860eb876d0b3e 0x2c1a280971a89 0x328428a853702c6 0x1cbc3f189d7117a) (w 0x27dc3f887f70a92 0xf244b183c709a6 0x221400486df078a 0x27de45386c113ea)) (q (w 0x24041b183311975 0x75c4fb80c101a2 0x27d444289630eda 0x1bca4fbc8a70d82) (w 0x27dc4998ca18632 0x1b7c040894f0d82 0x27de05e89571236 0x32f61c786c119e1))) (q (q (w 0x339a661c6c119b5 0x330c3ab89670e02 0x255c4fb853b197a 0x1d7c48d8319017a) (w 0xeea65ec0bd12ae 0x1bca543ca87068a 0x138c5438cc38622 0x32f4499876d06d2)) (q (w 0x14ec48d86df0d82 0x2f44ab89f7039a 0x35044a74a87929e 0x28243808a951202) (w 0xf1c1e48cb10ffe 0x2a1c442875f0dbe 0x2f44ab891b13ee 0x13ec22d8bde93ef)))) (q (q (q (w 0x5942ae81090b3e 0x1a9435787050a36 0x2a546704a878012 0xda42718a8717bf) (w 0x22144b1853b03a2 0x15740af4a878eda 0x19bc31b4cbd8a2e 0x1ca41de845b0da2)) (q (w 0xcfc1a2859f09c6 0x57c0b181c90492 0x338266fcd4b0eda 0xd9c670c7290da6) (w 0x4240e4815b012a 0xcfc67040958eda 0x1db466f809502ba 0x2560048cbd1a96))) (q (q (w 0x4241a280970345 0x14dc0af81630016 0x337e28a8d3d0b22 0x258c5438cbd012a) (w 0x337a04ac8850012 0x2eea543c009197a 0x163c5144cdf8e96 0x32f419f834519be)) (q (w 0x22144b18a870012 0x14644004a878dbe 0x24043748c3299bf 0x1d2c3ab8cdd12ce) (w 0x32f4543815d1992 0xc7c36f800912c6 0x25604a8933110a 0x2a1e3a5870117bd))))) (q (q (q (q (w 0x163c65c8d271201 0x221436f894f150e 0x27dc4a980950a76 0x2f44ab891b0102) (w 0x34f43af859c812b 0x13fc004896319fa 0x1db40eb859c8b1f 0x156c66f858e950f)) (q (w 0x254c04a84ff020a 0x2f44ab808113ee 0x163e35e8cda812b 0x28924fbcccd12d5) (w 0x12342384bdf8aba 0x246c04a89f688e3 0x32e616682e093ef 0x23ac666c31d0de5))) (q (q (w 0x337636f805d19b7 0x3a40828d3112a5 0x338636f8ccc99bf 0x1af43794ce38d7a) (w 0xeec65f82fe99cb 0xc5c48083870ece 0x1cbc4eb88bd19ca 0xf141e484d30fe2)) (q (w 0xcd40eb86df0012 0x254c35e8ce311d6 0x2ce24ebc94f09fe 0x26ec1dd83bf0546) (w 0x14bc3b388a711aa 0x4f408088bd1a32 0x254c4a789d70182 0x75c004896309fe)))) (q (q (q (w 0x337467188eb066a 0x282469148d58d7a 0x51c66f80c10ffe 0x23ac19a88d5028a) (w 0xf141e48cdd19c6 0x2a4a46ac1d70d7a 0xcc407249d78a2e 0x22f2549c145027e)) (q (w 0x254c1608109034e 0xf144fa852f018e 0xb06074831f0d7a 0x253a4f6c9ed12cd) (w 0x24cc46a88850582 0x255c04a896b13ee 0x229c48d8081017a 0x1d2c3a689ec8583))) (q (q (w 0x14545428953196a 0x253a4f6c6bd0a2e 0x32fe35e89f593ea 0x32fc4a98cbd1449) (w 0x229c16089ed02be 0x24cc46a88850012 0x255c04a896b13ee 0xb0648d8081017a)) (q (w 0x259c00585391a85 0x32d43a5874d18ea 0x1af44b18bdf12a6 0x1e6c02888ea944b) (w 0xef44b38807057a 0x32d43a5874d1962 0x1af436f83c9078e 0x1461a2833f063e))))))) (q (q (q (q (q (q (w 0x5940288a1312a5 0x221400489ed144a 0x10c23cdc1d111aa 0x25aa4f6c49f07c2) (w 0x156c6574c7599a6 0x32f63a5874d12ce 0x31d618f86df18e9 0x4344b581d1197a)) (q (w 0xb043cd88d5110a 0x2544b589f71266 0x20448d80bd12ae 0x4340a98a24821b) (w 0x235444282c103a2 0x2544b589f71266 0x246c04080bd12ae 0x310c0bc8bd0821b))) (q (q (w 0x1d2c3a689671a86 0x1bc40a881c912c6 0x221418f86bd0dbe 0xc7c2c7417991aa) (w 0x168433583bc8583 0x158c1c38745067e 0x1d344eb896702c6 0x7240bc82c10e96)) (q (w 0x5e646a88850012 0x166a160ccff13ad 0x1f8c23886f10e96 0x21a4029811d0f2e) (w 0x145c28a82c103b2 0x252c453815f034e 0x1ba41a44797917a 0x1bc43cdc74b0ab6)))) (q (q (q (w 0xb040b2805112a6 0x22f4075879703a2 0x1b7c004810d02f2 0x2354442831f0d7a) (w 0x2544b589f71266 0x246c04080bd12ae 0x1442ad8952821b 0x145c2c3815f02ca)) (q (w 0x5e61b08b0c80a3 0x11c44af8a9b0fb9 0x1cfc2cf863d0c82 0x1ba40b2851b0a2a) (w 0x1d2c1e583c70f36 0x31d4282874d12ce 0x25ac44280510dbe 0x12a42cf42c183a2))) (q (q (w 0x1d2c3a6851f12ce 0x254c4a78cb51a32 0x1af40e882c109fa 0x25ac4428051117a) (w 0x13f44fa89528583 0x141406e8cc88797 0xf2c18f86df129e 0x57c28d86bd110a)) (q (w 0x25ac02882c1114e 0x10c27d4051910a 0x4243748a531a6e 0x31d43a58505187e) (w 0x23540288187110a 0x167a06ec00912d6 0x282425485630c36 0x1d2c3a687ff12ce))))) (q (q (q (q (w 0x13f44a98cb51962 0x43402881c901ba 0x27dc49988d5110a 0x255c04a896b0d7a) (w 0x20400486df017a 0x14648d83c9078e 0x20e2040c2bd0cf1 0x1b4c1b1870111da)) (q (w 0x1bcc18883171202 0x28d204ac6df12c6 0xc5c010890106c6 0x1bcc3b681d7063a) (w 0x253c36086df012a 0xaf4522402183ae 0x1d34480896716fe 0xc7418b817d0e96))) (q (q (w 0x25ac37986ed0622 0x1b7c4b181d70042 0x2214687894f0d82 0x2472010c91b19d2) (w 0xfa406d80250302 0x172c2e384610c42 0x272a04ac6d503ea 0x28aa05ec6d10c42)) (q (w 0x156c2ce40dd8632 0xb4426280be8213 0x2a086c0ff01aa 0x166a160c4f9150a) (w 0x1b7c66d43cb8ab6 0x186e18f86f288e3 0xc7c49981d71109 0x1b7c37987978632)))) (q (q (q (w 0x346a3cdc91b19da 0x18845da48698016 0xcbc5bf8a44917b 0x1dbc2388963057a) (w 0x246c3cd8d0d1266 0x258c434479b99da 0x2356141867490d3 0x240a4a9c1051a75)) (q (w 0x27b4160490380ce 0xb0602f81050802 0x8f2238c5fd08e1 0x1e5c0fa8145008a) (w 0x1bcc188831d02fa 0x17c36f86c108e2 0x9cc31c417d929e 0x17346a68b8a92bf))) (q (q (w 0x1b7c4b5874d12be 0x10e24e5c6d512ce 0x275e360849708e2 0x246c4a786c108e1) (w 0x1ab4298851c88e3 0x7f401685cb1396 0x130c2a983c301b6 0x1b0436a8051021a)) (q (w 0x5f44a789d710d2 0x11c448d80210f36 0x131c37386b89397 0x7f438183c305a2) (w 0x10442d485cb1576 0x21a423884351396 0x253c4eb86d512c6 0x246c010879b02fa)))))) (q (q (q (q (q (w 0x1d345c6896a88e3 0x119c23486ef0e96 0xf0c06d81fd005a 0x1044475810d063a) (w 0x10c421c85ef0bfa 0x1444eb8471093e 0x5f44a786c10dbe 0x843cd891b12ce)) (q (w 0x11c6594893280a3 0x1b7c17d83110662 0x21a40fa8cda90d3 0xf941e180d505a2) (w 0x1b7c4a786c100a2 0x1e6c4b3817d0daa 0x3422028c91b0042 0x14403888eb063a))) (q (q (w 0x172a028c91b0dbe 0x144681417d8b52 0x1464a7891b0d82 0x2ee2434c5531515) (w 0x1fdc18c874b1042 0xf2426986f30dda 0x256c35f86df078a 0x1444a780c10e1a)) (q (w 0x14bc5a449cb9236 0x229c4e5896b17aa 0x304663888501b2 0x1afc48d83c50792) (w 0x1e6c4b3805112b6 0x1e5c58c49cb929e 0x28e188831d0146 0x11c24ebc74d1495)))) (q (q (q (w 0x11c635f86df03ae 0x31ea4f6cd211235 0x27b43ab89330662 0x28c4eb896b08e2) (w 0x259c010891b0dbe 0x272c028895b0f36 0x1444ad86bf1a06 0x1b7c5c340519236)) (q (w 0x1b043cd89671236 0x35444a740a3929e 0xcc40eb8c7a88e3 0x25ac23887571266) (w 0x1e6c4b3891b0146 0x512051cce9110a 0x1bcc02683110f2e 0x1f8c1e18cdf0836))) (q (q (w 0x1fdc06d80d50e5e 0x331c26988850fe2 0x28c060894f0d82 0xf241e380511296) (w 0x8448d86df078a 0x1463688b708043 0x2404051c6c302ed 0x1bc2010c91b0042)) (q (w 0x1c1c28e43c38e9a 0x11f43a243c58aaa 0xffc2f443c788f6 0x9c431c441b8dd6) (w 0x1e5e2618d3888e3 0x1bc23cdc4c51429 0x126433b494b8eb2 0x272e3ae8d2a92b7))))) (q (q (q (q (w 0x19c24ebc75d1865 0x191c33b49ed8c8e 0x27de20784f093eb 0xaf41dc8c250249) (w 0x258c67088eb066a 0x33a4442891b0dbe 0x24cc3a5894f0d82 0x25ac3aa89670eb2)) (q (w 0x49601089570e9e 0x2404166831714cd 0xd341b48363114e 0x1d3c499896b024a) (w 0x844ab891b0eb2 0x253c36086ed129e 0x60a010c91b0dbe 0x13d2092c1cb01b2))) (q (q (w 0x1bb2442c4c30aca 0x130c27a48a78eb2 0x240619286f291d7 0x341a48dc6dd0de5) (w 0x12a421c494f8dba 0x258e36e8a7092af 0x1bd24b3c05f0289 0x1b0c378496b8ea2)) (q (w 0x1c043108cce942b 0x1d543764a258da2 0x1bb2529c6bf148b 0xcf42714a678d7e) (w 0x2a6e2628800950b 0x1b540fa80d505f5 0x2d2603881449577 0x1cfa5b8c7510dd9)))) (q (q (q (w 0x157c3054bb58ab6 0x2ee619686f48c17 0x2b825e8c32b0de9 0x2b863b1843d0936) (w 0x2c003800d1015 0xe245ab4bd59306 0x13d42058c5e96af 0xbda61fc6eb09e6)) (q (w 0x28c262fc1f5059e 0x1b9c2f14a318546 0x17a637385e898eb 0xac0ff4c7b8c82) (w 0x32f61b788a4996b 0xc2265fc6bf170d 0x2c0233dc6830cf6 0x1dfa580c7670392))) (q (q (w 0x34427477f8a4a 0x332644b80070016 0x21a629884c310d1 0x2cea1a2c34502c5) (w 0x333e35786a90ebe 0x336e24b849f0015 0xc9c66ec6c30de5 0x338e19e825299bf)) (q (w 0x3396394872504e2 0x313e4d78007189d 0x31a25e3c1a7178d 0x672634c6e90986) (w 0x35463c419d868a 0xa4c2448652868b 0x18363d8860c99cf 0x180a3d8c4bb15f9)))))))) (q (q (q (q (q (q (q (w 0xca437a460387aa 0x33a619686f295fb 0x1bd2676c74f1091 0x1d444244cf18eae) (w 0x35406d87e699e7 0x25ae195896a99fb 0x1b6c67fc32b0de5 0x34165c388e09a07)) (q (w 0x1d02684c3290de5 0x235a686c6dd16f6 0x34663798d0f8d82 0x237268dcd0f0de1) (w 0x1af435f88e30c42 0x348e00387e691bb 0x2d141a38051058d 0x2a4c129805d00b6))) (q (q (w 0x36c2278283020a 0xd141dd8cfd01b2 0x1db40eb8c790782 0x1b4c46f833106c6) (w 0x2c3138a20868b 0x120c126835b0ca6 0x29545598c3f0f2e 0x1ba43af855b1736)) (q (w 0x34ae00186d311be 0x30fc2418c3318b1 0x2e6c6958ab30416 0x414374875f0ab6) (w 0xd161a288df0006 0x200424184c51a45 0x1a619c8df1736 0x4ac3f385a108fa)))) (q (q (q (w 0x14dc2988c3301fe 0x2acc105829119ca 0x1ba43af855b0e02 0x1f9e1a286d311be) (w 0xbd417c826d1589 0x82c1488abd1442 0x237c3af855b1566 0x20b42ea4ac58da6)) (q (w 0x1ba456245d58f96 0xd163f3834519fa 0x34623f3c6b705f5 0x236437288cd063a) (w 0x3462562c8d1068a 0x23644688c338dca 0x18dc3934c59868a 0xd1c62f8cfd8a6e))) (q (q (w 0x113c1518a310e8e 0x75c1e083bb146a 0x316418c88d306c6 0x1b4c46888df158a) (w 0xc4461947478ebe 0x23441a288d90e8e 0x234436f8cc2868b 0x23423a3c8d70d82)) (q (w 0x20e246cc6c119c2 0xeec51a834718be 0xd8c0eb83c11462 0x236446680dd11a6) (w 0x235c36988d111be 0xd163af8747068a 0x21ec18f86df1a31 0xeea1a2c8d1068a))))) (q (q (q (q (w 0x1b7c68d43478386 0xc4468d474791a2 0x338246bc8d10dbe 0xcbc51088cd11ba) (w 0x1d5446988e106c6 0x236c36988d70eb2 0x1d1a466c8d1068a 0x1d1e1a288db0eb2)) (q (w 0x235e32086e71621 0xee402882bd02f5 0x233436988df06c6 0x5ee38088df184a) (w 0x5ec46983190e8d 0x343c376417b91a2 0x1b7c0bd88e10eaa 0x5ee1a288db11a2))) (q (q (w 0xd1635c85df09f5 0x302a0bdcb7b02f5 0x343c0bd45df8b52 0x1d120bdc8d10dbe) (w 0xfa23a3c63d0a92 0x1abc27d48cd88c2 0x1d4c3c048d98e92 0x238c3a8858e8f03)) (q (w 0x2376468831902f6 0x238c470c6bd17d9 0xc743774ac582f6 0x30ce32087889817) (w 0x30ca62ccbed11a1 0x70c6a74c338eca 0x1b541a98c5e9a1f 0xc7c5624d19865e)))) (q (q (q (w 0x26ec4e64ac591a2 0x27366498b7f159e 0x23425bfc74f0dd9 0x5ec47186bd17b2) (w 0x1d9c4e68d0497b3 0x238c35e86df11be 0x75c468833102f6 0x23744698bd911b6)) (q (w 0x256a0bdcac510f6 0x1d3c378487b8c8e 0x236e19386f291a7 0x28e2468c31711a1) (w 0x9cc31b48dd8a06 0x140c58c48df88d2 0x256e5358ae691c7 0x16721a3c335068d))) (q (q (w 0x2d7a51cc1c50ac6 0x11ec2d14a6b8c92 0x2c661338636958b 0x2f6619a8065028d) (w 0x5ec46786c318b1 0x5ee0bd88cf11a2 0x1eb23cdc0ff0f35 0xc9c37a47ad902a)) (q (w 0x234636d8cde919f 0x75462cc4af0b41 0x34161b48a649927 0x2f7a4afc46912bd) (w 0x1d846884bdf89fa 0x235e3ae88d69a23 0x34123cdc5010f35 0x1d8c5d04d058ed6)))))) (q (q (q (q (q (w 0x346e35f8ce09743 0x240a45ec6d11179 0xd8409249038a06 0x317e36a8c5e824b) (w 0x255255dc3331575 0x1b9465849558e02 0xb0628082c09963 0x221a570c44915c1)) (q (w 0x1a6c5d748878ec2 0x2f9e3638be6975f 0x325a048c6bd0121 0x1a046354c978d7a) (w 0xdee35f837a9a47 0x305262dc6e918b5 0x19fc3f44c158d36 0x2cd636e8b348fd3))) (q (q (w 0x30924e6c7651399 0x33c50b4c258eca 0x30d63698c34942f 0x25721a2c6eb0689) (w 0x1d944f94d2b8d82 0x2562fd809493e7 0x12d625b843d0969 0x386070800501cd)) (q (w 0x1ec2073c2d11575 0x14ac5f344b78d96 0x275e37489d68f63 0x27ca55dc74f18dd) (w 0xccc04a49f38da6 0x10d40148c50812b 0x31be4b286f097cf 0x37e001800901bd)))) (q (q (q (w 0x222261cc00d1871 0x2402435c86b156a 0x237c0c24ab58db6 0x157c39f4d3189c6) (w 0x34de34e869b0c9a 0xcec05680331571 0x87c17182df04f6 0x1ebc3e28ac90616)) (q (w 0x82437182cd0f9e 0x95416f433b82f6 0x1ebc3e2833b043e 0x87a12ac209059a) (w 0x1b8c13e827f0eee 0x213ecc290412 0xc2c00c8033015a 0x27043c182e30b6a))) (q (q (w 0x1b343d587a914c6 0x1b8c2d38021059a 0x660bd820903ce 0x1f1412a801105c5) (w 0x1a62019c021059a 0x40f586f9097e 0x105c22986590c3e 0x16d42d989690026)) (q (w 0x87c0188033104a 0x1f6441980190442 0x8436687b5048a 0x1b8c10485d708ea) (w 0x79c166827d0b4e 0x60bd8c290c12 0x4e37e84c10d31 0x1bec0f58ab70d31))))) (q (q (q (q (w 0x114c3f587790faa 0x12f43eb401982f6 0x1bf400986990ee2 0x196412b80010032) (w 0x16d42d9841708a6 0x843668033104a 0x87c614860908ea 0x8242eb82210062)) (q (w 0x60bd85a70dc6 0xf64009cac10999 0x1d7c55940198976 0x18a415c86788063) (w 0x1c0c29a8a568067 0xb8c69685b4815b 0x12a428241eb8d9a 0x174a122c59d0b3e))) (q (q (w 0x306212ac5a707ea 0xdb4271427d9346 0x13fc649427f8c52 0xccc63842df8ab6) (w 0x1e3c40485508677 0x1b841fa84e086db 0x1ba426184fa882f 0x1dc43c880d288a7)) (q (w 0x3540a040d382f6 0xa3411b447581fe 0x1b7436f8922897b 0x13063278748897f) (w 0x183c3a5874f16e5 0x1d3c3aa89b48aa3 0x21840da889c8c13 0x6ac0d8885e8c3f)))) (q (q (q (w 0x1844596461f8c3e 0x328a32cc6e70bd6 0x1bb437a86bd16aa 0x125424889768d33) (w 0x1bee562859c8df3 0x3bc07980fb01a5 0x1ba42ad84fa81a7 0x128c29c859e8dfb)) (q (w 0xa3c1378ce28eef 0x67c51b81810306 0x11402484f28303 0xe401e84f28307) (w 0x1bac1ff8b3084df 0xfc5a48ca28ef3 0x1a3c7c5030622 0x1c92252c4a5093a))) (q (q (w 0x52a3c8c9510c5e 0x5ec103414b82f6 0x1dc60bd8770840f 0xdc23d4c17b156d) (w 0x5ec3ba437182f6 0x22e0bd808a8eeb 0x2fc23d9c17b0f65 0x5ec3db47b582f6)) (q (w 0x177e2f785de82f7 0x1ede4bc849110e9 0x197a3b8c7710f15 0x142c306465f891e) (w 0x142e50487b90f6a 0x34003800b10a5 0x1284338460d9336 0xdc421d478b8c4e))))))) (q (q (q (q (q (q (w 0x2d64168884e8f6b 0x2ce45a347b985ee 0xb942d787e88fab 0x1fc43e2884105cb) (w 0x135636484d50ff6 0xb96364869505c9 0xc5c1dc836310fd 0x287452345af8622)) (q (w 0x33223ebc38f10fa 0x322c3ecc50f090e 0x2f6c4f88465185a 0x225c61283630da6) (w 0xc445f747e99856 0x224c10d87e9182a 0x225c61288d70fae 0x1f5e44883630ec2))) (q (q (w 0x1d8464587d90415 0x1b4c5ed89f108ca 0x291444c47d986c6 0x1443eb47e98d82) (w 0x1f5e1b187010ec2 0x14c444787e91115 0x253a404c4651992 0x346416345af8b5e)) (q (w 0xed41338baf04a6 0xd8c44b81d90b5e 0x16be188894e876b 0x1fa444783b50776) (w 0x194444586d906c6 0x1b4c5ed87611012 0x223444086d906c6 0x1f643eb89f10dd2)))) (q (q (q (w 0x1d54424888a876b 0x33242af888f0fd3 0x22341da87450a1e 0x11943b087d90dd2) (w 0xd8c3698bdb13e2 0x22621dac7d71132 0x2eba3ecc7d70fd2 0x157c66447e98b5e)) (q (w 0x222c3f485311566 0x11943b087d9111e 0xd8c3698bdb13e2 0xed44dd8d110fae) (w 0x15a466447e9912e 0x20263748ab30a1e 0x1d8440487e91119 0x1b4c5ed89f108ca))) (q (q (w 0x10c444447e986c6 0x2edc5a6865d0f72 0x225c17a88390182 0x222c28f83630da6) (w 0x1f64447888b0b5e 0x120c23e88930d7e 0x11943808cc90c9a 0x2f6c13687d713e2)) (q (w 0x344444883630da6 0x3e43f488971376 0xed41c388791102 0x14c43ec888e9013) (w 0x223a3ecc9f11012 0x317441c8809948a 0x1c0417b86b705a2 0x223435f88810dbe))))) (q (q (q (q (w 0x1fa439c873d0fb2 0xd8c3698bdb04da 0x22443eb8899070e 0x225c1da89bb1a22) (w 0x226429888088e73 0x134301886a9013 0x1d5411185b1111e 0x20a420e87af1382)) (q (w 0x82461489d31062 0x122444980a70b4e 0x3324326848308fa 0x287419783a51012) (w 0x1b7c35f87390622 0x1fa431e87d9111a 0x344413382731122 0x22641da89bb1102))) (q (q (w 0x2f6c23286170fae 0x225c369836313e2 0x79c17140a7871e 0xed65358c8a85c7) (w 0x107611f801d0471 0x22a2301cb6d1945 0x9c40c24739818a 0x9bc09f47d784e6)) (q (w 0x9bc501413f820a 0x2823ecc1050306 0x1fa603082a900fe 0xdca404c33118ed) (w 0x179a419c247049a 0x20e637582130816 0x252242fc273010d 0x24b2430c7570e9a)))) (q (q (q (w 0x5dc496486b826e 0x85c2f549698d86 0x26bc15e88f693a7 0x185436887269407) (w 0x1b9c6224a378c1e 0x2ade424898e94d7 0x171a55cc5ed0bc9 0x8c46894ac18be2)) (q (w 0x178a562c6130c22 0x1844596c5e50092 0x186c6644b318c26 0x110c01e8047028a) (w 0x260c360844d0892 0x2d8c3794b478dbe 0x2d561168b4d91ee 0x184c3088b470bd6))) (q (q (w 0x1b7c59889830d82 0x1d344d74b47925a 0x1b7c3608b5496db 0x15246224b55925a) (w 0x14bc1ec89e916e7 0x1b4c458827d1366 0x1ae406080d90daa 0x263c28284c9027a)) (q (w 0x102c01e804712ea 0x2d542f583ef0852 0x2cc449686df168e 0x110c30886150012) (w 0x244c309844d0892 0x156c62249e99306 0x10343f9874f1336 0x2cc636989b30892)))))) (q (q (q (q (q (w 0x23dc3a68b631519 0x17cc2fb898f135e 0x1b4c4d98b3107fe 0x2dc3ed4a8d8dbe) (w 0x185401382f90d72 0x8b410b40b78c26 0x93c3088a8d0bd6 0x2e1c4d74a8d8c26)) (q (w 0x2a342f28217057a 0xea4309824f0c22 0x1b4c4d989830d82 0x2dc36f89691226) (w 0xe741d383a913d2 0x24b44b489130746 0x1d3c34c40b78dce 0x156c2f5860d0426))) (q (q (w 0x112422186110816 0x1b7c4d98613089a 0x1d345014699925a 0x263c4a78849063a) (w 0x24b44c18c450d32 0xe7435187271366 0x1aac30783a90c2a 0x13b44e94699816e)) (q (w 0xbd409e8147158a 0x184c127861101b6 0x331c66444ed96b2 0x1134224844309da) (w 0x24b435589830d82 0xb4434c87db073a 0xe9c4b48913016e 0x2dcc59e44ed8746)))) (q (q (q (w 0x3bc18487cd159a 0x1032184c6df063e 0x85c2f285eb0852 0x36c17a8147158a) (w 0x13b44c78309112e 0x24b434c87db16b2 0x2dc35582cb05a2 0x18444b489131306)) (q (w 0xdf43098449049e 0xe741d483a70746 0x140c676860c816f 0x112422184b712ea) (w 0x1aac01342cb889a 0xb2c4c140278d36 0x11340fe827d03c6 0x36c17a84490886))) (q (q (w 0x211c274873e84fb 0x26cc074802704fa 0x36c63c813d028e 0x110c308861516b2) (w 0x2dfa013c44d0892 0x26a413ec6c10db6 0x1b4c39342cb816e 0x1832184c60f0c2a)) (q (w 0x110c27f89830596 0xc244d9844d0892 0x23da165c3a9073a 0xaf44cd86f3007e) (w 0x2c7c42489af0e9e 0x231a276c6bd1306 0xe1c2a486999932 0x2bcc3f88c450e5e))))) (q (q (q (w 0x26a437084ec8d47 0x26cc165898f016e 0xb2e1ce83a90612 0xea418484ed1365) (w 0xe7405b89a90dc2 0x51402e8b4c89db 0x211c23a87db020a 0x260c36386db09da)) (q (w 0x9c18489b30596 0xe8c22684490886 0x26a41ce83a9074e 0xf0c4d94027816e) (w 0x51405981468597 0xf0e1048ac88747 0x1b6c276c6c310d5 0x9c48980b71352))) (q (q (w 0xc2466f8912804f 0x9c664839d0752 0x1b6c2218449089a 0x24b21cec0b71352) (w 0x11340138cc90c36 0x26a436d84430892 0xe744d986bd016e 0x1bb43a789b2804f)) (w 0x183c30a85410e4a 0x113422184490c1a 0x5bc9830d82 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,487333532955966191557898434356806246760452),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,810728206269186100),(9,287229897544375191933047832584),(12,287232617885746262628010369032),(16,67),(19,129205569839281),(24,1139545961628704990),(25,77380587593332631719485585),(31,15099961385),(40,9445872513900143747260),(64,77380144848956864553558185),(68,1035950524204638342),(69,3189150858733424164177580376726053472253952017),(70,563014832392511544),(72,1535797850066878524),(74,328070255447533346491493421874574714421401),(76,131401304367238),(81,450613),(83,1139516820744765464),(86,1153060607526084765),(88,130869245464505973024653331),(91,9445831973256018755702),(94,1153060609002873052),(105,215421516141055859897210675204),(107,9002857885867424587923),(110,5704785975),(111,995384038536683655),(112,98966516727957),(115,1031423831812808851),(132,9445746396616225120416),(134,968373436022988947),(135,85772108734599),(139,174243847637080912787470919963727712485401),(140,198092471764557110219083251720),(146,8117436686676624883865),(155,64878971117621),(159,67103352950413652806238343),(165,3166850113202627131669033295454382120826470417),(170,77380144799411771899830473),(187,7785078837),(188,8449478080004202143892),(189,307042983687456031321362907180),(190,9003056070092773687460),(192,38884422116382780138394144179387285652),(193,999917878961823879),(198,77380144826437215941165225),(206,4503234731599910820776388678795406),(224,55616823417926319323906193),(240,10773389459995748507652),(245,250093509127236798688449036308),(259,2150190453584585897409895756611588),(261,1153060609338359998),(270,8449437547608159715461),(290,633898146196781235403343790232),(298,108203214782563297228677193),(301,1085494518957662409),(303,126034501461787381667758092),(306,316950433268979310536967094332),(308,5111771392894879038909064716451988),(311,999917878961578119),(318,68726389743701),(319,9445872508950931742893),(325,113260906135695),(340,1053948428160475281),(352,70730610069669692843434119),(356,8855301951524280041616),(357,9298217423941017673784),(366,11363464596172608667668),(367,9445818456958974501009),(369,762606126775057607192803090452),(370,51177813389013529809865595747207389204),(371,9445872508951536042172),(378,846777897163456660),(383,8043649714781443809426),(386,11437260579666835849238),(387,108505446021268330798006310),(388,1153060608599883957),(390,702614874425565238),(391,255041945254946268964603609110),(413,73751411787513494880100505),(416,75867068878839691840135316),(418,5071206587893929989214439466221718),(419,77378373754336013704224921),(420,1153056759436763291),(423,1134992872366907446),(430,1139539361270186141),(437,1053946228801650845),(438,262472306053458110236139733022),(440,1842008532686258180),(442,1135012671898681500),(444,1135011022027219100),(445,1896085819115741252),(447,1053948428495978655),(459,96721112801902981215027232),(465,7969822190145161552008),(474,76473634974205726409867453),(481,767558491468922935149192454185),(482,1013430877135978650),(483,140751515803838),(485,9445746396616225120464),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(491,13134644785966536564809),(495,1387138925356941332),(500,112163609419908),(501,125357748953220),(502,125358017388676),(509,1044962122311262409),(518,963883583378350214),(519,1035941177416278150),(520,1035945575865442438),(523,12618036865013211799574),(525,8781695141207319584934),(526,8560118009301034123397),(541,15053020595190753755202),(543,112709740839044),(546,113809252466820),(549,120406322233476),(551,9445872477612233072813),(553,999919528229519510),(554,107598678045244541840760900),(566,13208400238163494838351),(568,1135039063399170237),(570,65289927187903518518485139),(594,8634089656273022886021),(602,1080987069898621072),(603,31133566489239492302766102),(606,72240106916522971331068040),(607,1753207),(608,9224480049371601682607),(612,119861130453138),(615,1531274456545656852),(618,1393962652311383053320290390642009411860971540),(619,58337607600936671668781172),(622,255044061059611542803102113814),(623,2596440612436604691929739217338390),(625,1153060608667254972),(630,15771549749),(633,999917878962077846),(636,1013428127551529110),(645,171550077709081939959491828870539535595946704579940909148174073860),(673,8043649699386536173714),(675,138553499295900),(680,9224471044369087996001),(688,5704704053),(702,2596428236360868531541610613571616),(709,76473782561664169179316385),(711,70377133244471),(725,15436906723),(727,12415852629),(740,1062977070777794724),(743,140753462083795),(746,11474406299083423367206),(749,1076488417469587590),(751,9076870067985376272585),(756,1071984270166769830),(769,98967322034233),(771,1603345246199783492),(772,138554572284001),(773,9445872511701120458959),(774,1008926177124515936),(781,64878971117593),(783,711654512695975969),(794,1135039063399366828),(795,1080994217999302828),(796,1135039063399170220),(797,1135037413527748780),(809,1080995317645164718),(812,8523413684433733386406),(814,287233222348656069942127542292),(815,111225898279995991260733488),(829,11437508280944943357974),(844,103371828258385861936848951),(849,348490022254755532193714060967820380053524),(890,1048632),(891,13208332681418425950249),(892,1080973868241920017),(893,9445746396616225054880),(894,1013428127752831126),(895,11274821689),(901,74357940935341590908985522),(917,972895731106570438),(919,3383639),(924,702607724915138581),(930,140753462083774),(931,140750239948895),(952,1193490186344906756),(953,3481897),(954,1787965337157812228),(955,77380144799411770892746909),(956,8523409192380991725769),(957,7748447747163028619411),(958,13134604257418382303300),(959,1032480683002443306715641839676),(960,37783101282034714451451940),(961,3383607),(962,3514653),(963,11843386218203490943024),(964,5192920853161189796119410466226348),(965,77380587593335931865243849),(966,3547409),(967,8301940144665598804025),(968,633901773896676373163666931885),(971,9076798003793396162695),(972,3514649),(973,1040449724912705683),(974,2793757),(975,833250047998459944),(976,3547421),(977,160630060596891669320068071977207424327702),(978,3547423),(979,10810269458237556883522),(980,262468981064678267941168398340),(982,129662016957052695238410269),(983,3547433),(984,1878069770868924493),(985,1783483730447679532),(986,262470492037476332790507159556),(987,9298059812248247607377),(988,4949373464363045048728027246149656),(990,2531609),(991,3121461),(994,3547445),(995,74357940935341591244529842),(999,3547447),(1001,3547457),(1002,633896030576466285619334987933),(1003,8744747577974843482260),(1004,67103352950436192794558599),(1008,13208400242012121243686),(1009,3481929),(1010,3514697),(1011,9002961468658854166676),(1012,4746561748331088942179590742327429),(1013,14610298737421724516418),(1014,1026900988382969956),(1015,900800198816596040),(1017,8590901333),(1018,3121493),(1020,3514709),(1022,9002839869819446468756),(1024,1013428677844287638),(1026,77380587521266241387438240),(1028,65289410719601851297374341),(1029,80273342496852),(1032,8117436686677362835496),(1033,316946806270182059611221524512),(1034,3514721),(1035,864771401797632064),(1038,59155838735741777352989303378287566916),(1039,8590884919),(1040,3481957),(1043,2941225),(1045,604180027954741832651149353093),(1046,3481959),(1049,864795044384989340),(1050,990891432146198592),(1052,8560329705974398263431),(1053,3481969),(1054,7969822190145161576581),(1056,124826092412252981700476978),(1057,1134987379439861884),(1058,1080944183911415920),(1059,981902380337037398),(1060,8590647381),(1061,80273342496822),(1062,1035908187637710950),(1063,684627416702812184),(1064,12101519022650443767878),(1065,1008886589873487968),(1069,12885368873),(1071,1067465272343003277),(1072,138551351058545),(1076,1139534415481462938),(1085,9445818460806728720560),(1090,1108005919353659542),(1091,76473192036146037067686053),(1107,64878971461697),(1118,9445872508951535780027),(1126,130305551278212),(1127,8590368793),(1128,6912647193),(1129,563014832392773688),(1130,77380144857966262831538351),(1131,139104396042430),(1132,74357719556396108056346774),(1133,64878971101209),(1134,77380144799410671112683673),(1135,131957302001805),(1136,8389066807),(1137,68009493773195773224362132),(1141,9076798003793396162710),(1142,76473192198282221259759776),(1152,64878971101225),(1153,8892362091551219982469),(1165,7785340984),(1166,5111763976437244051550882002862228),(1178,77380144857964065217847501),(1189,531488534214221880),(1190,1053966022829768839),(1191,5839167544),(1192,633901773896676373164203933900),(1193,8191327264457945718919),(1194,9261130317297867784340),(1195,72846340934460285912645768),(1196,8449437547607555735699),(1197,13171430182774224076873),(1198,64878971199541),(1199,138554573168781),(1200,72846082639502610793832584),(1201,70374583181365),(1202,1867893),(1203,65289410679057909309161607),(1204,1925173),(1205,8389140505),(1206,12080128057),(1243,1612345298226036774),(1244,12618104422856248696854),(1245,128655814025388),(1246,13208332683068834390054),(1247,8302025743848535761056),(1248,3416421),(1249,292179541232660548004851425302),(1250,3416445),(1251,174245343444566197243692767159547836235798),(1252,837758051981418645),(1253,1139545961829621919),(1254,8892384591956030169248),(1255,999917878962176150),(1256,972895731106177177),(1258,689133764974641182),(1259,76473450475233196329312415),(1260,12617964806318856790047),(1261,2596457951153752811172501671084112),(1262,1067421288924741716),(1263,833265447134036008),(1264,65289115531152180200521864),(1265,13208400242012121243718),(1266,1139544860908855484),(1267,2810197),(1269,869283249036984350),(1270,9445818463007429755087),(1271,1139543211641372853),(1272,139102986444981),(1273,76473634974205726409818293),(1274,9445818460806795878576),(1275,4990042282019735149658621567631494),(1276,8302034753247350628512),(1277,1139534415548293293),(1278,77380144839949116482355359),(1279,977365238222061640),(1280,977365238222078024),(1282,12654997915952208199718),(1283,13134604253568883523620),(1284,3416405),(1285,2596435660676447550407540109213716),(1286,76473561187228334476247236),(1287,833250047998476328),(1288,833201119059836952),(1289,1013428127148458119),(1290,70376663482421),(1291,2048751176628746425861783922286597),(1292,9076811512392851906713),(1293,240188780772708476631948460052),(1294,833265441161150488),(1295,8006751703237483102272),(1296,1153060609204256956),(1297,6863004042621361627236),(1298,139104396026076),(1299,7969862734086948462728),(1300,1139544861244620988),(1301,5704712247),(1302,2924873),(1303,9113790554088039424148),(1304,1053948428160475305),(1305,106115691282516),(1306,77380144655277889508679840),(1307,1153060608600219836),(1308,9445746396616224661657),(1309,1153060608666992819),(1310,139104663273524),(1311,9445818463007362384041),(1312,5192923331761572853469157105606832),(1313,89464237146016167670128678),(1314,64878971592801),(1315,77380144655278989490192553),(1316,968384434159108228),(1317,70376663851064),(1318,9445872513898734166197),(1319,9445602261634255151257),(1320,8590385205),(1321,64878770167905),(1322,77380587615845131224563870),(1323,9445872513898734067869),(1324,633901773675270397285614624942),(1325,689132662241525788),(1326,833250047327371304),(1327,8560262140434176327816),(1328,1053947328648847525),(1329,3416373),(1330,9445872508949925167261),(1331,8590901349),(1332,103065206019002957306298388),(1333,140753260830942),(1334,287232618107098182663197196308),(1335,12581255972354706243616),(1336,70376663556149),(1337,128150748948012475185659933),(1338,2596435660676373731903298160820244),(1339,6641553030194527731764),(1340,725163659089313856),(1341,7895931627206777421888),(1342,72846340790327503502999688),(1343,725165861937872960),(1344,725165861937872926),(1345,70376663719992),(1346,9445872506202152755387),(1347,76472860125378542650794137),(1348,3383655),(1349,9335052421375286984858),(1351,77380587521269540660576461),(1352,9445746394416664535193),(1353,4381478367606713826228097866858628),(1354,9445872513899069612189),(1355,633896030576569881606447734944),(1356,9224371956933029240979),(1357,1013428677843796115),(1358,1080947482110205976),(1359,8560158544446727987336),(1360,77380144655278989221634208),(1361,1085496168560468145),(1362,2287643992258964013076),(1363,9335097462319832473764),(1364,72845197092194933510815880),(1365,77380587377133459179020441),(1366,871548476862227120910103715857),(1367,129661574212671980068962324),(1368,316941969902744242801281859592),(1369,1153060609338491102),(1370,63778587058217),(1371,129206978609237),(1372,74357830308926942525276326),(1373,4612122919274463854624),(1374,1139539361270243502),(1375,2596457951153752739105010149195808),(1376,73753182900152593737392292),(1377,1535771458297970756),(1379,76473561146694288360972484),(1380,93696104730989123407880230),(1381,126035128889805808591347780),(1383,1053948428361834670),(1384,76473634987712128990462130),(1385,12544222866021097578525),(1386,77380144655275689680035993),(1387,8412616123095850721344),(1388,1080989263283986486),(1389,106390084321065885143474208),(1390,633898146676441616215547707565),(1391,9445818464106941382829),(1392,9298244508218461790415),(1393,16845750444),(1394,215426352397754669868924583958),(1395,12544240884268099321929),(1396,810733700538114069),(1397,58490737831276090447835897886950522912),(1398,8412616116498780954676),(1399,1026930671908069430),(1400,125357748953253),(1402,8634116660276118233255),(1403,12101573072442572193800),(1404,9003056068993060470853),(1405,38690238449674296438202388),(1406,8590467113),(1407,1932088225506574404),(1408,1013428126611865759),(1409,130869356172006858332340249),(1410,103065538357668497993728060),(1411,198092471690878224163793960968),(1412,900799097895395409),(1413,13134536697924198768681),(1414,8449478083853298245780),(1415,2352987320683521356116354364768264),(1416,1153060609338491070),(1417,711616573504430103),(1418,1134993975838171159),(1419,9076870067985174544455),(1420,1080994217999302833),(1421,12618253054838091432006),(1422,9445818464106941358256),(1423,68727060750421),(1424,633896029395861154103377002641),(1425,702608274738061333),(1426,1135006070063661121),(1427,77379886400860857776210065),(1428,531488535287963704),(1429,12544348966810663755796),(1430,9076870068535266394247),(1431,5192891141994123632034088530215056),(1433,579423947584214792691799818388),(1434,3468402264857574031380),(1435,869298644079460476),(1436,1053948428361777309),(1437,9445859000901164318879),(1439,12544240880419607183380),(1440,841868142865338988141386137620),(1441,33249260460539738727956502),(1442,73752887558569537844977832),(1444,65289410679062857581273238),(1445,12581201935207095877700),(1447,77380144799408473029337248),(1448,1020101584840976847032262623268),(1449,6936804533563037032601),(1451,9224218816401206665373),(1452,846777897163235461),(1453,9076811512942943682758),(1454,75566940564452161588019367),(1455,1139539361538744494),(1456,12544348966810663952413),(1457,15771050025),(1458,9076870068535266418886),(1459,2064501),(1460,105014636109975),(1461,12080062505),(1462,131957166973053),(1463,8590884951),(1464,68727396532289),(1466,77380329338910100013023391),(1467,1153058960070918207),(1468,138554572283969),(1469,17247944820),(1470,58337681405931763062980724),(1471,68727396532321),(1472,9261364533069014925476),(1473,2596457951153752788644606385995844),(1474,9445804949457486725286),(1475,68727396532337),(1476,1022420481855627428),(1477,1022418282630906004),(1478,77380587570812985120686244),(1479,9445859000898815402159),(1480,77380329307384902554321055),(1481,77380144857962415681773744),(1482,9298185943824139460677),(1483,1071984270166999206),(1484,7896021713497137275014),(1485,1013428677844189334),(1486,8892371100950437871782),(1487,16913301621),(1488,1085491220020134095),(1489,15302295669),(1490,9445602261634255282336),(1491,5192923326925279062998908862267552),(1492,102762421323924269040902169),(1493,227806659411186194648897060872),(1494,1080994217999442085),(1495,633901773785977887723682726069),(1496,9076766473646993752159),(1497,9261373529272213880982),(1498,9445859000902037020887),(1499,125359158239381),(1500,8590270489),(1501,1153060607727689918),(1502,106115690315806),(1503,1080994217999442092),(1504,19275672131033363205785930835484155924),(1505,9445872510600199241915),(1506,139102650900639),(1507,84626873647068122326442006),(1508,77380587633871627382005948),(1509,972895731106570441),(1510,981897982156210240),(1511,1139545960554700990),(1512,8590467097),(1513,7584096312),(1514,119860593524820),(1515,1126030763626258622),(1516,65289115463598735545761925),(1517,1139544861982597308),(1518,1026920227353051192),(1519,1013428127148531847),(1520,1139545961830138078),(1521,1139543211775811774),(1522,1139542110049312935),(1523,70126110225834137407889544),(1524,7785308216),(1525,7785472056),(1526,7785087031),(1529,7919673400),(1530,58337460013472183867310204),(1531,6778454071),(1532,869298644079050780),(1533,122609975345182),(1534,138547122937940),(1535,9445818460808339390640),(1536,13134604257418516668484),(1537,1153060608667033781),(1538,141304223629376),(1539,141295566585920),(1540,1153054011261960382),(1541,576525631274541097),(1542,8590884967),(1543,6510092344),(1544,108312969494662),(1545,8892371097102147199144),(1546,633901773785923822537653264552),(1547,89462576871487291250507781),(1549,12544308438262912557124),(1550,2105400),(1551,138551351058529),(1552,1008928926910218396),(1553,9445872510601608528045),(1554,9335137997463043432629),(1555,70730204196258027646017668),(1556,13208364209366676987945),(1557,139104395632813),(1558,9076883580433055883436),(1559,16576839736),(1560,1265555480655724552),(1561,5111763977949877277290087855816876),(1562,633901773896662859063968047278),(1563,4990022473165680938117542937026706),(1564,8634058124478226407589),(1565,77380329325404802447556806),(1566,2941239),(1567,8523395679932774531204),(1568,19275672131033363205785930835484188697),(1569,1085496166010273969),(1571,9261364504478491115668),(1572,1134960438653132854),(1573,15348127970173423058976),(1574,15385107034410947723332),(1575,1080983771162443888),(1576,70126110225834137407783044),(1577,74357498236005667501834374),(1578,1589821251701473300),(1579,8560262142083443769477),(1580,77380144799411771630944401),(1581,77380587588827933520355534),(1583,8449455565305607004329),(1584,9445859000902238060719),(1585,9445859000902237937823),(1586,7895918079571503816727),(1587,85770296369245),(1588,120411020517574),(1589,8590884947),(1590,8590942324),(1591,125352916467768),(1593,77379554490087314904653984),(1594,1071984270166999238),(1595,65289410679069454651039877),(1597,1085495069048881318),(1598,15385161086953331589180),(1599,7707625167042179892444456842395668),(1600,12101519022649973981192),(1601,9445872513900143747292),(1602,35893212823729801220216850032530473104),(1603,1044961020786016365),(1604,77380144830940816776732848),(1605,1139545961628442814),(1606,7785431306752970793092),(1607,8590778453),(1608,7969822190145161560199),(1610,604184865318294815096062640276),(1611,1589841045595455580),(1612,12617996332616766644255),(1613,63779258507319),(1614,73753367372096930460377261),(1615,8590958710),(1616,64878971199543),(1617,11274756136),(1618,13023977845518307729500),(1619,77380144848956865694474416),(1620,12544240884268099248148),(1621,13134604257418516668452),(1622,77380144799411771631280288),(1623,77380144799411771564171424),(1624,12617964804669589348377),(1625,576525631274541081),(1626,887308094182588581),(1627,576525631274524697),(1628,93091568025198314727579668),(1629,5192876272810820787438569567510676),(1630,9334917296341484306460),(1631,68727396507749),(1632,103065206037019005284663316),(1633,12416106612),(1634,1153054010657718447),(1635,7785078809),(1636,981897982155882520),(1637,77379443665485141428658326),(1638,64878971117609),(1639,1139534414944387231),(1640,9445872510601608863932),(1641,70377133752376),(1642,68725986754615),(1643,8389402679),(1644,65289410679062857111486612),(1645,8634089656273023344775),(1646,7919304757),(1647,7919280153),(1648,7785078825),(1650,633901773896676369865131942062),(1651,131957436235919),(1652,64878971002905),(1653,522479683544481847),(1654,68725987008597),(1655,70376529338423),(1656,7583834168),(1657,68725315903553),(1658,8449455562006065258644),(1659,1153058959735447774),(1660,8590467127),(1661,6510092343),(1662,42540427933790804778689814218281549996),(1663,64878971199513),(1664,8781695141208057897161),(1665,63778587156505),(1666,1139543210634780829),(1667,7919542328),(1668,64878971199529),(1669,981888633220071579),(1670,9224480053217744289879),(1671,579414275993158905325264560281),(1672,139103590424749),(1674,1153052361591742654),(1675,1153054010859184318),(1676,1031430430090764457),(1677,6778445865),(1678,69218973103236599478550661),(1679,70376529256473),(1680,70375522631735),(1681,1048659),(1682,5704704025),(1683,9335151503315935076509),(1684,70374448881689),(1685,64876890824757),(1687,9076770979996205965462),(1688,5192923328738667914020240177209492),(1689,72845455238512378637287560),(1690,13208945181965079560262),(1691,1153056210285240527),(1692,9076798002144061571207),(1695,74356907868128918665224327),(1699,77380476935390587122335950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2045150,get4 s2045150 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2045150 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0430a85510dd9 0xd844808912873b 0x260c05b86c1073a 0x110c224860d0db6) (w 0x1b0c48040b7889a 0x244c1b18726873b 0x185435e86c31366 0xfc5f585518c1e)) (q (w 0x26ca05bc8f7016e 0x2dc3a5876b193e 0x18543a040b78db6 0x2dc34d87650c22) (w 0x1b6c54140b7804e 0x23dc5b1874b1306 0x1d043748ab68f9b 0x1d544c186110c2a))) (q (q (w 0x2cd407c88c68fb7 0x15242b1898f125a 0x184464587450dd2 0x22c4489851f01a2) (w 0x1b441b483630e4a 0x24b2435c60f0c2a 0x15242b1898f0d32 0x18543a087450dd2)) (q (w 0x21ac16546998c22 0x266c0ec803f0776 0x260c36086db0fb6 0xeac51b82ca8fb7) (w 0x260c36087db0622 0x93c12582c7004e 0x23dc4d180b7135e 0x24b205bc6db0f9a)))) (q (q (q (w 0x2dc47b82c79a36 0xeae35f8c0c816f 0x1e663e18799178d 0x260a3e6c0d11305) (w 0x1eec4cd872f0d32 0x1f3452882e10eaa 0xd341b482cd1162 0x322c34d8727125a)) (q (w 0xaf44d7860f0ec2 0x18543088027016e 0xaf44d782cb0d33 0xb2e35f86db016e) (w 0xb2e16583171259 0x26bc1d5c74d0755 0xc223e6c0b7057a 0x93c4d98b370ec2))) (q (q (w 0xb2c48987cd0fb7 0x1f3601483e88597 0x26bc435c6bd170d 0x2de36d80b7057a) (w 0x154449683170d31 0x1f6c3b086d11226 0xb2c4d180b71366 0xb2e35d8550816f)) (q (w 0x24b22a8c6e70e81 0x1b044c14699863e 0x15424e9c6f11203 0x240437649e98e96) (w 0x240436f892c9203 0x9c308861513d2 0xc22013c0b71352 0x2de4d9824f166e))))) (q (q (q (q (w 0xc262e38cb50b89 0x328a4f4c6e71915 0x1d8c3384a03807e 0x28de3078611095e) (w 0x93c12582c3058a 0x303c4a24a8d804e 0x2ade4a286ff004e 0x2a36546899b004e)) (q (w 0x268a562cc0f1335 0x2a342f682c7858e 0x93c013824b058a 0x158c4cd4a8d91ee) (w 0x288c2e34acd871a 0x183c128824f1346 0x244c35d8af38c26 0x292e53886f11496))) (q (q (w 0x2cc60138cf91289 0x29ae598874b14d5 0x24b2598cbd1112d 0x1d5c3764a6b94d6) (w 0x26bc36e86bf167b 0x25142f885f51346 0x102c4c78a8d004e 0x184c3088049172e)) (q (w 0x156c522899a968f 0x268c4d786df0d7e 0x29ac54685f10bea 0x266c3ac8a4a969b) (w 0xc645358a8d0ab6 0x2d3436f8027128a 0x11245a3840d125a 0x94412586588893)))) (q (q (q (w 0x8b463a4a4b8c26 0x2a3430986111496 0x263c37289d2845b 0x112449683ff0632) (w 0x8b60138945045a 0x1d2c3ac8acd0aa1 0x93c3088615045a 0x29ac013894504a2)) (q (w 0x9c5388944845b 0x112611689a90db6 0x274e4d186d515e5 0x96612c825d0b65) (w 0x11244898a6713a5 0x97611689a90db6 0x184430a86e91769 0x274e18c892c8893))) (q (q (w 0x274c525c94f1305 0x266c224898f14d7 0x251412e874b0eb2 0x7cc11e425d804e) (w 0x34e44fb4a8d80ca 0x1663b88058959b 0xb1451b8ab71335 0x92c013825d0586)) (q (w 0x274c37a424b849e 0x9c4a2875904bb 0x97612e89448587 0x1af44a289d30ddd) (w 0x1d2c3af89b30db6 0x266c11689a9004e 0x1d5c12e42c58586 0x9c4a285fb135e)))))) (q (q (q (q (q (w 0x292c4c7424b8496 0x92c501825d8892 0x92e161899b058a 0x11244c786e10de5) (w 0x268c35f822d1352 0x92c161899b058a 0x9e013894513a6 0x8b634d86ab05ed)) (q (w 0x103a125c0491a7d 0x209c3f042c38092 0x28b420c42c59486 0x1fd457347718b62) (w 0x20f461f48278e2e 0x23da41ec1c50206 0x19cc51f85ed058e 0x9c30786110eca))) (q (q (w 0x1b6c16586f2858f 0x26a43b2892d063e 0x7842d842c7858e 0xb1c4a241e18b6a) (w 0x25ac163c9af112e 0x148460d48f7912e 0xf742da452187b2 0x1d744d741e983d2)) (q (w 0x97247bc8f71366 0x225c47b82c70656 0x225c163832b158a 0xb2c65b891284bb) (w 0x2cc44a2876d016e 0xb1e4d988970dba 0xb1c4c7875f0891 0x253a163c9b31336)))) (q (q (q (w 0x244c4c782cb864e 0x25144c187db0892 0x225c163874b0eae 0x334a163c99b04ba) (w 0x97416388f78e9a 0x24b436f8897063e 0xb1c5e9825c858f 0x251212ec8970d32)) (q (w 0x1af448d42c794d6 0x197437389a88d33 0x1a8e29786bd0d46 0x1614424867516d9) (w 0x260c013860f0c22 0x78c25b8a228b0b 0x1aac37382fb1352 0x3042c2873f0d36))) (q (q (w 0x260c34c8a030d46 0x184430a850312ea 0xefc3ed8251049e 0x24b452788c701f2) (w 0x1d9c1e083611162 0x9740eb80270662 0x1ae439d859c849f 0xbcc17584c90a8a)) (q (w 0x1134221861501aa 0x4a128c25d0c26 0x12ec29789bf091a 0x268c4c1854507b2) (w 0x280c47180e712ea 0x51c088804d1496 0x93c1288c910282 0xefc1e083611162))))) (q (q (q (q (w 0x1d9c38686bd149e 0xb1c3ed81d70662 0x974013844d0886 0x244a013c4d91336) (w 0x9e36e802709da 0x25144e98c1d0891 0x9c4c784490ece 0x1bfc37a40279336)) (q (w 0x93e4b286ec8223 0x2512036c06d0151 0x946496802719f6 0x2da12ec6bd16fd) (w 0x336205bc74b0e9e 0x2dc01342c78a02 0x94449686df1202 0x9c4b48912804f))) (q (q (w 0x2de1ec8a06804f 0x1332128c75f0415 0x32f2175c3db08aa 0x14e45e642f386c6) (w 0xcb44a744438a66 0x14ec1228d308893 0x253a226c1d10eda 0x112622484559946)) (q (w 0x349a264c53b1291 0x229449e89490daa 0x24f445284c9127e 0x13b64f889308993) (w 0x28e2226c3690899 0x161650f88bb0ebe 0x183e43f80a71135 0x184631085f90cf1)))) (q (q (q (w 0x184e1b1876d0781 0x184c4658767149d 0x24ba30ac33103ae 0xd8c60a802713e6) (w 0x1a66188885b1262 0x1b4c1b18cd1125d 0x2dac42d89310d32 0x21243a5874f0eaa)) (q (w 0x253c01f831d124a 0x148c29687b48d33 0x4460b4523819e 0x123420f8a1e8023) (w 0x1a8e49e859f0b3a 0x2494451875f1529 0x17cc63d473b8e02 0xa6614c87b28fb7))) (q (q (w 0x225e19881d70c25 0x2f657780bd125d 0x17b432085a918e9 0x228c1b489189163) (w 0xa6614d8298918f 0xa6413c80590441 0x87c01087750f66 0x252202cc021040e)) (q (w 0x81e49e88830b0a 0xf6457386070a45 0x9e641a89108443 0x88625d83f10441) (w 0x2fd214cc33105e9 0x140c65645858662 0x1ece0e2889c8c0f 0x20d63b0875f1279))))))) (q (q (q (q (q (q (w 0x2ae22a8c6410aa1 0x227637385a90c82 0x23f22ecc2090bb1 0x91444c490189da) (w 0x15d43764245911e 0x24f44f8890a8aeb 0x1da448a4913933e 0x70c45c491b9216)) (q (w 0x148e0618522925b 0x2516373864f0061 0x17b42e24969957a 0x28a44b4894092d7) (w 0x25a601386d313e2 0xcc40eb8b330775 0x19346274975804e 0x260e37380310c82))) (q (q (w 0x26ea4b5c5a912d5 0x9c129498f804e 0x266e0138a9684a7 0x221a1bfc02706fd) (w 0x9c3c44887804e 0xd76013835c8f13 0x2b3a1b5c02706d5 0x9c59c49a3804e)) (q (w 0x23b601388ec9353 0x29824d7c02713f9 0x9c5af49b3804e 0x26fe0138abc9377) (w 0x2c824e9c0271721 0x9c00349fd804e 0x281e0138ba6800f 0x2962511c027164d)))) (q (q (q (w 0x9c1544a2d804e 0x2e013800a8553 0x2532006c0270019 0x9c4eb494d804e) (w 0x28de0138c3493af 0x2cca51cc0271859 0x9c4f94a43804e 0x292e0138c4293e7)) (q (w 0x30924e6c0271399 0x9c5514a59804e 0x29ae0138c2694c3 0x32ea160c0270581) (w 0x9c6724a97804e 0x28c60138a309547 0x129255bc02719b5 0x9c0c044a5804e))) (q (q (w 0x2ae60138d0e8303 0x30ca55ec0271871 0x9c3ea4ac5804e 0x1fa601387e88fab) (w 0xed2567c02715e9 0x181c48a4027804e 0x1a6610d8698876b 0x2202579c6c116fd)) (q (w 0x2bd64d182f50662 0x25d41df82871345 0x2c863b3833103ae 0x87e0f18297043d) (w 0x27ac44781c910f1 0x72c0eb88ac964f 0x2c8659087449663 0x1c0074b339486))))) (q (q (q (q (w 0xa7614e86609673 0x21fc5768a770769 0xeea1dac8ff0ede 0x1d8c1224b4786c2) (w 0x1f5c31b42459132 0x6144f7872d08d2 0x12a424f86368e5b 0x1c044fd859b0e4a)) (q (w 0x212a3ebc6d30ebe 0x1f5a5a6c007001a 0x344214b558a06 0x1c04369872c96bf) (w 0x2c426472d86de 0x14dc4c18007001a 0x6ec39649838a62 0x112443e41bb81b2))) (q (q (w 0x1d3c49844498d32 0x21f636e86c10dda 0x226a5b1c6491345 0xc7c4a74b6d95e6) (w 0x1b7443e8b6d16e7 0x1d9c1c38b4690fb 0x2a825a3c1bf065e 0x2ef445c892f0392)) (q (w 0x1bb4188874b1232 0x249436e86c1129e 0x2db61518b369543 0x1bb45c8c74d1261) (w 0x1b743608aa1172f 0x28c2550c87d0892 0xefc1dd8ba786a6 0x223c59383870ece)))) (q (q (q (w 0x2ed650e888310f2 0x232c4cf8b471169 0x1d9c3b2899c978f 0x2f1e5e3894897df) (w 0x21f45508b731769 0x2d0a550c4490d32 0x1dd431e83f7041a 0x12a42ff87eb0cee)) (q (w 0x1334061888907b6 0x1b0425d84d115ce 0x2c25a1c0210892 0x1fac3ba80c30292) (w 0x13842d883f707b6 0x1fc43fb872f1042 0x1c3c50b8b430ff6 0x169c25d86910e22))) (q (q (w 0x1b0401080f90dda 0x33c5a140b18dba 0xf6e36084bb09a2 0x12a42ff863d0ced) (w 0x105c18088890fc2 0x1fc43978a891082 0x169c4a780b107b6 0x112436e86c10976)) (q (w 0x1c1c66440b181f2 0x1904570873f163a 0x2c444986e70bea 0x7440ec887710ba) (w 0x16b415e89cd034a 0x11243b388811136 0x2c45c388988163 0x2874441889b111e)))))) (q (q (q (q (q (w 0x2c634c86dd0d82 0x10cc54f84610c75 0xaf425485ff0cf2 0xd840e88a3487b7) (w 0x21940ec8c5887ef 0xf6c48f850500a6 0x13439784e107de 0x69c2688b0f0fe2)) (q (w 0x24bc1fb88a3018e 0x12ec26c892517de 0xf6e07686dd0d82 0x16b436e86c1172e) (w 0x2dcc48c84490162 0x153c2a585490162 0x220a058caa10a9a 0x5dc440471199be))) (q (q (w 0x2106360887f0fc3 0x23f242ec0cb11f9 0x21064208b7319be 0x1152058c6dd0162) (w 0x2b544da44558d32 0x277c67688cb180e 0x1b743608a450d32 0x2c82550c0b108aa)) (q (w 0x2b864798a430ece 0x2c825a1c9cd1339 0x2d0c4e688c9070e 0x2c860898b2717de) (w 0xe1c5278ba7068d 0x2db41a348c99192 0x232c4cf8615070e 0x328c4e688c90e9a)))) (q (q (q (w 0x2c9c424874b129e 0x44c34c89df1542 0x1b045bd43478162 0x2b52550c6dd0c2b) (w 0x232c3a58609066a 0x1a64676884911f6 0x2b5448a4b6d8162 0xaf44974b97916e)) (q (w 0x2e5c09b8bbd077e 0x253c65186dd0d82 0x4dc4984ba78d32 0x2e9c3a68bf1922e) (w 0x2c9c2d788490e96 0x1b74360834716da 0x25221a3c0b10226 0x11bc20c4b2799da))) (q (q (w 0x9544a04b6d88e6 0x1ff212ac63d0c82 0xd0439f869b0d56 0xe2412981ed05ea) (w 0x2a2412a87450716 0x24dc3b18ae70fe2 0x277c5c388e3128e 0x23a436e86c10976)) (q (w 0x24621a0c1c50d32 0x2fd636087fd826e 0x3041a088ff0dba 0x305645d893d0a92) (w 0x17d410289bd1281 0x205c02e8241046e 0xd040f680d501b6 0x94c18b82b311fe))))) (q (q (q (q (w 0x1d141c583891232 0x181c188893704aa 0x21845448947129e 0x134442487f10e96) (w 0x2c9c49e81c5182a 0xd1c47489491176 0x1a6436e86c10976 0x8621a3c0b10a92)) (q (w 0x2aa43c48ac50c92 0x1c42ff802f153e 0x2b9c21d897306e2 0x842d68a090f62) (w 0x2d8c1dc4371857a 0x17fc54f898f0f12 0x30ea21dc2bd00e2 0x1b9c32087b18bea))) (q (q (w 0x10ec4b98417132e 0x1ffc4dec4e107de 0x33c06180f906e2 0x75c5988925133a) (w 0x2fbc22a85ad0976 0x1b7434c89df170e 0x2ccc5a143718d82 0x1b045c38bef06e2)) (q (w 0x30434c89df0dba 0x1d9c0eb8b3286e3 0x3041b8899f158b 0x26f21b8c69913be) (w 0x26f6492899d01f2 0xf04593c35f131d 0x263c1dd4b33877e 0xa8c15789a31687)))) (q (q (q (w 0x2d8e0eb8b339666 0x1fc439786dd137a 0x26f625d86c109a2 0x2d8e3a68b63133d) (w 0xdc4424874b137a 0x16b434c89df08aa 0x26f609b892486e3 0x1b743608a7703ae)) (q (w 0xd944c74c158a96 0x267415e83bf0782 0x242a60bcb8717de 0x26f636e86c1137a) (w 0x1b0448a8177125d 0x3e44f384169833 0x241447e890f099a 0x279e36084bb076a))) (q (q (w 0x279c06881771145 0x1f544c78271147e 0xaf43b385ad0d82 0xaf41df83c1070a) (w 0x2e1c4de87671832 0x1b7436080c111c6 0x24ba60cc9bd0226 0x1b743608915026e)) (q (w 0x31fc30b8a3e9837 0x1d342d683b513ce 0x13443fc88591092 0x13521dac4bb0d82) (w 0xb9438785b505ae 0xed409b8aef18fe 0xaf430383c1069a 0x208442c894f1836)))))))) (q (q (q (q (q (q (q (w 0x1fdc3fc874d0f8a 0x306426888490ff6 0x12ec60a89bd0ece 0x16b42a486dd0d82) (w 0x1b045f8854b0226 0x15241b884550dba 0xd1c2a5854f0a9a 0x2c422a83350162)) (q (w 0x1c42ff895685af 0x24dc50f83d505cb 0xdc649e8ae7099a 0x25840a183ef1635) (w 0x9a21dac50300e2 0x1d1439f869b0d56 0x2a241da893704aa 0x1d8c1b887f10e5e))) (q (q (w 0x12ec5c38955128e 0x252447486dd0d82 0xed634c89df127a 0x12a44ab8bb70b35) (w 0x84c63d44d58bfe 0x19741f789410bea 0x24dc48c80f913b2 0x251c39784d50e1f)) (q (w 0x2c7c40b87f10e96 0x4cc09884d11092 0xed406080d501b6 0x16b436084bb14fe) (w 0x24f44a4869911d2 0x250437387b0876b 0x3e44ec841707de 0x1cbc54482551232)))) (q (q (q (w 0x24dc3b183710fe2 0x12ec5c388e3128e 0x24f447486dd0d82 0x1c3a20bc69913be) (w 0x218439789470c0e 0x212440b87f10e96 0x30406a80db09a2 0x1b0425d83b5082e)) (q (w 0x24f44a4869911d2 0x105e3fe88fe876b 0xd1c2a582d7076a 0x152436e86c10162) (w 0x31c1b088b28163 0x3044d28899161a 0x17ec36a8c9485af 0x31c5fc434783ea))) (q (q (w 0xed64d3889b161a 0x31c4ca81791159 0x28e20bcc0c1111e 0x2c3417d835f0d56) (w 0x2244387c1f50daa 0x1c3c45747b1865e 0xb5c1fb87b1018e 0xcbc2a48767163e)) (q (w 0xed422481790182 0x21f422480b10182 0xb5e3d8889882f3 0xefc1dac1c91171) (w 0xf6a3d8c32f177a 0x24bc15e87b10e1e 0xcbc16b831f124a 0x1ff618f893085af))))) (q (q (q (q (w 0xb5c457c74d1136 0x19245c942d78e96 0xec3dc80731346 0x76411c82410036) (w 0x7d436a85fb057a 0x224444c888f1666 0x13458747b9865e 0x7d42fd81a70482)) (q (w 0x1ec407683db1146 0x249449782bd07ee 0x1b0425d87b9063e 0xb5c3a588af065e) (w 0x21f40bc8849129e 0x5e622480b10a92 0xb5e006800b1671 0xeec1e082af131d))) (q (q (w 0xfde09b888087b7 0x21023d8c31f11f9 0x26520bcc6dd02f2 0xcd44e681d70e1e) (w 0x1aac04c8d0c8e1f 0x67c0d0834b0202 0xabc5188ae302a2 0xcd41db82a30576)) (q (w 0x86204cc3870396 0x90411c8a3f00ba 0x263c0f8862502a3 0x1d9419a890d0bf6) (w 0x5420cfc385057a 0x5460f886250bf6 0x33b43048ad51195 0x1ee63a583350a96)))) (q (q (q (w 0x1c3c0fa81310481 0x26744ca82bd0bf6 0x2d8c19a8b3303ae 0xefa387c74b066a) (w 0x1d3460d82bd033e 0x1d2c19a891714ee 0x75c49248418e1e 0x263c0a8892690fb)) (q (w 0x306c15e83bf070a 0x1c3c3a5887d066a 0x21243dc8841026e 0x2e4436086dd0a92) (w 0x1b743dc8841026e 0x115436088490a92 0x24620a8c0b102f2 0x5440bcc88316e6))) (q (q (w 0x1ee618f89188e1f 0x1aac35886490e7d 0x33d448e82fb06d6 0x171a43ec1f50daa) (w 0x1d0c3a286a70cce 0x94c5718c5f067a 0x8f4120820f0566 0x21f406d881700ba)) (q (w 0x17ec07381f50daa 0x253c18884170ccf 0x21243a58861128e 0x544474893f0e1e) (w 0x1a6436e86c10162 0xd8c52340b18a92 0xc7c47e8bbd125e 0xc443b0870d0c1e)))))) (q (q (q (q (q (w 0xfde66f83f682a3 0x21243aa894f02a2 0x112436e86c10a96 0x1cec42e41518162) (w 0x1c343078b73018e 0x223c2268876818f 0x30406380cb01a2 0x31e2d6854909b2)) (q (w 0x10c41ea8bb71039 0xfbc0268053123e 0x22e407684e1161e 0x7640e4859510ca) (w 0xd8c1ed81a50b22 0xc7c47e892509da 0x112438686dd0c1e 0x1fc439787610b5a))) (q (q (w 0x253c18887f71042 0xfdc25d86c109a2 0x1b743608151018e 0x1f8430740c78162) (w 0x8b45e741518d82 0xd8c68881f5131e 0x337c18f88fd124e 0x1b744a7831102a2)) (q (w 0x1124058870d0a92 0xb3c51840c7818e 0xd8c17a82f9110e 0x296452341518da6) (w 0x1d841b188c9089b 0x2e9c09b892c8e1f 0xc44651870f172e 0x152c4248755129e)))) (q (q (q (w 0x31c34c86dd0d82 0xefa3f0c0b10ec2 0xd5c42ec98f1462 0xd5e3b083db06ce) (w 0x11361b187610899 0x2a7c32985dd046d 0x1cfc12382af03da 0x111c2268baf0c6e)) (q (w 0x11940eb81310a82 0x5445ed80d907b6 0x1c04369836313e2 0xd5a2eec3350ec2) (w 0xd5a43ec33514ee 0x4dc492888783ae 0x263c1dc413790fa 0x177468c8d111462))) (q (q (w 0x177619a876106c6 0x1f8422a8335026e 0x2c42a486dd0d82 0x1c1467e40c7818e) (w 0x113c5188a2d1a32 0xd8c3098a350546 0x31c0bc41378da6 0x184e63189d282f3)) (q (w 0x1f864df838b1989 0x30ac30986ab05f2 0x251a457c6d30e02 0x1b745bd88af148a) (w 0x23fc0bb89189167 0x1b0406088b31193 0x78c655893e9167 0x288411680510c2e))))) (q (q (q (q (w 0x25043f086d30e02 0x23fc61589af0c26 0x208448c894702ee 0x21243fb874b0eaa) (w 0x1b0425d88b309a2 0x16bc309c8bb0e02 0x31c05885490a96 0x1aac1678a549167)) (q (w 0x83417587b4925b 0x1ffc1878a091382 0xfbc3a284e106fa 0x2f341f684310ca2) (w 0x1f5c29885370b2a 0x12dc49b8a1f00e2 0x295437389410b4e 0x7cc1ad89bf127e))) (q (q (w 0xbec17c81e303ea 0x153c2a680f9125a 0x1b0425d81c51176 0x24f449985490dba) (w 0x1a6447489190da6 0x18dc4e589d2841b 0x1aac49681ed08ca 0xbe417a8a210e52)) (q (w 0xbae369870119ea 0x3a4187c4b7127d 0x25040d181e303ea 0x1aac373829305f6) (w 0x1b4c1c5820b0e8a 0x7d418789408a9b 0x3e417d86e703c6 0x153445d892d14aa)))) (q (q (q (w 0x24dc175835b137e 0x30c48c820d11c6 0x1b4c54a88a5019e 0x1c0434c88e90a92) (w 0x1b0446480c1127a 0x10c456b85b6841b 0x7d41f7893f176e 0x3e417b84e103c6)) (q (w 0x4cc2ca88bb125a 0x1b7436084bb038a 0x288430b87010e52 0x205c48c805d0da6) (w 0x23a417580db01aa 0x6740d1430f8d32 0x2b5a04bc101012e 0x24fc31b85b70c0e))) (q (q (w 0xbdc0f181f503da 0x205c1878097125a 0x35406d8617179a 0xbac51085310a6e) (w 0x1a6447486c10e52 0x25e3808a950da6 0x22ec03e854f0295 0x7540e2817110ce)) (q (w 0x81a0cec933034a 0x3f432e81630a62 0x25040d181a101d2 0x82c3a286e70526) (w 0x44c38681870716 0x2a0b1c93d106a 0x167440b84970a62 0x201463b83a30b42))))))) (q (q (q (q (q (q (w 0xfd449b8a1f00e2 0x3e437384e11282 0x6740b188bb14aa 0xd6c4df891904ee) (w 0x2a544528097069a 0x1a6447485490dba 0x1fec3d0893d0e02 0x1fdc41087f10e5e)) (q (w 0x22cc41a820d09a2 0x1b0405880c702f2 0x1b7436084170976 0x28ba04bc5af018e) (w 0x1d6442440b18d36 0x17c40be40c7812e 0x1c0058b5e82c7 0x5f618c894e82f3))) (q (q (w 0x25c42487511262 0x686195894e833b 0x81e281807112c1 0x68404b817d1101) (w 0xdbc67a41a1812e 0xc3e59e892e841b 0x1f5c2ca84390bfe 0x2bbc281807111c6)) (q (w 0xf5436e86c1124a 0x140c17243a38666 0xc644928aef125e 0x11544248757129e) (w 0x31c0d0809707aa 0x169c2da42e58b5a 0x1b9c0f18929082f 0xd6c4968a5505f6)))) (q (q (q (w 0x1536369881d115e 0x1dd226ac50309a9 0x14343f5836d0292 0x7542578d328293) (w 0x285c03e81488a1b 0x247c5b6850d10ca 0x1dc017805d09aa 0x36c0b781711096)) (q (w 0x1cec2a680c101aa 0x1d2c3ab8925125e 0x1bfc18c8393072a 0x20844a786ed0622) (w 0x1fec3fb87a10fc6 0x12ec2d682e5099a 0xe3c2a486dd0d82 0x684010819d012e))) (q (q (w 0xe2c1054149818e 0xbec4df86ab125a 0xb960fa86d319ea 0x17ec4df820f0479) (w 0x1d5c02e892f00a2 0xb9406d88491096 0x1c043af81f501ce 0x239c4928a5d124e)) (q (w 0xe4e16a838f0d32 0xe243a28ce70345 0xe264e982530dce 0x173226ac38b1995) (w 0x33d41728b8b0e42 0x143619986d303ea 0x31c0a4817d0725 0x6840ce80970a92))))) (q (q (q (q (w 0x21dc068887e818f 0x25b44a7414995d2 0x25e04b80c7033b 0x22b2063c4d50711) (w 0x138a0d0ca810f66 0xc844a7438986ba 0x229467a81ba8727 0x27c417988e91176)) (q (w 0xcac18c88808377 0x229406c81ba8cbb 0x1f844f741bb93e2 0x15d404b47218eba) (w 0x24623d9c6dd0d82 0x1ed645c8925168e 0x2cca3f0c65d129d 0x2464197876703a2))) (q (q (w 0x207622489250fc2 0x744441865d0119 0x2345c38244811b 0x136440e8b73111e) (w 0x147c2a486dd0d82 0x2dcc43b408d812e 0x226a046c08d1146 0x234122c93116e6)) (q (w 0x2342978244811b 0x1f8448c408d812e 0x25c28f808d13e2 0x2dcc3f08882848b) (w 0x147c04689f1048a 0x1ed2046c7b3012e 0x1cec451893116e2 0x1a6447386dd0d82)))) (q (q (q (w 0x1c8418742458f66 0x14bc49884ed1232 0x1b7436088b9048a 0x91604b851f0a92) (w 0x6ee0dd8bc711f5 0x267c4bc833311c5 0x834396472191f6 0x6ee0be81ba841b)) (q (w 0x147c34c836d0a56 0x91401080970a12 0x262295c08d0f66 0x23cc462893d06c2) (w 0x1cb657088e88133 0x1ed649b8b47117d 0x251c2db8667127d 0x1d2c3898b21002e))) (q (q (w 0x13843768b8701a6 0x1f7c3ee89c10e5e 0x1c3436e84cb0832 0x36439688e30f6a) (w 0x1a6404c81a10f3e 0x2a5a00bc4bb0d82 0x36409283610ece 0x2b5c5618b4081a7)) (q (w 0x2e1c3a589470cce 0x1ed400b80d30dda 0x36404c872d11c6 0x147c36e86c10976) (w 0x1a643cf870d0342 0x2663b38b32802f 0x5c44f88ad114a 0x2dc40d086990f3e)))))) (q (q (q (q (q (w 0x11cc2a486dd0d82 0x1a6429581bb08de 0x843d980970a3e 0x244a00bc245011a) (w 0x5f445d412582fa 0x23a20d0c1d7038a 0xf6442041bb9022 0x1a6439089490832)) (q (w 0x1b0437688030fc6 0x278c49f452b8dba 0x14ac4f8896905ca 0x200c41686ed0e96) (w 0x6ec3cf86dd0d82 0x2b144a4452b8d32 0x22ec26a89be8b6f 0x1b4c4f8875f0e52))) (q (q (w 0x138407485b70e02 0x1e7c36e84bb0a56 0x2644a444e18d32 0x26fc08084d48a57) (w 0x1d7c39488bb102e 0x14ac38086d313e2 0x6ec27080d501b6 0x6840be86990f3e)) (q (w 0x11cc2378477024a 0x5c297852d06da 0x142428f8549048a 0x23401087b3012e) (w 0x6860be8a7e802f 0x267c19986dd182d 0x6ee45680d9041a 0x91615f85ff047d)))) (q (q (q (w 0x6840dd817d1279 0x23cc28f86c1115a 0x4920d0c9250d32 0x147c49281a10a5e) (w 0x49604687b3012e 0x7340698b711231 0x1b743608a5d1146 0x5f445241a18d32)) (q (w 0x14bc0eb81cd0377 0x1b540fa816286db 0xfd42d3877088df 0x2f343838cf71282) (w 0x1ddc24d893f15ae 0x2e1c38989470cce 0x2a842cf848d0dda 0x1c3436e86c1126e))) (q (q (w 0x364471851f01a6 0xdb422a817d0666 0x152428f852f0342 0x11ce04b808d024a) (w 0xdb423980990375 0x14bc0d084550666 0x49404680970a3e 0x12dc5aa891e8343)) (q (w 0xb9417d892703c6 0xf1a0ddc75f0da6 0x8dc005836d8506 0x11ce1e2820f08b6) (w 0xbbc4e4884b0b36 0x35406d81310266 0x169c2918a6c89c3 0x249c1d181e301ee))))) (q (q (q (q (w 0x12ec17282fb0376 0x239c2a780210d82 0x24b448c873b0d32 0xd6c52a86e71252) (w 0x25c28f86d31452 0x3de3af8549030e 0x5742cf805d08e5 0x36c17784e11096)) (q (w 0x295435480f701aa 0x59c392835b137e 0x1b4c39d875f1452 0x297449884ed0e02) (w 0x147c2a4869911ce 0x61c04687b3012e 0x3de0d08125002e 0x12dc49b8a1f0fad))) (q (q (w 0xb9417d893f03c6 0x1d7c36989690666 0x2f341b682368377 0xf14107845b06db) (w 0x4cc4e488170b36 0x35406d82ef0262 0x26fc52a86a90376 0x28a4496872506b6)) (q (w 0x252438086d30ebe 0x5f4239c1d70666 0x61c04b851f0a92 0x252225bc45501f2) (w 0xccc06c80d3041a 0x22d44f888a481a7 0x147c0be80d381a6 0xf14107836c841b)))) (q (q (q (w 0x4d4354815d102e 0x295406a80db05de 0x116c1ad89bf0376 0x28a4496859f0b3a) (w 0x1c04369875f0e4a 0x5f419980991292 0x115425b820d02ce 0x4940d080f701f2)) (q (w 0x15240468017030e 0x5e3d980970a3e 0x23603885030285 0x3de00b8b7310fd) (w 0xf6c1aa836510b9 0x2c9447f41258ece 0x239436e86c1024a 0x22840e6870d0d32))) (q (q (w 0x149448580f70a5e 0x4d62d78017012e 0x25c00b85751215 0x23fa0d0c6dd0d82) (w 0x6842b9817d10fa 0x239407b8135122e 0x5c47e80170d32 0xa9c1598252802f)) (q (w 0x4d63d9892481ef 0x4d20d0c33506ad 0x4d600b86c102ee 0x6ee44082cb002d) (w 0x2462106c6dd11b5 0xb2e47388a3024a 0x283c2b988a314fe 0x75c0e688a486ab))))))))) (q (q (q (q (q (q (q (q (w 0x287c5a4893686cb 0xd5634c835486db 0x5c1c981bb026a 0x12de0eb8918878b) (w 0x1b7469581bb026a 0xd5c4984135802e 0x283c47384e19232 0xf1429781bb0d32)) (q (w 0x1b746958135012e 0x1b0400b8177002e 0x25e3078882802f 0x246409ac44d125d) (w 0x112449888490eaa 0x24620ddc8fd19da 0x11241e2c8fd065e 0x1b7436088a70376))) (q (q (w 0x1b7466f88808377 0x33b404b41bb8376 0x5f45b986c102ee 0x4d447e41bb8376) (w 0x212448c87551262 0x44c34c8a1119da 0x72c270413588aa 0x10ca284c74f1146)) (q (w 0x105449b80710bfe 0x105624683d507de 0xfb2291c4830e7d 0x19e4230802b0b86) (w 0x1c42ff84330482 0x219415e8491123e 0x74c2bc848d125e 0x13843aa874b034a)))) (q (q (q (w 0x1cbc40784db07de 0x142456987f11412 0xae3a786dd0976 0x2462295c5351799) (w 0x284422a88490056 0x1bb2015c1130d32 0x284436e86c10a12 0x142634c88e70226)) (q (w 0xe222a7c5ff0869 0x24621c4c6650c92 0x4d401585270a12 0xd1c21d8b948057) (w 0x1d2c19a89170c12 0x104209ac3d50e9e 0x142633b80490bc2 0x17fc43d8aa90866))) (q (q (w 0x1234248890500e2 0x6940e9857910c6 0x54448a8357057a 0x203426683d5026a) (w 0x1ffc39780c11412 0x253c4dc8b35062e 0x1b7436084bb09b2 0xcd442487550e96)) (q (w 0x182456a8b14826b 0x15d63a7874b066a 0x15d43878177172d 0x1d2c3aa813501f2) (w 0x4d619a86c11092 0x22d448b81cb1665 0x72c1ab4575866a 0xcd42ba89f11142))))) (q (q (q (q (w 0x15d418b894e8aeb 0x149429388490e96 0x6ec01581350a3e 0x21ea2bac455002e) (w 0x29941678bcd01ee 0x229417980ad0676 0x278a056c5ff0da6 0x2f344a0878b0c7a)) (q (w 0x6642b7856711ae 0x21ec2844199915e 0x6640ef82bf048a 0x15e424684150866) (w 0xd1c49f8573034a 0x59c2ff807107aa 0x2f9417a4199815a 0x2f340f98a8d0f16))) (q (q (w 0x3f40808567102e 0x3f62ff88af0ade 0x26fc07b86490ced 0x11c5cc82f906b6) (w 0x6ac2bc848d0866 0x66409e80fd1176 0x2b5c03885ff015a 0x1b4c26683d5068e)) (q (w 0x23fc504882d101a 0x1ffc401872f0182 0x26e459a8311062e 0x1b0425d84d9129e) (w 0x251c60f874b0dba 0x2f32056c8490eaa 0x22ec30985670ade 0x2b407c8849183e)))) (q (q (q (w 0x11542ba80170056 0x192433a40ad8376 0x11641ad89bf01ee 0x1c0431387250e4e) (w 0x1d2c05680fd8da6 0x212460f8755128e 0x23fa056c57508aa 0x1b04056810182ee)) (q (w 0x5c0dd802b0aea 0x2a8452b40ad8b5e 0x252445281010e02 0x2b428f85250a4e) (w 0x5c360802b0aea 0x1b7436088a70376 0x24640e882ca8057 0x2b634c8167124a))) (q (q (w 0x40622483c50056 0x4040cccb231101 0xed2080c017166a 0x246447e809901da) (w 0xac08089251102 0x2b2076c449078a 0x13b2056c449078a 0x246445188fd0a5e)) (q (w 0xac07680ad0a3e 0xbd40f185b2815b 0x192444989a30b4e 0x19e433b86170c82) (w 0x2b9c44485ff0952 0x3041ea83471122 0x14bc59582bd099a 0x27043a688771132)))))) (q (q (q (q (q (w 0x1ffc42481d11412 0x28743b38c990132 0x21fc04b8883176a 0x11240568b73111e) (w 0x5c34c86c10976 0x75c04c40ad8056 0x249448c88fd01db 0x40634c879f08aa)) (q (w 0x10ec4ca83d912e5 0x267c3a6899d068e 0x3b40a883d50e96 0x13243a689468377) (w 0x238c56b85ad068e 0x24f41ea816714fe 0x77e1b8893e82cf 0x1c343a68947123a))) (q (q (w 0xd1c0ef42cb8d82 0xbaa0efc4cd07aa 0x1042175c6d30b16 0x10c421c80470bee) (w 0x32aa023c55f0b12 0x78c1f785d30cae 0x250417d84310b4e 0x11cc4a2892d0b2a)) (q (w 0x1c40468503008e 0x1b0426c893f15ae 0x1b4c1ea874b0dba 0x6ec49e81c51292) (w 0x17343168bcc85e7 0x14345c5855f0aaa 0x26fa19dc6d303ea 0x2b5c47182eb05e6)))) (q (q (q (w 0x25240ef89470676 0x24f40b389550596 0x20b426683d50376 0x200c0608a091382) (w 0x26e459a874b0ffe 0x1b7436084bb1092 0x21243a58b328377 0x22bc4a341df93d6)) (q (w 0x641a084931292 0x219c40b80e7127e 0x704026806500ba 0x7142b186c1027a) (w 0x113c43089468033 0x274c0f682370566 0xfd44a086e70426 0x1fc402e872f09b6))) (q (q (w 0x35406d84d1102e 0x1d2c26a80190182 0x158c0e2836d0dda 0x3e40ef893d1176) (w 0x1b0425d81bb01d2 0x14bc59840198dba 0x147c4f8899f1666 0x2c42076c0ed1542)) (q (w 0x25041be86e70c9e 0x16c40b485a70316 0x6ee297894909a6 0xc0c28582430115) (w 0x169c4db863f0602 0xfbc017894113c6 0x10e421888170bee 0xbcc03880d501b6))))) (q (q (q (q (w 0x6ec26583dd15ae 0x189c3168947127e 0x2f344df861708c2 0x16242c3858b0e4a) (w 0x1c04369855f0aaa 0x14bc296894908e6 0x7141b288671176 0x1b0425d81a503aa)) (q (w 0x3b449e851f0042 0x1d2c4a7802b0032 0x282440387a51092 0x200c41687ff1382) (w 0x22e00b86dd1372 0x1b9c10885f50bc9 0x169c17a894106d6 0x2d442d881e30b4a))) (q (q (w 0x1b7436084bb04aa 0x2520e0c74d128e 0xd642b1855502ca 0x39c67a86671716) (w 0x59c0e0893f03ea 0x1c4c3a688a5128e 0x1d2c28f870d0a5e 0x25649e88e3126e)) (q (w 0x5961ea833b15ad 0x169c45d856312d1 0x1c9430b85b10376 0x1c043698729137e) (w 0x59e269816b0a3e 0x18b42af85551799 0x5940b3893f05ca 0x34c38086d30e4a)))) (q (q (q (w 0x12ec47180951292 0x3b449e851f0d82 0x1e9439788490e96 0x1ffc4e08a09100e) (w 0x1b744dc8803105a 0x168c2818ad6812b 0x1d144a6845b0c5a 0xa9c15282c9050e)) (q (w 0x26fc177820f046e 0x1b4c4fd87250e52 0x14bc02e89490e02 0x36c26988a5102e) (w 0x25406080d901aa 0x1d2c3ff8a090116 0x1b0425d88491372 0x3b449e851f0dba))) (q (q (w 0x22e00b802b0032 0x884452814f0301 0x27043978b4109b6 0x1a8c3ef87dd1412) (w 0x205c073893f15ae 0x4f4026806500ba 0x8436e86c10976 0x24f40e2836d0826)) (q (w 0x1b4c4df8728812b 0x14bc4a4870101a7 0x135404a80d9114a 0x158c0e286ed0e96) (w 0x3e407980fb1176 0x3b449e808b01d2 0x1b7436080190a3e 0x40422a86990f3e))))))) (q (q (q (q (q (q (w 0x22e00b802b015a 0x16b426688e315d9 0x2cd40cf8a090182 0x326407c83bf0ffe) (w 0x1d3448a8b97057a 0x245c450852f1092 0x242c43e81250ece 0x11540458a7711fe)) (q (w 0x12ec056879f0202 0xac00b86990d82 0x249204ac7e10117 0xe8a056c94f0632) (w 0x24bc1a38aef008e 0x4b41ea84d91262 0xd1c57740478252 0x232076c3d5125e))) (q (q (w 0x133407688e3008e 0x1d5c3ff80c11412 0x2cd418886ff0632 0x12ec4a788491372) (w 0x239a023c6dd0d82 0x25345a640f38d32 0x33dc30580fb8aaa 0xfd407e89290dce)) (q (w 0x24c448f892f0e02 0x1fc439784db0203 0x1d2c3ab80ed099a 0x212436e86c10976) (w 0x3a434c8a5d011a 0x24bc1038100824b 0x1cbc26d810187de 0x21243f8874b0eae)))) (q (q (q (w 0x3cc09280c109a2 0x11c36e86c10976 0x25467980ad02fa 0x11e00b802b0116) (w 0x22c023817d11f9 0x12a42ff8676808f 0x15342b188b881e7 0x247c07687a3024b)) (q (w 0x1924641892701e6 0x26fc39d892f01ee 0x1c043698a2906b6 0x297422a86c11262) (w 0x2704424874b0d32 0x53e36e89b90ffe 0x313c07b866d0481 0x28a422d835b05de))) (q (q (w 0x24c438086d30e4a 0x1bec2ce85a30aaa 0x53c09081270246 0x1d2c34c8a5d08aa) (w 0x49449341239092 0x24bc0b48c830316 0x134c49887010e76 0x1b0425d808d01da)) (q (w 0x1e94424874b08aa 0x1ffc4e08a09100e 0x147c09186dd1372 0x3ca091c69914ba) (w 0x24bc05e80f70c92 0x1b4c514835b137e 0x48c06084d31262 0x1d2c3ab87ff1412))))) (q (q (q (q (w 0x21244dc8391072a 0x1b7436084bb129e 0x2f628f8455071e 0x27042a6855f01f5) (w 0x3f464187ff124e 0x3b4080892f09b6 0x1c0436e86c10976 0x24c459e875f08aa)) (q (w 0xe3c36e86c1011a 0x2f4074851f08aa 0x22c6798047015a 0x25452e80170056) (w 0xa9c18740bd8d32 0x212c02e820f046e 0x1b4c51482ef137e 0x2f406a80db1262))) (q (q (w 0x1b743608a5d08aa 0x11c056851f0d32 0xac045809519e6 0x22c0ce808b02fa) (w 0x1b040bb8924808f 0x2202015c0470056 0x5dc023894f064e 0xd52045c0470d82)) (q (w 0xac045804701a2 0x25602386c102ee 0x1fac1f88207126d 0x1e4057814d0eea) (w 0x251c43388bb00fa 0x7540e2817102de 0xfbc01081a503ae 0x9c451f4035806a)))) (q (q (q (w 0xfd41df8929131e 0xf6c497891f057a 0x328c01a878f1232 0x1cbc07484db129e) (w 0x1fc459a874b0f42 0xd4458f88490ff6 0x283c1aa8b610a5e 0x5c34c86dd0976)) (q (w 0x254045802b008e 0x5e02386c102ee 0x283c47384b709c1 0x1b0400b81770d32) (w 0x5e045802b008e 0x5a015c00b1699 0x4da00bc0470726 0x28c412040358eda))) (q (q (w 0x11e0fa8d190bfa 0x1e6107805d046d 0x2252045c92b002d 0x2ccc0eb80958c36) (w 0x1d443a789431332 0x1a6447a86dd0d82 0x1d2c04580171222 0x2be0be808a815b)) (q (w 0x2bc4a185dd0129 0x1b0442480ad1362 0x244434c88f50dba 0x16bc2a4808b002e) (w 0x147c09a8018812b 0x2b4057894304f2 0x2dcc44a83331092 0x23d4488808b012a)))))) (q (q (q (q (q (w 0x2c1200cc699002e 0x22e5b0852f06a2 0x5c00c81771255 0x257c01640178d82) (w 0x7c455340198b92 0x2b60378244812b 0x2d5a057c6450bc9 0x32c205ec25315c6)) (q (w 0x123c53740ed940a 0x1da464140f395ce 0x18842fd85c681f7 0x4061b78b5281fb) (w 0xd2091caa704a5 0x2e24091412583ae 0x90414089bf18be 0x7d403885fd047a))) (q (q (w 0x19402e88428247 0x149c0db80f2824f 0x171c01488cc81e7 0x7b412940298b96) (w 0x4d617c82f5059e 0x47209bcb4b0999 0x2dd44e9414f9862 0x1934373803082cb)) (q (w 0x188c1f085c882cf 0x5ae2328c2082d3 0x5de5868b890051 0x8b209bc3d9026d) (w 0x4cc1ed417d83ea 0xb5a0c0c36302a2 0x17220c5c5310a6e 0x6762fe81f707ca)))) (q (q (q (w 0x67e34d86a70b95 0x8620ddc7df10a1 0x90411e81c18502 0x6e424a857e83bf) (w 0x88625185a28373 0xf6a121c4a10cf1 0x26a41e042459352 0x72c12242558396)) (q (w 0xe1415183be848b 0x28a2122c1cb048a 0x14aa13cc53b06ba 0x2a2400042a58a7a) (w 0x79c53484d08593 0x206c3d782c88597 0x169c0f385b3104a 0x34444c742c9859a))) (q (q (w 0x82a175c74305cb 0xbce3808741090e 0x263a180c3231945 0x2aac51083bb04ce) (w 0x10ca181c3690396 0x18a44c7430f87da 0x298432088d70ce6 0xd060388a9e8677)) (q (w 0xd1e1f281fd0b95 0xf8455e84990cf1 0x171c2e287031496 0xd661928ca286ab) (w 0x14445e86ad06a9 0x27a21aac6210da2 0x193c2f2435b8c9e 0x28c4567823886db))))) (q (q (q (q (w 0x16a468c81f5012a 0xf940fb8162812b 0x7de407857682c7 0x52a1b8c2870ca5) (w 0xd6a03ec17100fa 0x52e4dd8367131e 0xc2a1aac5f906a9 0xd6e341867f0baa)) (q (w 0x1fba1c8c4a90c21 0xe4e00680070016 0x292a1cac32f0899 0x7d40bb43a3917a) (w 0xc5c65c4177865e 0x94c567836c876b 0xf84563436d8dce 0xfc63148252878b))) (q (q (w 0x1a8434e81570a39 0xc2413085c682af 0x185c1f787708613 0x2bfc4174415891a) (w 0x10ee3298b108867 0x10ea224c45b12a1 0xcf41b9443b85e6 0x11262248724889b)) (q (w 0x217a14ec83b0539 0x13f43bc445588d2 0x114e2b2845288d3 0x5a2239c6eb0bbd) (w 0x1d7c30541698bf2 0xb7e3b182de896f 0x54225dc5010fb1 0x1b4407e4151865e)))) (q (q (q (w 0xd1e36a834681fb 0xed21c8c7690721 0xf243d443b58d86 0x13262b689d68793) (w 0x32920bdc25702f5 0x1b8c1e142578e9a 0x132e37185d88787 0x14820f4c6cb03d1)) (q (w 0xcbc02344d58d96 0x2f61b580bc808f 0x2cca04cc32f0131 0xcbc01a436b865e) (w 0x49619a8124806b 0x912091c3330245 0x1d9419d4245866a 0x136e363877e8677))) (q (q (w 0x25d2270c55d1079 0x1b2404544ed8ece 0xe263ae83888117 0x252181c7610605) (w 0x1b8c1ad40958be2 0x5de36a817686b7 0x602284c6cb14d9 0x79c0004181866a)) (q (w 0x1b4c1b780d68003 0xf0e18983c281af 0x1382285c1d30fd1 0xcbc04a44e189fe) (w 0xb2636682c8812b 0x20c0c7610301 0x1f4c1cb40018626 0x14361ec8b3e872f)))))))) (q (q (q (q (q (q (w 0xfc2079c75b01e5 0xd7439484e30e0a 0x126432586768a43 0x3f60fa80fc8a57) (w 0x14b654487730001 0x15363938b190781 0x132e1828c3d0995 0x1a2aec5f91419)) (q (w 0x175a2bac49f092e 0x2f245104579987a 0x162e5db84308b0f 0x2b922cac55f18e5) (w 0x3bc37280ed0d2a 0x168e06888a281db 0x10ec2d7c33d0719 0xcc4503443b9066))) (q (q (w 0x26fc09a45b183ae 0x3dc56e836c8b67 0x16de195887e86db 0x16ca2e1c33d0415) (w 0x2f0c12945b38da6 0xf4a2e9c6d3137e 0x1756005800d000e 0x26722dbc3210b6d)) (q (w 0x1bc22ebc7570eb2 0x1c44bb45d992da 0x1c0c39245dd9132 0x17860a589e48bbf) (w 0x2f52305c6c3120d 0x2a2308c5310a6e 0x24e04981a308f6 0x22a2309c28304a5)))) (q (q (q (w 0x1b34171463f8a76 0x192e179861085c7 0x15c232bc0ef1625 0x12a2b8c43d0882) (w 0x102620485eb0912 0x199e22b847d0015 0x20b417180cd0001 0x1f243e58a630ee6)) (q (w 0x1032066c313059a 0x1c455444818902 0xcd41dc466d866a 0xcbc1dc467f857a) (w 0xd6c3794683857a 0xcbc0f682f686b7 0xd9c4c780268d33 0x18a41318674804f))) (q (q (w 0x91c124838c8d47 0x313c3ad8bcc8df7 0x1c041c58aa28e1f 0x1f1400882e28717) (w 0xb2465588250f5e 0x82416686cd03ce 0xb2602988648023 0x2b9418586930af1)) (q (w 0x33da076c0ed0d2e 0xe1468a45798aaa 0xc9c19588fe8d9b 0x3b607780ec8e27) (w 0x5f61b1832f02f9 0x3b2390c20901d9 0x1b32076c20907ea 0x1ac417b46cd8ca2))))) (q (q (q (q (w 0xd8c1978a4d03ea 0x1cbe54e88828e5b 0x248239dc4970b35 0x1d6e00b88ef1a36) (w 0xe543b8c0a3120d 0x1d544c2875b0eef 0x248400b87591272 0x28c490475b802e)) (q (w 0x25fc3ad897c8ef3 0x157c0b3475b802e 0x1d6c50186f282cf 0x1dda3bfc9650dba) (w 0x328449c4777802e 0x248436e80170eee 0x186c4454777802e 0x1b7400b81250f1f))) (q (q (w 0x26143ab89390ee2 0x1d6c4b2877f0eee 0x1d6e00b8921002e 0x1dc60b386110bc1) (w 0x174a076c6e501d9 0xe74483427f84fe 0x2614380805106c6 0x1b743ac87551272)) (q (w 0x23bc00b875b0e96 0x29021cec01712fa 0x277415e87010bf6 0x1d643aa8939130a) (w 0x1b442d6874b0e1a 0x1d6c00b897d073a 0x184436689ba873b 0x18843688a251442)))) (q (q (q (w 0x5c3a5875b073a 0x23042b180c68ba7 0x1372063c0e901f2 0x75c063835b0e8e) (w 0xfd410487211116 0x248447786dd1406 0x344417287711302 0x1b444b7874b0ba6)) (q (w 0x31e00b839d0eb6 0xcf41418a370899 0x191c3a286750d46 0x14ec308849b0abe) (w 0x27743808a251442 0x31c49c8757130a 0x16b400b874b0e1a 0x31e1ce875b0da2))) (q (q (w 0x221a141c55517a9 0x5f432544dd866a 0x5f617286d10e5a 0x222c0be8cdf120d) (w 0x5c0bec74b09ba 0x1b74063839d0eb6 0x184424d89ec8ac7 0x26144ee8a250bf6)) (q (w 0x1c342b189390eae 0x1d6c2d6874b002e 0x25fa063c0c7073a 0x158e00b88ef1a36) (w 0x75c4028283150d 0x18442b9841313fe 0x5c2b189208507 0x75c2ca82828ac7)))))) (q (q (q (q (w 0xa0e2b9841313fe 0x27c43a2855f0c21 0x337c1ad89070c7a 0x824141888b01de) (w 0x1d2c17287711302 0xe7450188ef018e 0x1b942b186d1002e 0x1842141c0171242)) (q (w 0x12a42fc86710c8e 0x1d5c4c289dd144a 0x158e2d6874b0e1a 0x5c14189390efe) (w 0x24e2141c39d018e 0x31c3ad856302fa 0x1b7400b839d0506 0x5f61568252818f))) (q (q (w 0xf041df828f1375 0xaec03581d30152 0x1dac0404283866a 0x8e01181fe8103) (w 0x7fe3af838b199d 0xa3e24c84a1000d 0xab635586b518a5 0x1faa1c5c05d10a5)) (q (w 0x2b2a1cec77508a2 0x145429f449987b2 0x156c27e84f08a7f 0x7ac34b85088b5b) (w 0x2faa284c1e707b2 0x1b0468145d38d82 0x1a8e36d8cdc8c97 0x13c2321c64316c9)))) (q (q (q (w 0x315c1e646cd8d42 0xee41a58a4a8e43 0x1d1e361895c8e5b 0x17942f18049042d) (w 0xb843df871c8eb7 0xd4436480d10a5e 0x3446608b608e3b 0x1d7c62d47718d8e)) (q (w 0xcfc0ba815c8eeb 0xb23bbc18f0172 0x924139826d1392 0x18dc2108427079e) (w 0x1a6c36884f11a72 0x63c3bb872909c6 0x2f4449c42738172 0x1dfe00b80c71116))) (q (w 0x21a40c78c2f11d5 0x24e44bd89650656 0x111c25980fb1116 0x71c3bf87030882) (w 0x166c2ce81c9038a 0x7a38a62 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7261835529744121302002566739337220),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,810728206269186100),(8,32644797613768524266119209),(9,287229897544375191933047832584),(11,712789),(12,5111761501465224958596606862622853),(16,67),(17,810742502202318989),(19,1139545961829769405),(20,73753035317191153793925269),(21,119860593524790),(24,1139545961628704990),(25,77380587593332631719485585),(26,9335065917328211648672),(31,15099961385),(35,8449514115399096279176),(40,9445872513900143747260),(44,27038962370325525509701801583979816849701909610500),(54,62871559003799853940744334),(60,55617081744409742328144007),(62,3166850113202627106908418604445470220431294481),(64,76473450484245892672528553),(68,1035950524204638342),(69,37783433354946641343717405),(70,68009493773195772754575508),(72,1535797850066878524),(73,512564606734553706001419346056),(74,9335092958717990576297),(75,684615317376630808),(76,1013416031178530976),(81,450613),(83,1139516820744765464),(86,8892235968219517862033),(87,74357830281905344559308966),(88,1112492474403037332),(91,107598678045237394344058916),(94,815247201609703581),(99,16979599447),(102,93997782959210404992327709),(105,9445872513898734067886),(107,1139511872942481555),(110,5704785975),(111,995384038536683655),(112,98966516727957),(115,1031423831812808851),(118,31133049917339089525612569),(121,279804977834492412866719129629),(123,132503634845865),(125,9335178533710396661980),(126,9335137994716478873769),(128,9334881263145278742681),(132,9445746396616225120416),(134,968373436022988947),(135,85772108734599),(136,11275337793),(139,174243847637080912787470919963727712485401),(140,198092471764557110219083251720),(145,9335083936124767641753),(146,9335065917328211648665),(147,9297920205609078169724),(154,73751411801025943365296276),(155,287234733838021525000365424713),(159,67103352950413652806238343),(164,810733705034899477),(165,139103724642493),(167,198092471690878224163793977352),(168,1139516820744904852),(170,77380144799411771899830473),(171,9039904516195933970589),(177,9003051565391755419781),(178,9445840983753674293407),(179,139103724904655),(180,1085493418036633764),(181,1067476271956205724),(187,70126147047260292071727273),(188,1135026966690889852),(189,37480832969660160073408558),(190,1085469776657350801),(192,9335029888531192684697),(193,999917878961823879),(197,9335065932723052249140),(198,77380144826437215941165225),(204,702645110458204181),(206,1062975419631083653),(207,1112516666678870180),(208,1139516819939524761),(220,106390195001530327400390673),(221,15348145979623324852294),(224,126455716831366),(239,70126183868677649702387846),(240,7221260810945512785523048309915652),(244,13134536697925339521029),(245,250093509127236798688449036308),(251,15348267583411273302096),(255,9335151503315935322271),(259,8892344063958369771673),(261,1153060609338359998),(262,63777513316377),(270,8449437547608159715461),(271,10921269719483566858278),(272,77380144799410672119685280),(278,1112492474403037348),(289,77380144848956864352297136),(290,1153027618821611673),(293,9076770979996205637767),(295,15301869686),(296,1139545960756265150),(297,12483674284),(298,77378373727307819205763225),(299,1589839395522650204),(300,13134604253569890099245),(301,1085494518957662409),(302,8389574753),(303,126034501461787381667758092),(306,316950433268979310536967094332),(308,5111771392894879038909064716451988),(311,999917878961578119),(313,1569464773761402961725841537240259961799681817557314265239),(316,1139544861244244125),(318,68726389743701),(319,9445872508950931742894),(321,77380587444692400922108049),(325,113260906135695),(327,1085487370991116421),(332,7121289988698641997972),(334,128453091209503356347752489),(338,9335047910077265846336),(340,106115355779217),(342,8560329690578819547270),(352,8449622213886123122823),(353,1035941177416278183),(354,2393596711173106243296563449634854),(355,64987179224159199817810068),(356,648558482139848713),(357,19275854690057908903513061305759375380),(363,981897982156111924),(366,11363464596172608667668),(367,1085491219684073617),(369,93091014604860055328464916),(370,139103590424767),(371,9445872508951536042172),(373,77380587633872726356902081),(377,1153060609338237118),(378,846777897163456660),(383,8043649714781443809426),(384,92362802372633),(385,9335151485721332916377),(386,11437260579666835849238),(387,108505446021268330798006310),(388,604186074354943536044875063464),(390,702614874425565238),(391,574473094674898860917516206212),(413,1139543212447031489),(416,70125113998060368868745369),(418,5071206587893929989214439466221718),(419,8560320698774204096645),(420,1153056759436763291),(423,1134992872366907446),(426,77380587593330981982445756),(427,1139516820946231456),(428,11274756149),(429,35667370426229328391225366),(430,139100905914525),(434,1013398437112578076),(437,1153027619627016352),(438,42540184515161372906286351990369239209),(440,1080995317645164721),(442,1135012671898681500),(444,1135011022027219100),(445,1896085819115741252),(447,106115691282591),(452,9335138000213634588829),(453,67706081587047164143501408),(456,9335137994716411928752),(457,981897982156275784),(458,1139543209829376169),(459,130873267206016255400476704),(462,507587455961990950705516560388),(465,77380587593330981445533873),(469,68727060881509),(474,1387141674270367764),(481,11437445230550093045801),(482,76473561146694288360972489),(483,140751515803838),(484,32039670540121858879045636),(485,9445746396616225120464),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(491,13134644785966536564809),(493,9445602263833815359648),(495,1387138925356941332),(500,112163609419908),(501,125357748953220),(502,125358017388676),(504,1139543212782207150),(507,83570803507253),(509,1044962122311262409),(516,609136323133350497794323972231),(518,963883583378350214),(519,1035941177416278150),(520,1035945575865442438),(522,586846752337671729101654270020),(523,13134604254669603110948),(525,8781695141207319584934),(526,8560118009301034123397),(537,1616836251590639684),(541,42540427923886075169490126535176470684),(543,112709740839044),(545,8302030241949530955840),(546,113809252466820),(548,633901773896676373164203933905),(549,120406322233476),(550,7084410015749225414812),(551,9445872477612233072813),(553,120410953269398),(554,130302598054029),(564,1040455223679312073),(566,13208400238163494838351),(567,1040457421158785193),(568,1135039063399170237),(569,1071983720276877513),(570,65289927187903518518485139),(576,1004420378071195782),(588,126035128889805808591347785),(594,1013429776952729733),(602,1080987069898621072),(603,1139545961830031567),(605,8191322753158112985223),(606,72240106916522971331068040),(607,1753207),(608,9224480049371601682607),(612,1139543211305771167),(613,2231320093208266026723795857096726),(615,1531274456545656852),(618,12544348975607361216585),(619,58337607600936671668781172),(621,126035239624311246548402236),(622,1139534413736255641),(623,2596440612436604691929739217338390),(624,8523409190179820527769),(625,1153060608667254972),(630,8301904131263621701780),(633,999917878962077846),(636,1013428127551529110),(644,250093509754502660037707898900),(645,58337533764408135539343493),(646,12544240880419607224340),(656,77380587606848379209236637),(657,9445859000900963131591),(661,77380144830928721678827695),(662,8621046651157975999391358970568708),(671,1135030266232406171),(673,8043649699386536173714),(675,138553499295900),(678,348491185633614272747026863485177120096416),(679,72845750530553640209686664),(680,1153058959735447742),(686,76473561187226685007274180),(688,5704704053),(689,76473007712831480009490497),(696,1008928926440464542),(698,1013429776953188485),(700,9445858998152788189403),(702,2596428236360868531541610613571616),(706,58337349301477045922070652),(707,9445872513900344877244),(709,564567459035597412695129890952),(711,70377133244471),(714,9445746394416597770400),(721,702608274738290709),(725,15436906723),(726,9076811512392852250822),(727,864796144500588702),(728,633901773084934039686385827993),(729,9334881263145949929620),(731,98966247579705),(737,9445872511699845095611),(740,1062977070777794724),(743,140753462083795),(745,6912909368),(746,124809201172684),(747,131956428775489),(748,810718309590663233),(749,1076488417469587590),(750,8855198339041673674776),(751,9445872510601273245915),(752,1139544861647274177),(756,1071984270166769830),(769,98967322034233),(771,77380144799411770624311449),(772,138554572284001),(773,12080554068),(774,1008926177124515936),(775,869278299288141848),(776,1139534415615606868),(777,105015844151468),(778,17247944789),(781,64878971117593),(783,711654512695975969),(794,1135039063399366828),(795,1080994217999302828),(796,1135039063399170220),(797,1135037413527748780),(799,1139534415614607388),(801,74357830281905344760897734),(805,56630553616409),(809,1080995317645164718),(811,86867257270295),(812,8523413684433733386406),(814,10201079865),(815,111225898279995991260733488),(819,1076480171736342663),(822,8892235973167320187033),(829,11437508280944943357974),(831,77380144655278989490069657),(833,77380144655278989490167977),(844,73751596286481079238762665),(849,6912671797),(870,9076901588234093125830),(890,1048632),(891,13208332681418425950249),(892,1080973868241920017),(893,105565935476894),(894,1013428127752831126),(895,11274821689),(901,74357940935341590908985522),(903,72543592885147574157189217),(904,864774699258216501),(905,105565196328985),(910,309521886043722871594081992733),(912,574469467897426504581775507590),(917,972895731106570438),(918,5192915901399372249449101197197466),(919,1080969473886789656),(924,702607724915138581),(925,77379554490089514531938505),(930,140753462083774),(931,7919378485),(941,74357719601440902301991080),(952,309510702520548154450635014173),(953,3481897),(954,76473413563732300138209486),(955,103914654621847),(956,688181),(957,7748447747163028619411),(958,13134604257418382303300),(959,139101107060823),(960,37783101282034714451451940),(961,3383607),(962,3514653),(963,11843386218203490943024),(964,633901471333153050184327233708),(965,77380587593335931865243849),(966,3547409),(967,684612022331670583),(968,633901773896676373163666931885),(971,9076798003793396162695),(972,93391585839274183843061782),(973,1040449724912705683),(974,2793757),(975,833250047998459944),(976,3547421),(977,5192923324204974725048292477231188),(979,10810269458237556883522),(982,129662016957052695238410269),(983,3547433),(984,98959872131097),(987,9298059812248247607377),(988,105557411700761),(990,2531609),(994,3547445),(995,74357940935341591244529842),(998,112163609419925),(999,3547447),(1002,77379554359465331444269213),(1005,1085494517279801510),(1009,3481929),(1010,3514697),(1011,9002961468658854166676),(1014,1026900988382969956),(1017,8590901333),(1018,3121493),(1020,3514709),(1022,138546787065881),(1024,1013428677844287638),(1026,77380587521266241387438240),(1028,65289410719601851297374341),(1029,80273342496852),(1033,316946806270182059611221524512),(1034,3514721),(1035,864771401797632064),(1039,8590884919),(1040,3481957),(1043,21270183535851542844617151759216427081),(1045,604180027954741832651149353093),(1046,3481959),(1052,8560329705974398263431),(1053,3481969),(1057,1134987379439861884),(1058,1080944183911415920),(1059,981902380337037398),(1061,80273342496822),(1062,1035908187637710950),(1063,684627416702812184),(1065,1008886589873487968),(1069,12885368873),(1072,138551351058545),(1076,1139534415481462938),(1077,8389574769),(1085,9445818460806728720560),(1090,1108005919353659542),(1099,9335065917328211706009),(1102,132506655170726),(1107,64878971461697),(1112,132506655170758),(1123,1139514613868970012),(1127,8590368793),(1128,6912647193),(1129,563014832392773688),(1130,77380144857966262831538351),(1131,139104396042430),(1132,74357719556396108056346774),(1134,77380144799410671112683673),(1135,131957302001805),(1136,8389066807),(1141,9076798003793396162710),(1142,9335083931726922555552),(1147,68727396507704),(1152,990898029215531060),(1153,8892362091551219982469),(1165,9482765963555997745204),(1174,77380587507742246755000478),(1178,77380144857964065217847501),(1189,531488534214221880),(1192,633901773896676373164203933900),(1193,8191327264457945718919),(1194,9261130317297867784340),(1195,72846340934460285912645768),(1196,8449437547607555735699),(1197,13171430182774224076873),(1198,64878971199541),(1200,72846082639502610793832584),(1201,70374583181365),(1202,1867893),(1203,65289410679057909309161607),(1205,9003096605238333579460),(1206,12080128057),(1217,76472860125379091734855782),(1223,12953575596),(1229,77379554463061318557016224),(1233,106115557138606),(1236,106115557081245),(1241,105015844151461),(1243,1612345298226036774),(1245,139101174472878),(1247,139100905971886),(1248,3416421),(1249,292179541232660548004851425302),(1250,3416445),(1251,174245343444566197243692767159547836235798),(1252,837758051981418645),(1254,1085473625417883808),(1255,999917878962176150),(1256,972895731106177177),(1258,689133764974641182),(1261,2596457951153752811172501671084112),(1262,1067421288924741716),(1264,65289115531152180200521864),(1265,13208400242012121243718),(1266,1139544860908855484),(1268,1139541563112169662),(1269,869283249036984350),(1271,1139543211641372853),(1272,139102986444981),(1273,9335160519309470924981),(1274,9445818460806795878576),(1275,4990042282019735149658621567631494),(1276,8302034753247350628512),(1278,77378373754333815486283921),(1280,977365238222078024),(1281,15100870713),(1284,3416405),(1285,2596435660676447550407540109213716),(1288,833201119059836952),(1289,1013428127148458119),(1290,70376663482421),(1292,9076811512392851906713),(1293,240188780772708476631948460052),(1296,1153060609204256956),(1297,9445602263833815285905),(1298,139104396026076),(1299,7969862734086948462728),(1300,1139544861244620988),(1301,5704712247),(1304,106115355779241),(1305,106115691282516),(1307,77380587633869974691815598),(1308,1108018014384038060),(1309,1153060608666992819),(1310,139104663273524),(1311,9445818463007362384041),(1313,68009198656824039009681556),(1314,64878971592801),(1315,77380144655278989490192553),(1316,968384434159108228),(1317,132504104681649),(1318,9445872513898734166197),(1319,9445602261634255151257),(1320,8590385205),(1321,64878770167905),(1322,77380587615845131224563870),(1323,9445872513898734067869),(1324,1139543209829458101),(1325,689132662241525788),(1326,833250047327371304),(1327,8560262140434176327816),(1328,132506654875825),(1329,3416373),(1330,9445872508949925167261),(1331,8590901349),(1333,8043748802220925706372),(1336,70376663556149),(1337,128150748948012475185659933),(1338,2596435660676373731903298160820244),(1339,6641553030194527731764),(1340,725163659089313856),(1341,7895931627206777421888),(1342,72846340790327503502999688),(1343,725165861937872960),(1345,70376663719992),(1346,9445872506202152755387),(1347,76472860125378542650794137),(1348,3383655),(1349,9335052421375286984858),(1351,77380587521269540660576461),(1352,9445746394416664535193),(1353,4381478367606713826228097866858628),(1356,9224371956933029240979),(1357,1013428677843796115),(1359,8560158544446727987336),(1361,77380587633871626241040558),(1362,2287643992258964013076),(1366,871548476862227120910103715857),(1367,129661574212671980068962324),(1368,316941969902744242801281859592),(1369,1153060609338491102),(1370,63778587058217),(1371,1013429776953188487),(1372,58337607600936672474423449),(1373,4612122919274463854624),(1375,2596457951153752739105010149195808),(1376,73753182900152593737392292),(1380,93696104730989123407880230),(1382,609136020754362200886062203080),(1383,1040433780048076967),(1384,76473634987712128990462130),(1387,8412616123095850721344),(1388,1080989263283986486),(1389,106390084321065885143474208),(1390,633898146676441616215547707565),(1391,9445818464106941382829),(1393,16845750444),(1395,12544240884268099321929),(1396,810733700538114069),(1397,58490737831276090447835897886950522912),(1398,8412616116498780954676),(1399,1026930671908069430),(1400,125357748953253),(1401,68727396376661),(1402,58337349301477045585756184),(1403,12101573072442572193800),(1404,9003056068993060470853),(1405,38690238449674296438202388),(1406,8590467113),(1408,1013428126611865759),(1409,130869356172006858332340249),(1411,198092471690878224163793960968),(1412,900799097895395409),(1413,13134536697924198768681),(1414,8449478083853298245780),(1416,1153060609338491070),(1419,9076870067985174544455),(1422,9445818464106941358256),(1426,1135006070063661121),(1427,106115691421877),(1428,531488535287963704),(1429,12544348966810663755796),(1430,9076870068535266394247),(1431,5192891141994123632034088530215056),(1432,869283249036984348),(1435,869298644079460476),(1437,9445859000901164318879),(1441,9445602263833815384224),(1442,73752887558569537844977832),(1447,77380144799408473029337248),(1452,846777897163235461),(1453,9076811512942943682758),(1454,75566940564452161588019367),(1459,2064501),(1460,105014636109975),(1461,12080062505),(1463,8590884951),(1467,1153058960070918207),(1468,138554572283969),(1470,58337681405931763062980724),(1471,68727396532321),(1472,9261364533069014925476),(1473,2596457951153752788644606385995844),(1474,9445804949457486725286),(1477,1022418282630906004),(1478,77380587570812985120686244),(1479,9445859000898815402159),(1481,77380144857962415681773744),(1482,9298185943824139460677),(1485,1013428677844189334),(1486,8892371100950437871782),(1487,16913301621),(1488,1085491220020134095),(1489,15302295669),(1490,9445602261634255282336),(1492,102762421323924269040902169),(1493,227806659411186194648897060872),(1494,1080994217999442085),(1496,9076766473646993752159),(1497,9261373529272213880982),(1500,8590270489),(1501,1153060607727689918),(1502,106115690315806),(1503,1080994217999442092),(1504,19275672131033363205785930835484155924),(1506,139102650900639),(1509,972895731106570441),(1510,981897982156210240),(1512,8590467097),(1513,7584096312),(1514,119860593524820),(1515,1126030763626258622),(1516,65289115463598735545761925),(1517,1139544861982597308),(1518,1026920227353051192),(1519,1013428127148531847),(1520,1139545961830138078),(1521,1139543211775811774),(1523,70126110225834137407889544),(1524,7785308216),(1525,7785472056),(1526,7785087031),(1527,141300197097568),(1529,7919673400),(1530,864756005345951797),(1531,6778454071),(1533,122609975345182),(1534,138547122937940),(1535,9445818460808339390640),(1536,13134604257418516668484),(1537,1153060608667033781),(1538,141304223629376),(1539,141295566585920),(1540,1153054011261960382),(1541,576525631274541097),(1542,8590884967),(1543,6510092344),(1544,108312969494662),(1545,8892371097102147199144),(1551,138551351058529),(1552,1008928926910218396),(1553,9445872510601608528045),(1556,13208364209366676987945),(1557,139104395632813),(1559,16576839736),(1563,4990022473165680938117542937026706),(1567,8523395679932774531204),(1568,19275672131033363205785930835484188697),(1571,9261364504478491115668),(1572,1134960438653132854),(1573,15348127970173423058976),(1574,15385107034410947723332),(1575,1080983771162443888),(1576,70126110225834137407783044),(1578,1589821251701473300),(1579,8560262142083443769477),(1581,77380587588827933520355534),(1583,8449455565305607004329),(1584,9445859000902238060719),(1586,7895918079571503816727),(1587,85770296369245),(1588,120411020517574),(1589,8590884947),(1590,8590942324),(1591,125352916467768),(1593,77379554490087314904653984),(1594,1071984270166999238),(1595,65289410679069454651039877),(1598,15385161086953331589180),(1600,12101519022649973981192),(1602,35893212823729801220216850032530473104),(1603,1044961020786016365),(1604,77380144830940816776732848),(1605,1139545961628442814),(1606,7785431306752970793092),(1607,8590778453),(1611,1589841045595455580),(1613,63779258507319),(1614,73753367372096930460377261),(1615,8590958710),(1616,64878971199543),(1617,11274756136),(1619,77380144848956865694474416),(1620,12544240884268099248148),(1623,77380144799411771564171424),(1625,576525631274541081),(1631,68727396507749),(1633,12416106612),(1634,1153054010657718447),(1635,7785078809),(1636,981897982155882520),(1638,64878971117609),(1642,68725986754615),(1643,8389402679),(1647,7919280153),(1648,7785078825),(1651,131957436235919),(1652,64878971002905),(1653,522479683544481847),(1655,70376529338423),(1656,7583834168),(1659,1153058959735447774),(1660,8590467127),(1663,64878971199513),(1664,8781695141208057897161),(1666,1139543210634780829),(1667,7919542328),(1668,64878971199529),(1669,981888633220071579),(1674,1153052361591742654),(1675,1153054010859184318),(1676,1031430430090764457),(1677,6778445865),(1678,69218973103236599478550661),(1679,70376529256473),(1680,70375522631735),(1681,1048659),(1682,5704704025),(1684,70374448881689),(1687,9076770979996205965462),(1688,5192923328738667914020240177209492),(1690,13208945181965079560262),(1691,1153056210285240527),(1692,9076798002144061571207),(1699,77380476935390587122335950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2045150 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c42248347120d 0x1b6c34d86a7084a 0x112c4c088eb09e6 0x11a43ab8159031e) (w 0x25ec4c2886917be 0x7143bf87031272 0x1e8c254859d0392 0x2ca21a3c5310b36)) (q (w 0x1b0444689910656 0x67c0fe844a8f47 0x13cc210842511d6 0x1b6459d419f97be) (w 0x67c49d87a30f4b 0x7143bf84a90892 0x63c0ac859b068e 0x6fc0ad83730326))) (q (q (w 0x1c94138859d0392 0x67e38185310e52 0x6fe3608cff1119 0x1bac161829504a5) (w 0xb0e22388eb09e6 0x6fe49d87a5037d 0x12cc33786650586 0x63c0c98191033e)) (q (w 0x1dfc220844702b6 0x71c1a381c9038a 0x1ca4138859b0b3a 0x56e38185310e4a) (w 0x1c0c0ad81ff0a39 0x13d40df415b8a62 0x1a8428e818f0326 0x1dfc1a3815b0d36)))) (q (q (q (w 0x167438181c9038a 0x1d5c637415b8a62 0x9cc475418f9322 0x1a8428e818f0323) (w 0x5c22089510d36 0x63e3818a570b6e 0x1ca40ba88690f45 0x5c381818f0da2)) (q (w 0x166c25581db0952 0x56c298859d071e 0x5d443484be831f 0x64467889908327) (w 0x64c39486a10a3a 0x295c2db818f0db2 0x1674381844103b6 0x12ac254801702b6))) (q (q (w 0x63e1c785310b36 0x27241b982ed0285 0x11243c8833f0b96 0x108421284270e52) (w 0x13d4279869b0d4e 0x1104261886904e6 0x166c254815b0e06 0x646298859d039a)) (q (w 0xdcc0738a030ddd 0x11243c8833f02ba 0xe3c34d86d90e52 0x10d2073c9910eae) (w 0x16ec5c584110272 0xdcc2d485b90b7a 0x1c9422487910d72 0x1c0c22084470e52))))) (q (q (q (q (w 0x242452889228273 0x64e3ab80170da6 0x57416880090271 0x1e4419f83731392) (w 0x146438184410e52 0x1c0c22080e70326 0x7341c786c10a62 0x39e25480171322)) (q (w 0x48c50187870731 0xd3430b85c306e6 0x1ca439284490f22 0x39c28e86a90d42) (w 0x6444c882a10eae 0x11041c7818f039a 0x12342ce81a50e06 0x166c254801702b6))) (q (q (w 0x64453d40e78a62 0x14c42ce8573150e 0x63e1cf820a8273 0xc9c0c9c4bf0de5) (w 0x22343818a4d1212 0x1b0400b85311276 0xc9c18b8880833f 0x6fc3d8887e837f)) (q (w 0x71e2348c5a838b 0x111c0738139033e 0x14c42cd84a9002e 0x39c0e3886e81cf) (w 0x166c22384a90956 0x103a073c0170a62 0x1ddc0ae84f30012 0x34e42074139867e)))) (q (q (q (w 0x1ca434d8acc833f 0x21a467b81398272 0x12cc0e6815b0986 0x111c2cd859d03aa) (w 0x39c22085310e06 0x7fe5f5898c838f 0x24ec25f8ca11245 0x5c2988a87038e)) (q (w 0x30dc47541c78d82 0x21a40ba87290d36 0x2a640ad859d0986 0x2aca138c5310e06) (w 0xcac3608389185e 0x9c400b888d1276 0x71c0ad859d03b6 0x9ce298859b095e))) (q (q (w 0x23ac69c80b90215 0x130c43481390dd6 0x56c223888d0587 0x74438180e7002e) (w 0x71c298859d04e6 0x1c0c22382c285db 0x14c42ce81d102b6 0x14c1ec8b068587)) (q (w 0x262c484832712e2 0x52417682c310de 0x12bc1398a4d03a2 0x16740d2870301f6) (w 0x5c298859b091a 0x2f42139c0e7038e 0x22344c882ed8eae 0x18da1a3c0171276)))))) (q (q (q (q (q (w 0x1ca427182490da2 0x23ac05c877702ba 0x130c43481390dd6 0x12cc0ec81cf068e) (w 0x111c07381c704e6 0x16742cd87030882 0x76a073c15b0a62 0x1b4431b84af0586)) (q (w 0x57439484e30492 0x1bac47580b90eee 0x1c0c22084470272 0x56c298859b0b3a) (w 0x71e13888690986 0x75409c8cf70965 0x130c43481c7039a 0x166c3818441088e))) (q (q (w 0x4e60ad85310b3a 0x3ec36e80c7049d 0x7540e3c4b312f6 0x16743818441088e) (w 0x4e407385310b36 0x110422381c6839f 0x1bd20e3c5310e06 0x222c4bd832b018e)) (q (w 0x73c0e381d91272 0x4e4298859d0b36 0xcfc4e4413981ce 0x23bc14e87d0838f) (w 0x158c09181cf8732 0x76c49c83730542 0x21b40d28311075a 0x280c0e741d5869a)))) (q (q (q (w 0x2341508563039f 0x21b40d281db1272 0x241c5288920811b 0x31c400897a84e3) (w 0x7540468a4d04e2 0x1ddc19f8175038e 0x56c246859d0a3a 0x112407384ab130a)) (q (w 0x4e425484410f22 0x185c394834d0b36 0x23638185310e4a 0x28520c7c18f03b5) (w 0x74452b89070e26 0x31c36e888b031e 0x71e226820a831f 0xa840e38123039d))) (q (q (w 0x63c54381cd14f2 0x1aa4261897b018e 0x1e441a68617011a 0x110439487250892) (w 0x16740d285730e06 0x26140ad886d091a 0x166c09c84a90956 0x29e2046c0e70a62)) (q (w 0x1b74063818f14e2 0x15cc3bb88eb12f6 0x28f434d815b0b3a 0x23438186a10a3a) (w 0x14c42cd81390956 0x258c4bd412381ce 0x2a1c53c81910eae 0x28f44c2859d0ae6))))) (q (q (q (q (w 0x166c09c808d0952 0x25ea0c7c0e70a62 0x57410680b911d6 0x20fc1cb87428323) (w 0x24e415087570cc2 0x222c193819103a2 0x185c31b8249031e 0x28f428e812309c6)) (q (w 0x1a6c35086bb0da2 0x12ac4368985011a 0x56c07381390952 0x16742cd81a5091a) (w 0x23629887030882 0x39e188841d1405 0x138a091c32b0f71 0x56e314813986ce))) (q (q (w 0x63e48380171211 0x646436805312dd 0x8a0e3c0171015 0x11ac2718b8d06ce) (w 0x1db424f83e10c5a 0x73e2ac873a8047 0x138c26986170ef9 0x13420eaca091382)) (q (w 0x1b043d58a0917d2 0x8e29b8022841b 0x9c627e855918e5 0x9ce423801717a9) (w 0x3960728075028d 0x1bac27886b30bd5 0xa8635984f0853b 0x11f4018c6e90061)))) (q (q (q (w 0x39400385590b42 0x1db4642810501fe 0x14ec29b84ff03ae 0x2c20740e58a62) (w 0x308c32942c388f2 0xe141cd847d0d42 0x2eec01884f1131e 0x1684161876d0dd2)) (q (w 0x14dc27f81d70eda 0x3962ad80e50a62 0x1c1e783d116b5 0x14dc27f800b001a) (w 0x59c07286eb0a62 0x13fc0eb810901ca 0x75c08440e58eda 0x13c2084c76d09fe))) (q (q (w 0xb0e1e783d10dd2 0x1604252800b001a 0x14c429b84ff093a 0x75c2ad85a0868f) (w 0x3921b3c76d09fe 0x3961b38109068e 0x3942d8833111d9 0x232072c76d03ae)) (q (w 0x137407241098aa6 0xd1e34d86cc81cb 0x29ac1b3c6e90b59 0x1c006800b07a2) (w 0x424072880504e2 0x3963b681d709fe 0x2eca138c6c10c15 0xc08543738d4a))))))) (q (q (q (q (q (q (w 0x1c6c33e871e8713 0x19342028c74872f 0x1ba42ad82508733 0x22c4024889c84a3) (w 0x1aac35b84f08737 0xf3c1e884f0875b 0x10761be82508823 0x108649180171241)) (q (w 0x109649c80171275 0x25f21c5c0650715 0x268c09a4427802e 0x1a4c2864135865e) (w 0x159416b44498a12 0x92c390449d8ad2 0x1bac3cd8501085e 0x13fc2d0424b87fe))) (q (q (w 0x12ae2ad8030894b 0xfce23683f30831 0x1066380875d00a1 0x1ba4242848911b1) (w 0x103a236c56b0346 0x348c268448588f2 0x1d9c2ad84a4895f 0x149424c81f6894b)) (q (w 0x31542bb41f7891e 0x1126065844889a7 0xb343dd852d0f81 0x1466360880a8a1b) (w 0x14b629780911655 0x14b22accd2315cd 0x1b04257452d9a46 0x15ae5e8884e8ac7)))) (q (q (q (w 0x15aa2c0c56d09f5 0x156c20884ff0eae 0x1c3c37a456b8dd2 0x11141c7856b0c1a) (w 0x15ae32a844b087e 0x15ae2b583191095 0x16b61dd89b30781 0x212a28cc5190dd9)) (q (w 0x18343aa85190dbe 0x10fc222855b0a33 0x13fc28c45b18896 0xf441e785b109e2) (w 0x1ba421f844b088a 0x16e618f884a8a33 0x146637a8519109e 0x13fc2ddcbc50215))) (q (q (w 0x1d543a6860d1086 0x16c427884fb0a32 0x112c2b58bcd0dd2 0xf4421f8445079e) (w 0x14640e388468a33 0x71e225843f088a 0x6ea28cc6c7104d 0x34e20ddc48f0932)) (q (w 0x75c4fc456b8aa6 0x1c241b68c748b63 0x19042fa86ad0e0e 0xdda1b6c76319ee) (w 0x16f619e8247070a 0x4da046c75f0119 0x4de347868d0cfa 0xc6449145c38e2e))))) (q (q (q (q (w 0x18b61a887708c17 0x28244e080b70999 0x101432140b78d96 0x2ac23f80a08c6f) (w 0xf7c07587988c87 0x13ca062c0c5064e 0xb1a1efc483090e 0x169c0f546618666)) (q (w 0x154c47541eb83ce 0x1a4434b808a8aa7 0x18b4347871c8117 0x11c2045c3270116) (w 0x1d8c5ff462d86c6 0x90e31582428cdf 0x13da301c6030de5 0xfe4003467d81fe))) (q (q (w 0x116416b468f94d6 0x27223dc50f08f6 0x2cbc3a046918526 0x41407f800e8d2f) (w 0x20dc3468c4c8d4f 0x1864362865b13b6 0x1a360ca85a08cb7 0x2d3c0c5822105ad)) (q (w 0x128c16b42218212 0x6b40a746a98936 0xdc41dc414f8926 0x2e9412a41ad8e82) (w 0x4dc28c42558396 0x1b7c5b58d06826f 0x2fac487437191fa 0x1b362508c888a33)))) (q (q (q (w 0xe8e15589bb0745 0x25aa31bc6eb0c6d 0x1e5c20747038c46 0x1224348470f98d2) (w 0x1c4e00b89068d23 0x2aca38bc4ff031d 0x1d2c3a789170dd2 0x1c7613886ec8e37)) (q (w 0x11ec018471f8dbe 0x1c72018c18f08fa 0x11f4018890b0e36 0x23f2018c47b031e) (w 0xc601887218dbe 0x23f239dc31f0de9 0x864336471f8e3e 0x74c258809b0976))) (q (q (w 0xdc4472879f0782 0x1ba43208027178a 0x245447f866b0c92 0x1d2c3aa87590e36) (w 0x241c22c818f08f6 0x1c7c018818b1216 0xdf45e088b68cdb 0x1ba41058bc5063e)) (q (w 0x1d2c3ac88fd11fe 0x1cec47e471b831e 0x21fc0a481b30e36 0x9c448588a10cda) (w 0xb5c0c58535120e 0x116423d851f0062 0x22c41cd840c8063 0x1af440f88fc881b)))))) (q (q (q (q (q (w 0xc448b89150e9a 0x1aa42898cf68cdb 0x11ee336847b0b26 0x242a289c76519ed) (w 0xc423d891704ba 0x2dfc485447b8e42 0x24522c9c6bd0952 0x1b6c2c9866d90d6)) (q (w 0xc448b847b121e 0xc464f89168b27 0x1dc623d890f0db6 0x31a4288856b0909) (w 0x242c2c686a90dd2 0xc448b87710e9e 0x1b6c336859308f6 0xc448b847b121e))) (q (q (w 0x11ee2e7872a8063 0x11ea018c031031d 0x158a23cc47d08f2 0x125455640918122) (w 0x1dac4dd835488f7 0x246c27e8108890b 0x1762288c18f1216 0x1d642b1c8fd0dbe)) (q (w 0x9bc083800e8b1b 0x81c24384f903b6 0x12a434782d7086e 0x13e40c5400f89fa) (w 0x1632083c18f01f6 0x23fc083890b04e2 0x3dc15e86a70e0a 0x76e310818f033a)))) (q (q (q (w 0x1c8408388a71215 0x240c4a5890a820f 0x1c8437f81070d4e 0x1dac1d14107831e) (w 0xc243568106840f 0x17e431086d103b6 0x41e10388ff04e2 0x1b4418485a90a31)) (q (w 0x16dc13885f90c42 0x76e10388ff020e 0x3ec184cc0f1215 0x14dc00786708747) (w 0x144427e82210a76 0x19540c7890b1236 0x1c141d18c0f0062 0x76c0ce82bf01ee))) (q (q (w 0x81c47f81070b6e 0xc22007c5f90c42 0x3de4b6800f0722 0x14ac16b80310bbd) (w 0x1dac24286cd0cf2 0x17e400780f711fe 0x243a007c6d10c42 0xbca07bc6db0bc2)) (q (w 0xbaa083c6e905ca 0x243a0cec7610dd2 0xf142d481db981a 0x9c4380819d093a) (w 0x2454368818f0eaa 0x331a110c8ff001e 0x23f443f82eb84e2 0x242c184c0e505e7))))) (q (q (q (q (w 0x88647f818f0442 0x8c084810705ad 0x23fc0c784fd0eda 0x41a011c2210bfa) (w 0x1b6c38e43918ec2 0x1d5411085ef121e 0x3c48a80231216 0xab40b181c68047)) (q (w 0x114c35c80450176 0x19341e282d70986 0x11cc2d485ef0bce 0x3c48a86d107fe) (w 0x58e380818f0dd2 0x1bba110c96d0045 0x8c3ab822104e2 0x243c36d800f122a))) (q (q (w 0x2e8c2b1400f82c6 0x1dd2011c757001e 0x1c8452941638ab6 0xab60338c8c8443) (w 0x24321d1c96d181d 0x21fa110c00f0442 0x242c07288fd198e 0x3c5d1818f0442)) (q (w 0x2432011c02311fe 0x1ba45f0422194a6 0x13f40c5859a878b 0x63c485891b0952) (w 0x23fa239c023122a 0x121e5e28485914e 0x243c36d800f1746 0x63c1fc847307fe)))) (q (q (q (w 0x20ba27cc18f0ada 0x23fc4f187590f5a 0x17fc3c580810c7a 0x1b6c1f7800f121a) (w 0x12840c783ff121e 0x144601189150c4e 0x1d74288837111c9 0x23fa288c023122a)) (q (w 0x228468283a38746 0x242c48381b10a22 0x63c2a4855b093a 0x22dc4318023122a) (w 0x2e8c45344f989f2 0x3c1ff890f0db6 0x63c1fc84f908e6 0x23942ff80808a23))) (q (q (w 0x138c68d80310103 0x1ba451c80270c52 0x144447f876b11fa 0x2454007890d09f2) (w 0x239227cc18f0046 0x28e401985ff1a36 0x1d6447f88fd0dd2 0x12b4007890d0e96)) (q (w 0x11cc011891509f2 0x2e8c376818f07f2 0xffc48786db001e 0x330c0564033831e) (w 0x185c3a58678815b 0x20a44e08c010dda 0x1b6c0568205136e 0xf5415f85ff095a)))))))) (q (q (q (q (q (q (q (w 0x24342ff806f0872 0x243c1f7800f1746 0x245427c84ad07fe 0x63c01984e70046) (w 0x23941b889068067 0x156c23940338066 0x63c48586e9096e 0x180a056c023122a)) (q (w 0x10c421782ad0bfe 0x13c416b84c508be 0xcc0078ba318d2 0x243c36d818f0dd2) (w 0x24543ae870119ee 0x1bb21fcc0310046 0x140443f81490e36 0x2e8c28f890707f2))) (q (q (w 0x243c36d818f015a 0x24543ae870119ee 0x1bca1fcc00f0046 0xd1c280887f0f62) (w 0x22840d583f91546 0x2b4019800f1746 0x63c1e28be30522 0x1c0467b890f0db6)) (q (w 0xce01189150eba 0x1484271815707e1 0xd7453282d70a6a 0xcc24388b682af) (w 0xa4448786db02ae 0x2e8c5f183c519ee 0x1c040c780ad001e 0xce01189150eba)))) (q (q (q (w 0x8c48a83710101 0x1e2c32081da8103 0x24543ae800f1746 0x17fc088400f8046) (w 0x20447f8759001e 0x12742508627120e 0x8c48a818f0066 0x191c1e2400f815a)) (q (w 0x8c48a800f031e 0x3e007818f0ad2 0x8e32385690789 0x166a019c5ed0c6d) (w 0x62c2ad808d0d52 0x2063ae818f0e2e 0x189c27180270745 0x138c0138484815b))) (q (q (w 0xd2412986290223 0x2a8c35086e91516 0x63c1e2864917c6 0x1c0467b890f0db6) (w 0x189c08841578eba 0x243c36d815705ae 0x1c040c786e919ee 0x2b424e41118eba)) (q (w 0x63c3748ba30222 0x2b6040890b0eba 0x15ec4078a090ab1 0xaf439e86748223) (w 0xdc401388e50cfe 0x6ac088875911fe 0x22dc313853d1142 0x24142a4856d093a))))) (q (q (q (q (w 0x1d740c786e9001e 0x13c2088c0310a3e 0x278a096c4fb025a 0x124409683ef0866) (w 0xa0c1ed86a110c6 0x28e4472879f1846 0x1ba447f8371004e 0xf1431e800f120a)) (q (w 0x33dc48786db031e 0x1b6c453875d0e02 0x2bb40888cf7121e 0x242c0568031120e) (w 0x3c380875d0102 0x1672007cba3121a 0x3a018c5a10062 0x1ba451c400f8046))) (q (q (w 0x2040138c228103 0xc2056c76b0dd2 0x351a088c55b0ece 0x1d9460441578e0e) (w 0x2a8c1488ab28317 0x1d22141c7010e86 0x28f216bc4e709d6 0x2894141896512ba)) (q (w 0x8c2ad86e90c22 0x25f44c280c712f6 0x1d443ac8757130e 0xfa21b8c6db0e96) (w 0x3142012c02508c6 0xe8e03883ff0bee 0x184a1e2c10313c1 0x42a131c33d04c6)))) (q (q (q (w 0x156c2788b9b098a 0x131c38543f18dd2 0x10be36a8c9c87f3 0x2b42219c1c71089) (w 0xf9c2e644638986 0x2642239c6d503fa 0x251a242c985002e 0x24ea243c86116f2)) (q (w 0x2232263c9910eae 0x10d2273c88b002e 0xf3c1e684330be6 0x4e6319813889d7) (w 0x7f417c82d1038d 0x23a227cc2f50daa 0xdb649e894706da 0x142a046c5550119))) (q (q (w 0xc4c008450b8492 0x14461af86988023 0x308a076c31b01d9 0x75c252431b8eba) (w 0x73e27e81ce894b 0x1b3228cc4c30ad5 0x131433e45218bf2 0x11e62b484788a57)) (q (w 0x337a1aac76b06a9 0x1d4c0fb453b8dca 0xc8e191844883ef 0x2da000c2cd0001) (w 0x1b8c1ad40b787b2 0x14e029814e86b7 0xdd20a7c6cb0b85 0x6a403e43758876)))))) (q (q (q (q (q (w 0x10ee254866e80fb 0x112644d874d1131 0x181a2acc3ef1161 0x1c0a2b1c76f03ae) (w 0x1c1c2bc456b87c2 0x143c46e45798ec6 0x158e3b781d70ac6 0x17922c6ca610cdd)) (q (w 0x1b9c3568ae30502 0x122e24d848a8503 0x2a422c9c0070865 0x1b2417045b78ec6) (w 0x172a170c2cd062a 0xa622e1c5ef07ca 0x2e0402845d981b6 0x177e368876b0c42))) (q (q (w 0x179e374855b1a71 0x17be4c380171325 0x11e42d0460389fe 0x167422c85a08c23) (w 0x67e0cf83468c6f 0x5e232ac693155d 0x324000466d8946 0x1dcc3e48a6305c6)) (q (w 0x618587cb105a 0x14243fd86951605 0x32606581e70646 0x54e0a985330a39) (w 0x7d468c8a310471 0x3744984323865e 0x51c0eb894901bb 0xb12284c60301b6)))) (q (q (q (w 0xefa162c2090dc6 0x263a299c2bd066a 0x1d9451f818d0c4a 0xf74286418d857a) (w 0x159c22e817887bb 0x24c05081a30152 0x2a63b28bfe8127 0x117608280ff1085)) (q (w 0x24c2286c9cd0c11 0x25244c386c119de 0x19f6509899e8c07 0x2f9c2ff89b514a6) (w 0x1b7c03881f5134e 0x35442184011262 0x5c4c9845d0a02 0x340233fc0db130e))) (q (q (w 0x77c62b82410cd6 0x1824376466b8bfe 0x1a564c386df0d82 0x17fc33583ff03bd) (w 0x7cc4cf8b8b0d2a 0x41422e85091262 0x264c28083330cc2 0x77e0388987002e)) (q (w 0x210c33e86951261 0x264c06d845d01aa 0x134a330c987002e 0xaf424683d5183e) (w 0x90421b84350a4e 0x19844b085ff133e 0x22d406080710666 0x1004279854901b2))))) (q (q (q (q (w 0x117428080d51086 0x261c00b899301b6 0x180a0efc1df0cfe 0x1a7462344d3983e) (w 0x301c64d89308cc3 0x156c4cf84d3071e 0x1ba436087410e92 0x19ae4c380171326)) (q (w 0x19f63a583a10c05 0x267c269839f06d5 0x19ac33e873f0ab6 0x261c00b89930dd2) (w 0x19fe35087e68cfb 0x134c59b83af0979 0x210c0a38509133e 0xbd4330867d024e))) (q (q (w 0x582284c9870666 0x273c19f81750a2e 0x142407f877b08ea 0x261c00b899313a2) (w 0x5d6199867f05ea 0xcfe37686df1261 0x307a284c9870d82 0xccc284850d8a1a)) (q (w 0xebc25e866a8cfb 0x19842698b37073e 0x4ec19982f50cfa 0x5d427f899f0cfa) (w 0x5d64c380171326 0x263c2b28d0b0d05 0x18240e181cb0102 0x7b4284874b183e)))) (q (q (q (w 0x210c262845d0ef6 0x5c4c9817503e6 0x143419f44d3930e 0x261c360833309a6) (w 0x267c27f8800867f 0x117442184c5067e 0x5c4c9817503e6 0x2dc6254175930e)) (q (w 0x7d404089a70a92 0x5c4c981e303da 0xcfc03c8584867f 0xaf43db88b50a4e) (w 0x307c30481d30396 0x13fc0d2899f0a12 0x41402e8143027a 0x261c00b899302ea))) (q (q (w 0x5d60ef89790666 0xf545ca846f1359 0x11be3768a750db6 0x1b044da8609091e) (w 0x1b0423744d392f2 0x1edc0e9860288df 0x77c0d280c108de 0x36445a89870a4e)) (q (w 0x152450d446f82ea 0x17ec0c18b950a13 0x1edc19f8241046e 0x11bc60f81d3057a) (w 0x5c4c9852709a6 0x36445a80c10666 0x36c06a8843024e 0x25e40d281750266))))))) (q (q (q (q (q (q (w 0x261a0c1c98703be 0x267c0eb894901ba 0xe1c04940dd8306 0x21d446582bb011e) (w 0x273426981b50356 0x149c42180c10c06 0x267c28680d9116a 0x117406e814509fe)) (q (w 0x354093833301b6 0x261c00b899302ea 0x14044b3408f83be 0x3fc54d4093820a) (w 0x28ac49840dd89fe 0x23ec6708930824f 0x23e4c3808f0d82 0xf220bac3fd086d))) (q (q (w 0x346c491418383d2 0x86c18080c883bf 0x1a4c1eb81828193 0xc0625485b68307) (w 0x3dc0138a451229 0x3de3b087010e52 0x2b45ed84650939 0x882056c6e9004e)) (q (w 0x127447e819d0dbe 0x76a110c70108ca 0x1d541108a210296 0x1d8407b80ad122a) (w 0x15fa056c6e904e2 0x5f207bc4950362 0x1a7439f417d8572 0x67e350819e83b7)))) (q (q (q (w 0x203a110caf90999 0x13ea15ccadb0932 0x18f432f433f96ba 0x2b636880ac8793) (w 0x3a1ebc7650489 0x23fc48b8915015a 0x1c7c3ac874f0eaa 0xbcc38989091216)) (q (w 0xaf42fa80a8801f 0x40c1c3846c815b 0x156c27f803085e7 0x1d8c48380171212) (w 0x1c5c0074031801e 0x90401d821887fb 0xacc2fd81f10472 0x1b7c683890688bb))) (q (q (w 0x11b647f896d11fa 0xc2175c2eb11f9 0xe3c175887f14ee 0xc6007857308da) (w 0xff447f8111031d 0x23f40e2831914ee 0x163a088c00f0ae6 0x23f401889150e9a)) (q (w 0x111c0ab41c58222 0x3c184818e82af 0x33aa007c1c5122e 0x23f400788ff04e2) (w 0x3e0188111122a 0xd41038b451495 0xcc43698363112e 0x280c47b403183ae))))) (q (q (q (q (w 0x63e19889cc8223 0x2014046859504e5 0xbae3608192838b 0xff618f830992f6) (w 0x337c007446d9246 0x11b4446446f911a 0x125650182ea88db 0x264c263846d09ba)) (q (w 0x26443aa89890e9a 0x12544bd449992f6 0x12564c6833b0bea 0xc4501827117d5) (w 0x126424a846d09ba 0x182c5f9898a8063 0x98c33a44958db6 0x191c24d8745093b))) (q (q (w 0x14c429b88470abe 0x1c0407d862100a2 0x189c24e84e281f7 0x211c2518537093b) (w 0x235c2bc864102ce 0x24ec07d8495131a 0x133624c874b0062 0x248a269c18f001d)) (q (w 0x13761b5800f0146 0xed2286c0a3001d 0x23c22c2c0d106a2 0x262c26e81df83be) (w 0x13344c987511276 0x87c29044dd8e96 0xc7c5f5416982d2 0x148635e8bea843f)))) (q (q (q (w 0x16560c7800f062e 0xe6c0c58b930901 0xe6e3208a611162 0x34944468595131a) (w 0x16a42f6875a8903 0xe140ff86e70c82 0xc5c35e821b0902 0x3494446818f001e)) (q (w 0xe1422e898e831f 0x23c40c68533066a 0x248c692888d031e 0x1d4449d84dd12f6) (w 0x1d2c24c84cd1326 0x63e4d1800e831b 0xc5c1728ba30325 0x64e4918a59001e))) (q (q (w 0x14341b1805117b9 0x248c0ffc701063a 0xe54237445d91e2 0x263436d845d0342) (w 0x24ec4c9819311ae 0x6344c487590e9e 0x14320c6c4990e96 0x26240ff88f1072a)) (q (w 0xc649180310e96 0xe3c53d83fd1119 0x26443aa8923031a 0x14bc62040318062) (w 0x16320c9c31f0d7a 0x25ea0d0c4a90be6 0x6941be89230326 0x22ac1c78a7b111a)))))) (q (q (q (q (q (w 0x26240e488c303a2 0x63401889930e9e 0x7fe68c800e8327 0x1d3c53d821f1119) (w 0x264c35e818d071e 0x1ec12f43fd8062 0x187412c81e50536 0xff4491407b9382)) (q (w 0x162405681de83cb 0x26341cd818b1316 0x26244c8819303ca 0xc44c9874f0e9a) (w 0x12720c9c18d0e96 0x33dc42385890b06 0x235c2bc864102ce 0x3ec24a41df8e02))) (q (q (w 0x1d444c981df131a 0x1d644c4874b098e 0x3ee0c681931276 0x2ff20c6c363001d) (w 0x19ec37941df818e 0x79636f87930f06 0xdfc4d181fb05e9 0x102c32c42598706)) (q (w 0x16a42f6842e84bf 0x1b9c38387428537 0xe6e29389868707 0x3a1fec769151d) (w 0x15940ab442f92aa 0xb8c1ee81ea88bb 0x149426841eb859a 0x6104800085c7)))) (q (q (q (w 0x266c044803d12ad 0x1b8c00040898952 0x54a000c2cd062a 0x119462741538aae) (w 0x11be683898487bb 0x1ba444244818dbe 0x11d40498432892b 0x140c242809398ee)) (q (w 0x1266007833103ae 0x126444c831f0901 0x24a24cc9770146 0x127619885010386) (w 0x2612263cbc50c11 0xc7c26384cd9506 0x1b7c4bb849d1132 0x12644ce80a3001e))) (q (q (w 0x1824637449d890a 0xcc42808092898f 0x1b4c36a84c68127 0x2612263c31f0dbe) (w 0x143c62744dd9a52 0x11945ee8107033a 0xd8c4f287011806 0x13643a586090da6)) (q (w 0x41c28783dc8a1b 0x2794380819d17b6 0x13321eec38f180a 0xc7c28684cd8dbe) (w 0x25dc24280931132 0x28c0078499133a 0x263c571834a8a1b 0x3fc163450f84a6))))) (q (q (q (q (w 0x1004219853381aa 0x11c12081f318a2 0xc7c44c85dd0a02 0xcbc24289770902) (w 0x300a240c0a3001e 0x1d2c3048a4d02d6 0x41427983730dda 0x1d020b5c5010802)) (q (w 0x268c1cf828d0dd2 0xa6433082370766 0x5ac21980db03e6 0xcbc4ce81cb0a66) (w 0x155c30d88988aaf 0x155e35f800f0dbe 0x1afc2ab861b0bb9 0x25dc24085fd134a))) (q (q (w 0x121424c80a30dbe 0x145c47544818a1a 0x2d40af85010242 0x131c1a5889902e6) (w 0xbd411682f70d3a 0x5ac21940b5859e 0x26740e5853302d7 0x8b64d286bf065e)) (q (w 0x131c09a81730a1d 0x7cc116889903ba 0xaec1678c5f016a 0xebc1518a31055e) (w 0x25dc1978481074e 0x2674051800f0dbe 0x143424e84850932 0x18241b183dc816b)))) (q (q (q (w 0x2f7436a84dd026b 0x5ce47c831d09b2 0x8b647c831d0999 0x36c06a86c102d5) (w 0x72c4ce800f130a 0x1b5409a822c82d7 0xbd209ac00f133a 0x27c40b5822d975a)) (q (w 0x1824369836317b6 0x5ae0078331133a 0xd8c5ed822d13e1 0xc740b586ee845b) (w 0x4d44d286bf0dbe 0x2d447c81731132 0x12644ce84850a1a 0x2d64bb80a3001e))) (q (q (w 0x11ba09ac071008d 0x24ba0b5c9ab0db6 0x15140e740b5816a 0x1ce20b9c43d088e) (w 0x26320e7c00f15d2 0x90a15dc6dd0db6 0x5c4544243856e 0x5c4c043639156)) (q (w 0xd4404843dd931a 0x120651b800e88df 0x1762242c08f1135 0x17fc1a0449983f2) (w 0x127621389888683 0xc2263c68f09f5 0xfe40064031818e 0xf9e1f3800687f3))))))))) (q (q (q (q (q (q (q (q (w 0x53a266c5550705 0x186409b44dd8fea 0x152425c84f0826f 0x147c0ea44b987de) (w 0x1b2c08f8bab0f2a 0x1d4c2928136823f 0x7dc0dd84b9026f 0x14bc26e8ba88377)) (q (w 0x149415c41d58c32 0x12e63428abe8573 0x20843e186551615 0xd440688a7305ba) (w 0x60a0f3c52f03ce 0x1f8c410841f009e 0x14fc0bf404f87b2 0x14e075805282ff))) (q (q (w 0x10d42f48667086d 0xb7608284328307 0x30fa20fc64d1a29 0x110c2ce443585ba) (w 0x30fa26ec8a506ca 0x215a21ac43501fe 0x196c0a78477009e 0x18641ec81f7026e)) (q (w 0x13e24787530a4a 0x4de5118b2713f9 0x31920a7c57518ad 0x1c1e841f781de) (w 0xe4022818288ef 0x3400585928307 0x19342b48ab28a1b 0x155637c88728a7f)))) (q (q (q (w 0xfe423bc00b08ed 0x14d429e850c8aaf 0x160e0c8811c8aeb 0xfe22c4cc690a19) (w 0x127c28642d385a6 0x46c3de82e087f3 0x23041a881a7062a 0x46e16a81cf1152)) (q (w 0x12ac23c868d07bd 0x67a0e7c55b02c6 0xb8634e83470a46 0x7342a243158ab6) (w 0x111c21e859b0b42 0x143455b817487bf 0x127e374815682eb 0x351a1b0c361001d))) (q (q (w 0x1a8434e8bcb0ab6 0x7ec1af82f68a47 0x1cac2418ab28b1b 0x23ba2c9c6e90ad2) (w 0x165636f8ca31a0e 0x23ba2cec6910141 0x165447345b7802e 0x106e2f9841a8b2b)) (q (w 0x166a21dc5f30875 0x10041378ab70b16 0x23543a045198a32 0x1e9c0f0458b8c92) (w 0x5962b6816483c3 0x1c3a06cc0d9001d 0x3a2ecc4470aca 0x1a745c042d185a2))))) (q (q (q (q (w 0x16dc18e89208bbb 0x2dbc1388965012a 0x25606380170dea 0x3a0adc76b02b5) (w 0x17c40bb42718662 0x12943b3847882ef 0x7e60fc800e8663 0x3a0f6c1ed001d)) (q (w 0xbec00742f785ee 0xbe617c800e85f7 0x3a1a9c353001d 0xbf4007435f86be) (w 0xbd617a800e85fb 0x3a071c2d501c5 0x36c00740d581aa 0x16de369800e81b7))) (q (q (w 0x3a301c2d50dad 0xcbc007461d8daa 0xcce199800e865f 0x3a0f9c1f3001d) (w 0xb3c00742e985d2 0x7d60fa800e859f 0x3a0fdc1fb001d 0xb5419b41fd83fa)) (q (w 0x80e16a8202866f 0x3a177c2ef001d 0xdbc00742f185e2 0x191e513800e86df) (w 0x3a32aca9f001d 0x2d64007465991da 0x113e227800e8cb7 0x3a134c269001d)))) (q (q (q (w 0x20ac0074667937e 0x87610e800e8cd7 0xde233dcb8b001d 0xb54592437985aa) (w 0x1a0e4ac800e8cfb 0x3a346cc2b001d 0x27bc00744c98992 0x1a564f8800e8d27)) (q (w 0x3a34cca43001d 0x296400746a793e6 0x1b36586800e8d53 0x3a17fc2ff001d) (w 0x11d4007410d821a 0x38616a80e088eb 0x3a369c809001d 0x225c00740a7814e))) (q (q (w 0x13b6276800e8dab 0x3a36bc92d001d 0xb540a44047808e 0x2f605e800e8293) (w 0x3a377caf5001d 0xdac00740998132 0xd601a800e86d7 0x3a058c0b1001d)) (q (w 0xe54007415182a2 0x496092800e872b 0x3a0c0c181001d 0x35c00741018202) (w 0xdd616a837481af 0x113207ec0fd001d 0x16cc00742d585aa 0x1446288800e889b)))))) (q (q (q (q (q (w 0x3a13fc27f001d 0xa6400740d381a6 0x16ce316800e8533 0x3a239c473001d) (w 0xc8c00744f989f2 0x23e047800e8647 0x3a316c661001d 0x24c00746618cfe)) (q (w 0x1216242800e8127 0x3a12cc259001d 0x300c00744998932 0x14ce299800e8cff) (w 0x3a1a0c341001d 0xa6c0074135826a 0x8b6116800e8537 0x3a09bc137001d))) (q (q (w 0x5dc007458d8b1a 0x5de27f85d8801f 0x11b22e1c5a90b85 0x14bc237446d83ae) (w 0x248c18b809888df 0x1bd2236c46d1406 0x17220c9c46d0326 0x11b6311867908ae)) (q (w 0x1b8c10483071851 0x28841ba8666860f 0x10c41f685bf020e 0xfc4001826f02ea) (w 0x10f40e781090ab6 0x9e40b18483092e 0x1d7c37484fd0a46 0x41e12884ab0522)))) (q (q (q (w 0x5d638482cf0d71 0xbd20e7c49707f1 0x11a424f427983c6 0x156c2d08caf039e) (w 0x16f41d7829486eb 0x1d22126c24d06ee 0x19342fb829d16d2 0x1acc35784f307f6)) (q (w 0xa561ff86eb09e2 0x1a3a14ec0b5128d 0x25ea1bbc5310a6e 0x2b021f6c981012a) (w 0x173a1f8c5a90c3a 0x2e6c40083ef1a6a 0xfe63b184fd0ab6 0x108c58e8adf0c25))) (q (q (w 0x1c2427a84c70852 0x1d1439f85cf0e0e 0x31c39d44298dd2 0x294c4bf449792f6) (w 0x131e36e8985093f 0x4d449084971115 0x248224bc97b098e 0x25f4092888b0e76)) (q (w 0xe5424b897b018e 0x93e028824e824b 0x23bc24bc31d0de9 0x1ab4533897f01fa) (w 0x1dac0c686df049e 0x1154239808681fb 0x19ec0e581d306be 0x19c1f28299005a))))) (q (q (q (q (w 0xb613881fd0da6 0x125a043c1d309a5 0xce40bd424f8e9e 0x3341e1801104f6) (w 0x19fc4bf82c504a6 0x2604454863d0c92 0x2994588862700a2 0x261c38088d7004e)) (q (w 0x93c22889850eca 0x15942b4897d17aa 0xc740408a330ab6 0x1cfa008c6e9130a) (w 0x5ee37487070aca 0x9ee16683170615 0x117c35887cd05f9 0xb9c02883550bbe))) (q (q (w 0xb1630e818d0ed6 0xeb4279812b05f5 0x1aac17d42e7868e 0x156c30843558d36) (w 0xc2c0c48ac88787 0x11642d84189859a 0xee2185c55b094a 0x105a155c7650556)) (q (w 0x98c33943e59042 0x36417c44559622 0x3ec376447386de 0x18b41aa8696898f) (w 0x1b0425f84c68a47 0xcb465144c792f6 0x195c0fb89228b63 0x1d944c78a4683ef)))) (q (q (q (w 0x16fe3b28c608b7b 0x345a0cfc69b033d 0x73c2cd45df8ec6 0x9422f817e839f) (w 0x1284125417f8a8e 0x96c2b486b30baa 0x14046098c690fb6 0x155a2eac5f307fe)) (q (w 0x16ac0ba87c70a6e 0x1b5c3208a550506 0x12dc25584c90b6e 0x73a25bc55b0dd2) (w 0x13f42ad875f011a 0x7ec2ee8726811b 0x6341bf85b70c5e 0x73e0c68207077a))) (q (q (w 0x41c29b864d0a19 0x1042103c08d0956 0xff4006800b000e 0x12a4374855b0046) (w 0x81c3b684fd0212 0x44c3b684fd0212 0x64e00b819286ff 0xdfe1bf80310e75)) (q (w 0x222c28181d70389 0x33220e2c1930eda 0x81c254802307fa 0x39427e855b0212) (w 0x7161bf81c50eda 0x1652103c0050711 0x1bac29f437f866a 0x156c4c78bba8713))))))) (q (q (q (q (q (q (w 0x113c51943fd8eda 0x64c13886d50776 0x6343b680e503ae 0x3040a843bb8146) (w 0x4661fa84930232 0x64408c83951309 0xd40d281d910da 0xfb407780ed0b2a)) (q (w 0xeec44580a312f6 0x18fa076c1c512de 0x2f1451488c1034e 0x16dc2ca8057023a) (w 0x15e0c6888b12de 0xd40d281d90b05 0x79201ac88b00ae 0x222c18f8035083a))) (q (q (w 0x71405180ed0776 0x73c0fe83e8806b 0x2f144604057858a 0x222c076803501d6) (w 0x7cc17a40358776 0x349430740ed865e 0xeec01a80a30e1a 0x19ac4ea8140806b)) (q (w 0x1b60e9806c81df 0x466278812f09f5 0x32a41ec83e50fed 0x2efc394411d8d96) (w 0x1974441412f8e4e 0x7fc56783228283 0x312449041918be2 0x73e19a8a7c838b)))) (q (q (q (w 0x796633839b1169 0x612162c30d1241 0x1a245c1417f82fe 0x10920c2c6c10d0a) (w 0x156c1b6430d8ab6 0xffc1b34323927a 0x661f3801886cf 0xdb621e84470a81)) (q (w 0x1d0212bc25701ed 0x8b21cdc237051a 0x341a116c5b70d4e 0xfb636f83e5863a) (w 0x10760f983f58b2a 0x193c4ce83ab132d 0xecc37487410c92 0xbd4316818f073e))) (q (q (w 0x1ba4116808f083a 0x24940a3897d132a 0x621d5c0db04e2 0x19242b282370c0a) (w 0x1d0c328828d0c9e 0x9042ca40198e82 0xe7c1d980188483 0xbd40c6818f075e)) (q (w 0x8740fe86ab0d62 0x9c40a383ab005a 0x125c492401981b6 0x4a427b43ab8e96) (w 0x193c143840f077e 0x263c1d587410ca2 0x18b41aa835f031e 0x196c03385950cc2))))) (q (q (q (q (w 0x9c400c838b003a 0x249200cc0db000a 0x4f21c5c59507da 0x1d043a483b309d2) (w 0xa8c11b862d051a 0x263c1c581f300ca 0x36c138835f031e 0x346c492438b8dd2)) (q (w 0x7f44ca80ed0b2a 0x641c580db0532 0x1d0a00cc4c712fa 0xd542ad87670d32) (w 0x13fc0a3801d0c5a 0x9c406d801903ae 0x134c2194019898e 0x13fc13881d708ea))) (q (q (w 0x16dc0c682f88717 0x10763a687f28757 0x134c492899d0dbe 0x35416883ab011e) (w 0xe2c4be827110a6 0x55a21ec4c70032 0x55e37480810706 0xe7c1d981610a2e)) (q (w 0x26721c1c35f06a6 0x9c410085bd083a 0x33342ca42018532 0x249436f820103da) (w 0xe0c14c82f90c3a 0x1b0421e8a7f0386 0x23c086897d071e 0x214c06a82d10756)))) (q (q (q (w 0x9c400c84c70716 0x1a542328bda8033 0xa4c0254201831a 0xecc1cf8741051a) (w 0x198417b8131031e 0x4c635b86a104e2 0x26742ca874d1815 0x50c324805d05a3)) (q (w 0xecc1cf82ef0e82 0xe0e36f8271031e 0x26541c5cd1b0b29 0x1cb44c7858d0a22) (w 0xe0c435899d17de 0x11dc100808f0262 0x13dc2b486a10d6e 0x1b0413884f306e6))) (q (q (w 0x41424a85430dd2 0x4c64be86df0012 0x143c15582a305a1 0xbdc04786df04c2) (w 0x9c434e86b10e02 0x1cb41678a4a84c3 0x9c41dc8261035a 0x19243a6899c835b)) (q (w 0x63c047824d0a5a 0x29fc1a6818d06be 0x802126cb31071e 0x7b411b42018b6e) (w 0x263c1d383ed0b2a 0x30430a824d035a 0xf402480430286 0x1b7c09884070816)))))) (q (q (q (q (q (w 0x1ba424a89250a86 0x1b04082800904e2 0x10e4be84c70032 0xe7c17a81ed131d) (w 0xf942ca413184e2 0x1b7c4be8131035b 0x93610981ac8263 0x10c09981311249)) (q (w 0x11343a6808e8263 0xee415e82a3133a 0x323c68d874b0b2a 0x7d40d6426184e2) (w 0x9c417a8261132a 0x18b43a041ad8dbe 0x33c061839c84c3 0x1fe403e860d09aa))) (q (q (w 0xfcc2b285690f42 0x20a466288251046 0x2dc30084170fbe 0x265411f83d90b4e) (w 0x1e40fa820f03c6 0x9dc29783ed0b2a 0x63c1d983af011e 0x265c0d6834d031a)) (q (w 0x266401782710042 0x21c459889eb0d82 0x8649286df03a6 0x85402582931709) (w 0xbe2017c18f0766 0x26a03ec69f0d6a 0x12c20485eb0526 0x9c4017807d049a)))) (q (q (q (w 0x102c36f81d30386 0x4c449280210dd6 0x140450081330276 0x644be81050086) (w 0x21ac4ce4021898e 0x2df40c6808f09a6 0x9c436089250dbe 0xea41ed402f92fa)) (q (w 0x9c436084d704e2 0x25f401783f50dbe 0x26e0fa85948087 0x10e01080431249) (w 0xbc021835f131d 0x156c13740218042 0x840eb84ff028a 0x131c1388019020a))) (q (q (w 0x3fc2628bb08033 0x2bdc0e3857707de 0x8640a87e5091e 0xbe06c83610531) (w 0x1b7c35e88d30031 0x1d2021c595063a 0x6d425c40b7810e 0x319c451849104ba)) (q (w 0x184017834d10ca 0x1d3c138801d0cb6 0x1a143f9401d8d7a 0x1ba401088590e32) (w 0x13c49384f9069a 0x71449080d5125e 0x247c00e884b016e 0x1af43a7870d04e2))))) (q (q (q (q (w 0x4a00ec595009a 0x1af457787f30d12 0x2fec0d14013923e 0x228c45c80d904b2) (w 0x204c0d281b50362 0x17ac497863d053e 0x9c437585a9173a 0x9f449440218922)) (q (w 0x219424880130042 0xf448f81c51242 0x41402d803b006e 0x1d3c3868595003a) (w 0x3034494401d809a 0x1d3c425879b0043 0x7402f80670d7a 0x6426380431256))) (q (q (w 0x15246358a0a803b 0x2484425840109e6 0x50c06080db01aa 0xd7c24c40378a02) (w 0x24bc2ea80208087 0x249c0e9886504ae 0x212c06d802d0da6 0x6ac01b80ff020a)) (q (w 0x1d3c45188b90a52 0x14041e286470d7a 0x3044218402184e2 0x41407f850105ce) (w 0x131c1278020805b 0x8600e85950032 0x1a2436d82e31301 0x1d3c4078a090dda)))) (q (q (q (w 0x1b6c49440378d7a 0x1bb402fc6df00b7 0x1bb436f892080cf 0x2de00c86bd0e9e) (w 0x30e4078a09095d 0x33e06a80db1095 0x335c45181ab17f5 0x152405b80c30af6)) (q (w 0x30435e874f098e 0x2de00c80d918ce 0xedc3a482970791 0x24bc56c858d131e) (w 0x134c35786a10d6e 0x1fdc09984fb1076 0x2bec1718c3f0816 0x1bb436c868900be))) (q (q (w 0x1af42638271020a 0x1d3c048834d01b6 0x6406c8c670182 0x163a048c0cf123e) (w 0x643a78091063a 0x33e12785948123 0x2dc04881319242 0x24601085950032)) (q (w 0x155205bc24f1241 0x123c49741a39612 0x18b426041ad923e 0x249c4c781fd0dde) (w 0x212c494804f0086 0x414274891f125e 0x44c09e814701fe 0x27a027c6e904e2)))))))) (q (q (q (q (q (q (w 0x21940b6829f00aa 0x30c3c6892f1146 0x74c2bf8abf1032 0x6b402781a50396) (w 0x247c29286bd0e9e 0x4c2ac8ab0809f 0x694432849100aa 0x24a402784d3010e)) (q (w 0x1bb434286db123e 0x4c429286bd0e9e 0x33c4958595019e 0x131c00e80210122) (w 0x4cc21a40138032 0x263c116854d0086 0x308422e8bbb033a 0x804181836d0a1a))) (q (q (w 0x1a9c3b086950e02 0x23c2db818d0dd2 0x15cc26382710026 0x308447540138032) (w 0xc0c090836d0a1a 0xd5c0c086950402 0x1ba413885b702a2 0x4f405c82dc803b)) (q (w 0x8bc16787090696 0x7b44c783b71462 0xd840e5802f01da 0x1d22010c27101b2) (w 0x13a40c783b1097a 0x2f64076898f0c5a 0x10cc02181f300ca 0x1ba413880ff020a)))) (q (q (q (w 0x1944207402f86d6 0x1ba43a484fb0c9e 0x15b430f8aba809f 0xbcc28640918a92) (w 0x244027851b02c2 0xe84041863508d6 0xd341af8353031e 0x13142b984b5011e)) (q (w 0x13e0498433021a 0x7b4117898f076d 0x1a0c1f5804f05ea 0x174032806b0866) (w 0x151c138802f027a 0x74047802118ce 0xbe2b9809306d6 0x1ba40ba83450b55))) (q (q (w 0x12a027c709059e 0x1acc272883919ce 0x1c243748749009e 0x15b42b2815e8097) (w 0x894118804a809f 0x194a025c2cf05ee 0x1a8427d84070816 0xd2c02787490096)) (q (w 0xa8c0ff82cf0e12 0x12e37483b71462 0x13ec30e86b70b19 0x8dc10980490c02) (w 0x1cd41d481ed0caa 0x1e2027c6e9131e 0x12c0c782ef0762 0x41402e8a93009e))))) (q (q (q (q (w 0xbc06d80d50866 0x84138809306d6 0x1b7c2688920805f 0x2824376804b8d12) (w 0x13e0d1857f101e 0x152401bc0370af5 0x292402383a309e6 0x1e613881430182)) (q (w 0x1af41a68c6d157d 0x1b7c56c4093834a 0x24c36686ed192e 0x68c2bf804f0182) (w 0x1e2027c1a50d7a 0x10c14c80798242 0x6944c7839f03da 0x13c03885010a66))) (q (q (w 0x84633802f03a6 0x15cc00e808f0c12 0x36c03c409384e2 0x14041388533034a) (w 0xebc1cd407980e2 0x3b4316818f0766 0xb1c082843303e6 0x14cc038809300f2)) (q (w 0x319c01781d3009e 0x7404786090042 0x76374857304e2 0x11c0f98a4918a1) (w 0x140403885ff039e 0x242010c2710a66 0xbe0408c67069a 0x7b404383d70b7a)))) (q (q (q (w 0x741ca808f04e2 0x73c2fa8066808f 0x23c35e874f008e 0x4c263801d072a) (w 0x207c42540478032 0x19e35e874f009f 0x103c1c087090aa1 0x14ac24a8d2f02c2)) (q (w 0x43426983d70276 0x17403380ff098a 0xaf452786e9008e 0xe54047876504e2) (w 0x4c00c801d0042 0xf5c0174021898e 0x36c02180ed010e 0x741ca808f0042))) (q (q (w 0x4e00c8013098e 0x6634e86b105f1 0x5c4bf8cbf1309 0x2dbc009401d8dba) (w 0x4c213808f0e9e 0x1aec1d584ed0043 0xee2017c27105f2 0x10e4c78253171e)) (q (w 0x1a9c04786bd0041 0x8627682710162 0x72023c1fb0039 0x7600980210d9a) (w 0x5c02ec0b712f9 0x742ca801309da 0x3dc432401d811e 0x230203cc9251172)))))) (q (q (q (q (q (w 0x72048c97d0a96 0x6405880430ec2 0x6601782cf04e2 0x7ec1168047011d) (w 0x9c405880130032 0x134a00cc0210532 0x4444c2401d83ae 0x63404784d30043)) (q (w 0x136425f81d70032 0x26400980170026 0x5c009402f83ae 0x11e02e85948087) (w 0x19dc1e384b1026a 0x21c3248789163a 0x23c1af818f131e 0x10c0178019031a))) (q (q (w 0x17600c83531496 0xf1c25885ff008d 0xd5413040478ae2 0x11c33a863b0b82) (w 0x21c3248cc50ae2 0x4c26c818f131e 0x640c6808f06be 0x293c02e8043005e)) (q (w 0x641a98a4b04e2 0x3e435e89c6808f 0x261463387530dca 0x25f449080911182) (w 0x23c1b0834d0026 0x8241ad405d831a 0xefc0d2805c810f 0x263c0178271149e)))) (q (q (q (w 0x64021804706be 0x22b40d488708127 0xd8402e861f118a 0xd4c1548047005e) (w 0x17600c80430126 0x1d41f0842d08d5 0x4f40cd82ff0012 0x25fc0fe808313aa)) (q (w 0x27141cb86170c32 0x319c3a9847b101e 0x151c43680ef130a 0x15bc286897d1152) (w 0x152402e81870ace 0x148c3a282e905e2 0x28c41548287050a 0x263c0238093075e))) (q (q (w 0xd341388043031e 0x23c1a9835f06c2 0xbe0178019031a 0x1d2c0c68c9f011d) (w 0xbc00984d9097e 0xdac01040198032 0xeec047876709a6 0x4c37080171242)) (q (w 0x1b84435402183ae 0x125c210402f8026 0x1364017808f018e 0x23a017c5950026) (w 0x77c18e80fd19aa 0xa74021897d1242 0x4c1c78595005e 0xda017c4130042))))) (q (q (q (q (w 0x77c04781e50356 0x25f409288c10122 0x30400984d914b6 0x2ae401085d101b2) (w 0x1c42ff81cf05de 0xd0415e82710032 0xbc1c78413053a 0x25f200cc013002e)) (q (w 0x4d400c8043093e 0x8400986e1005e 0x77c3708a668033 0xbe009802112fa) (w 0xa5c24780910af9 0x185c4ee81a50386 0x196417283b90a3e 0x6343b0869517b6))) (q (q (w 0x25f40ef8271011e 0x644b780130042 0xbc12e897f0c3a 0x4c010897d0dc2) (w 0x21aa00cc013002e 0x260404a808f0dba 0x8600980430032 0x10c010801d1309)) (q (w 0x7412e897c803b 0x4c36e8095011e 0x4e02180191302 0x663c2818902dd) (w 0x142c055847f0139 0x1840e98247056a 0x1f0c3c18018803b 0x8f42ca40198f76)))) (q (w 0x14043cd84ea8043 0xf341e7854e805f 0x116433a40378866 0x1834319815b0087) (w 0x1ba46458023131e 0x19043b2817b14c2 0x8f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31133566345106709893292054),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,69823915592356634777952308),(8,64986884022179484223856681),(9,12953264180),(11,712789),(12,3445625761737506993090683910066415808744235028),(14,477897147035715376582063341701),(16,8560118003803140194344),(17,139104395911375),(18,13423386765),(19,1139545961829769405),(20,73753035317191153793925269),(21,119860593524790),(22,302206469047418984472669723915337593847860),(23,69823399088004176815374468),(24,139102583791745),(25,1085494519158989007),(26,139103321989175),(27,65289410611496217176227972),(31,15099961385),(33,77380144857966263704068272),(35,76473450461723496958926944),(37,1531289302033203220),(39,657599221734572148),(40,9445872513900143747260),(41,279796514283713334951922573329),(43,42540427911503349271437722717758152756),(44,27038962370325525509701801583979816849701909610500),(45,15436013622),(47,1884279),(51,657599221734547553),(54,62871559080369843699064974),(60,871577493332625848777654894646),(61,8458074324795143364359369208864785),(62,1022420481855356980),(64,1085489570416959660),(67,4058747597767737417750),(68,348489191426502555652731212554983773364384),(69,4612172453919945105433),(70,9335133488917425873097),(71,138548733771828),(75,684615317376630808),(77,125905154768936),(81,450613),(83,1139516818797789208),(84,8892375605649107067056),(86,1085494517749522601),(87,74357830281905344559308966),(90,131954348261448),(94,783720903834050612),(98,2029380558681591226393),(99,16979599447),(100,3726625148993387438105),(102,93997782959210404992327709),(105,9445872513898734010420),(107,1139511871331786804),(108,86321931657268),(109,84122639835188),(110,123709487784083),(111,995384038536683655),(112,85772108734517),(113,684629066775560245),(114,1139534415212847257),(115,8560302656885554716729),(121,279804977834492412866719129629),(125,14362353750),(128,9334881253798960111668),(131,76473413563732299668332696),(132,9445872500154771898583),(135,85772108734599),(139,174243847637080912787470919963727712485401),(140,74357129229057803179991193),(141,391236205133209488442150559766),(142,31133566511757490439618580),(143,348491184375750779617608543650092337496072),(145,12885368857),(147,138546787295288),(150,74357129229057803179794585),(151,633901773896676373164203671724),(155,9445602261633181294644),(156,9445872497405053116589),(159,67103352950413652806238343),(160,105563317280792),(164,702645110458195989),(165,139103724642493),(167,70125999554385140944257157),(169,9224385467181551575197),(170,77380144799411771899830473),(171,77379443796111523069804716),(173,1139543211641413805),(177,9335133491666540486862),(178,9445840983753204531359),(179,139103724904655),(180,6004227140827238724104729770926118),(181,131956831289400),(185,77380550627777544346738844),(186,9076897086833086128180),(187,74357424422003927749820569),(188,1135026966690889852),(189,140753462059223),(190,132503634845841),(191,5111721877711380641859063843553420),(193,574474001738252496559116836999),(194,38690238449674296438202436),(197,1085494518689046718),(198,139101174472756),(199,106115557081140),(200,8523427192482896879668),(201,123709421002837),(204,702645110458204181),(206,9335178527112857051329),(207,74055192953587822306640072),(208,1085494518890438849),(220,106390195001530327400390673),(221,4990007617579657207836815506710601),(223,10201014325),(224,126455716831366),(226,138544975421494),(234,316950433158339378490751819801),(237,1153056760980685022),(240,32519705018130611771997883612756118769364868857860),(243,2535588433074086209254664836554781),(244,13134536697925339521029),(245,255046176605932330365764313108),(246,95119098552372),(249,92919806599220),(251,117658347577367),(252,95118829854772),(256,139101979811892),(257,1026913085091250229),(259,86871620378757),(261,1153060609338359998),(262,1337619672568627220),(270,8449437545956878884916),(271,63778587074585),(272,56497139303275613176251603698129215570),(278,76473634915636390661357620),(288,8560118009300698333224),(289,77380144830927622167339181),(290,1153027618821611673),(293,574474001627545014367587459225),(295,68725986746409),(296,139103322169534),(297,12483674284),(298,9445602261634255134873),(301,1085494518957662409),(303,69823804979442337566736519),(305,12819341489),(306,316950433268979310536967094332),(308,5111771392894879038907413972549684),(313,119861130412236),(316,846777894947946533),(317,11437512780696078565398),(319,9445872508950931685428),(320,9261337509272361509036),(321,9445872511701321760988),(325,113260906135695),(327,1085487370991116421),(330,8523395679932774998217),(333,1085494519158644788),(334,131948912115776),(336,9076820523440800456902),(338,9335047910077265846336),(341,8892199942722308997295),(342,950370032562618505),(348,37783101282034714451451936),(349,15436791927),(352,8449622213886123122823),(353,8191327264453851922564),(354,85768417288246),(356,648558482139848713),(357,19275854690057908903513061305759375380),(359,12550823988),(361,74357940935334443680751763),(362,7084410015748688412725),(363,9224444012877531635902),(367,1085491219684073617),(368,633899658091961546534859497672),(370,139103590424767),(373,14361993272),(374,7583834137),(378,846777896022474804),(379,9002857885867223318580),(381,9002839868169239298100),(382,9002857882567748780084),(384,8892344072204908224665),(386,11437260579666835849238),(387,272377942209160294035299385385),(388,14362001464),(389,8302007728900069138585),(390,123710024974400),(391,574473094674898860917516206212),(394,633899658091961548184126939336),(397,1139544862318100653),(401,69823399047449237495742504),(407,106115288604724),(408,8302007728900203356313),(409,101716168220724),(411,101716101103669),(413,1139543212447031489),(415,5071211537235903418585006428446870),(419,1103503968993730758),(420,1153056759436763291),(423,1134992872366907446),(428,11274756149),(430,139100905914525),(431,106115557072948),(432,106115556941876),(433,14362574876),(434,1013398437112578076),(435,1040455223410835657),(439,139100905775156),(440,70925412892737),(442,9445746394417134641312),(443,9335065932723656401095),(444,1135011021691519029),(445,1896085819115741252),(447,106115288473640),(452,1153060608331669711),(453,11275116599),(456,1139536614236217537),(457,981897982156275784),(459,14020102025498287898684),(460,1044962122311327951),(470,999917878962077875),(474,1387141674270367764),(481,9445746394417134690464),(485,9445746396616225120464),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(494,15436791910),(495,633901470742785173434148708505),(499,1031444175261311109),(500,112163609419908),(501,125357748953220),(504,8707903660210255069236),(505,886464204399436202458544152644),(507,83570803507253),(508,7261699393216243923646199915929698),(509,1044962122311262409),(510,1139534415212847276),(518,8892371100950370828488),(519,1035941177416278150),(520,74357129233564148096352388),(522,586846752337671729101654270020),(523,13134604254669603110948),(524,139104396026044),(525,8892402627247341117606),(527,1153048513301045438),(528,1753142),(530,14362869824),(532,633898146676396578570140967062),(535,9261130317296189997108),(537,131951194325124),(538,72544072572557683256926340),(541,1085494518890438832),(543,112709740839044),(545,8302030241949530955840),(546,113809252466820),(548,1135039057694302232),(549,120406322233476),(553,120410953269398),(554,633901773749088908676670750909),(558,9445840983204455735511),(561,76473634987712128990503090),(564,1040455223679312073),(566,77380144830940816575168676),(567,4722929479555867713556),(568,1135039063399170237),(569,76473560930493464069742644),(572,1153040266292764879),(576,77380587633869974691758132),(578,138546787024920),(579,138554572800129),(581,72846562295392469364818062),(586,120411020517526),(590,15034138720),(594,1013428127618572441),(597,139104194666711),(603,633901773564562913996184223796),(605,8191322753158112985223),(607,1753207),(611,1753174),(612,1139543211305590836),(613,2231320093208266026723795857096726),(614,1153048513301143742),(615,1531274456545656852),(621,126035239624311246548402236),(622,5192853998655858959553049280380956),(623,2596440612436604691929739217338390),(624,8523409190179820527769),(625,1153060608667254972),(627,14362542104),(644,552150577366989016878408794132),(646,131956026753228),(647,7121289987050045800602),(649,1126032413497737409),(652,42540285902448474426660109655408287879),(656,8389451832),(661,9076770979995400216723),(662,4722929479556337475604),(669,47832447229977),(678,348491185633614272747026863485177120096416),(681,9076811514592278274198),(686,76473561187226685007274180),(688,5704704053),(689,8892344073854175944857),(693,9003096602489420095689),(698,1139542661952815261),(700,132506655138011),(704,9076766473646993825942),(706,11363757346091440709661),(707,9445872513900344877244),(708,8855410051111422886086),(709,77380476935391137280688303),(713,9445872495206701088975),(714,1376296),(718,591788537418144567137638875270),(721,702608274738290709),(725,15436906723),(726,77378373745327715944538272),(727,864796144500588702),(728,11274756121),(729,8855504620655411175476),(731,16980549684),(732,657599221733990425),(733,76472491059855291508211846),(734,8892199941622528835753),(735,9224480054867213664431),(737,9003051565391755378821),(740,1062977070777794724),(743,140753462083795),(745,6912909368),(747,131956428775489),(748,9076834032590415126728),(749,1076488417469587590),(751,132506252337342),(752,1139544861647274177),(755,1013428677844287623),(756,1071984270166769830),(759,16913186940),(769,138554908639285),(771,77380144799411770624311449),(773,117653516066873),(774,1008926177124515936),(775,869278299288141848),(781,64878971117593),(782,16443547700),(783,711654512695975969),(794,1135039063399366828),(795,9445746397715736666272),(796,1135039063399170220),(801,7637744768020833730696),(805,56630553616409),(809,1080995317645164718),(813,846777894210412596),(814,10201079865),(815,111225898279995991260733488),(819,139100905914420),(822,76171218979794942963597436),(823,8892375605650248040624),(830,1134971985068564533),(838,139104395567156),(840,131402243891334),(841,1139543211641372724),(842,139102986444852),(849,6912671797),(852,1139543209829457972),(875,77380587507742246620610612),(890,1048632),(891,13208332681418425950249),(893,105565935476894),(894,1013428127752831126),(904,864774699258216501),(919,1080969473886789656),(930,140753462083774),(931,7919378485),(953,3481897),(956,688181),(960,37783101282034714451451940),(967,684612022331670583),(974,2793757),(976,3547421),(983,3547433),(994,3547445),(999,3547447),(1002,77379554359465331444269213),(1009,3481929),(1014,1026900988382969956),(1017,8590901333),(1022,138546787065881),(1024,1013428677844287638),(1029,80273342496852),(1033,316946806270182059611221524512),(1035,864771401797632064),(1039,8590884919),(1040,3481957),(1057,1134987379439861884),(1061,80273342496822),(1062,1035908187637710950),(1063,684627416702812184),(1065,1008886589873487968),(1069,12885368873),(1072,138551351058545),(1076,1139534415481462938),(1077,8389574769),(1085,9445818460806728720560),(1102,132506655170726),(1123,1139514613868970012),(1127,8590368793),(1128,6912647193),(1131,139104396042430),(1134,77380144799410671112683673),(1135,131957302001805),(1136,8389066807),(1141,9076798003793396162710),(1152,990898029215531060),(1153,8892362091551219982469),(1178,77380144857964065217847501),(1193,8191327264457945718919),(1195,72846340934460285912645768),(1197,13171430182774224076873),(1202,1867893),(1205,9003096605238333579460),(1217,76472860125379091734855782),(1223,12953575596),(1236,106115557081245),(1241,105015844151461),(1245,139101174472878),(1248,3416421),(1249,292179541232660548004851425302),(1255,999917878962176150),(1268,1139541563112169662),(1274,9445818460806795878576),(1275,4990042282019735149658621567631494),(1284,3416405),(1288,833201119059836952),(1289,1013428127148458119),(1292,9076811512392851906713),(1293,240188780772708476631948460052),(1296,1153060609204256956),(1301,5704712247),(1309,1153060608666992819),(1311,9445818463007362384041),(1316,968384434159108228),(1317,132504104681649),(1320,8590385205),(1321,64878770167905),(1322,77380587615845131224563870),(1326,833250047327371304),(1327,8560262140434176327816),(1328,132506654875825),(1330,9445872508949925167261),(1338,2596435660676373731903298160820244),(1346,9445872506202152755387),(1348,3383655),(1352,9445746394416664535193),(1356,9224371956933029240979),(1362,2287643992258964013076),(1370,63778587058217),(1387,8412616123095850721344),(1388,1080989263283986486),(1389,106390084321065885143474208),(1390,633898146676441616215547707565),(1391,9445818464106941382829),(1393,16845750444),(1397,58490737831276090447835897886950522912),(1399,1026930671908069430),(1400,125357748953253),(1401,68727396376661),(1405,38690238449674296438202388),(1406,8590467113),(1408,1013428126611865759),(1416,1153060609338491070),(1419,9076870067985174544455),(1422,9445818464106941358256),(1430,9076870068535266394247),(1441,9445602263833815384224),(1459,2064501),(1467,1153058960070918207),(1482,9298185943824139460677),(1485,1013428677844189334),(1487,16913301621),(1488,1085491220020134095),(1496,9076766473646993752159),(1500,8590270489),(1501,1153060607727689918),(1502,106115690315806),(1506,139102650900639),(1510,981897982156210240),(1513,7584096312),(1515,1126030763626258622),(1517,1139544861982597308),(1525,7785472056),(1526,7785087031),(1530,864756005345951797),(1531,6778454071),(1534,138547122937940),(1536,13134604257418516668484),(1544,108312969494662),(1552,1008928926910218396),(1588,120411020517574),(1591,125352916467768),(1598,15385161086953331589180),(1600,12101519022649973981192),(1603,1044961020786016365),(1607,8590778453),(1611,1589841045595455580),(1619,77380144848956865694474416),(1620,12544240884268099248148),(1625,576525631274541081),(1631,68727396507749),(1634,1153054010657718447),(1635,7785078809),(1636,981897982155882520),(1647,7919280153),(1648,7785078825),(1652,64878971002905),(1659,1153058959735447774),(1660,8590467127),(1666,1139543210634780829),(1667,7919542328),(1668,64878971199529),(1677,6778445865),(1678,69218973103236599478550661),(1679,70376529256473),(1680,70375522631735),(1681,1048659),(1682,5704704025),(1688,5192923328738667914020240177209492),(1691,1153056210285240527),(1699,77380476935390587122335950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2045150 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a41cc86ad0a25 0x17d422d860d00bb 0x5ec5308a3f015a 0x2492030c6410eca) (w 0x267c35e859519c2 0x223a023c061008e 0x1272030c0130c36 0x11643384047808e)) (q (w 0x96c1ff82a080eb 0xd6468340918dce 0x1ba42b6873e8127 0xadc13a40958e02) (w 0x1d944c783bc8133 0x2ae27f8330813f 0x161a056c33904a5 0x19745e940b18e02))) (q (q (w 0x6440f683f0816f 0x16c449386171252 0xae464b86db037e 0x1b1c56d86ed0dea) (w 0x44c05b89191242 0x1bd205cc70d038a 0x104c1b0800f0b62 0x33e0df86f48187)) (q (w 0x1bac0dd89270186 0x246449080171246 0x6cc4518113016e 0x3c57740b98172) (w 0x1bd40df85b1022e 0x2f140a588b9035e 0x323c49480b91262 0x123c20980b71232)))) (q (q (q (w 0x248400b89230d82 0xbb448c400f8226 0x149408980cf1202 0x44c283800f0a3e) (w 0x3e49084130ae6 0xde0388501006d 0x24a05bc0a31095 0x24e405884b0dbe)) (q (w 0x157205cc38b0fd9 0x341c40540c38da2 0x35601a884a819f 0x3482076c7630795) (w 0x2e442540ef8eb2 0x10fc2258273006e 0xf3442180c3088a 0x165201bc43307a6))) (q (q (w 0x2fac42640b98bfe 0x213c193825b01ef 0xf4c2198393006e 0x111421f844b04e6) (w 0x13da01bc80b0d9e 0x205c3748bc50216 0x9cc1e883cf0eb2 0x111421f88430896)) (q (w 0xdc20981130a0e 0x160201bc8cf0ae6 0x13a07ec6e90206 0x56a027c80b0d9e) (w 0xcd412285bd0a82 0x205c37480270126 0x3324027874b0eb2 0x9cc2198573006e))))) (q (q (q (q (w 0x111421f88430896 0x156c67b80f6806f 0x10fc22582730e02 0x1da440586cf088a) (w 0x35440b83210866 0xde421803710a6 0x183a027c013014d 0x140c18040938026)) (q (w 0x3de374845c814f 0xa52081c6e90bb1 0x13f41ba41058ad2 0x4462db8472821b) (w 0x9ea08bc4ff0615 0xe1415541258dbe 0x4ce1c285be8263 0x7aa09ac7010339))) (q (q (w 0x1ba40bb413b8626 0x50e3748164827b 0x3ba00ec0030039 0x1b0c33e40ef8632) (w 0x58619685d282a3 0xc520b2c69b05c1 0x263c0ab416d8dd2 0x5de373833e82af)) (q (w 0x1ea0c0c6c903cd 0x13f428c407b8d8a 0x6263ae8454830f 0x16520c8c75f096d) (w 0xac42ca419b855e 0x68e1598594833b 0x16520d4c1ef0b29 0xa8c2ca41ad83da)))) (q (q (q (w 0x6ee15e85948367 0x16520e1c5fb0b29 0x17f42ca41c78be2 0x74e2fa8594839f) (w 0x16520efc5f70b29 0xafc2ca41e5865e 0x7ae153859483cf 0x16520f6c2290b29)) (q (w 0x1ac2ca41ef8456 0x1be037859480d7 0x1652038c0710b29 0x18c2ca406580ca) (w 0x7ce0f9859480c7 0x16520fac2350b29 0x83c2ca41fb8466 0x7fe108859483fb))) (q (q (w 0x1652107c2130b29 0x1a42ca41f183e2 0x846113859480d3 0x1652109c3330b29) (w 0x8dc2ca42158472 0x89e11f8594844b 0x85a114c23b0b29 0x86c10142178436)) (q (w 0x86e10d83368407 0x112c13981910865 0xdc009843f088a 0x3bc40b422b9086) (w 0x18343f680370026 0x10fc222844b0456 0x1d6463740ef9096 0x5d42408133102e)))))) (q (q (q (q (q (w 0xf4c37487010eba 0xf4401b85b70866 0x10fc222844b04e6 0x3bc427831f1086) (w 0xd40c840ef8dbe 0xdc21980ef10a6 0x10fc222844b04e6 0x15a077c84b1086)) (q (w 0x13dc208810b032e 0x35402885070d4a 0xf3c3b5818d0026 0x1114225827307a2) (w 0xf4c1e680c3087e 0x15e21980371086 0x70c02b8d09102d 0x1b044b5884d0db6))) (q (q (w 0x10cc31085c51016 0x210c2db83d3079a 0x172a01bc0ef006e 0x95202bc61d0136) (w 0x256c2da40c386fe 0x2bcc1ec86870d12 0x156c16140d58d7a 0x19c01b40ef89fe)) (q (w 0x214c0778272806f 0x10fc2258445006e 0x19041e785e2806f 0x10cc0e983d30866) (w 0x1b7c06740678dce 0xdc42785b91096 0x1bcc0188b9e806f 0x85c0e940318dea)))) (q (q (q (w 0x190435685e30bd6 0x7941dc40cf99ee 0x68c0f5825281df 0x1c405c843682eb) (w 0xedc2cc83b88323 0x60758000832f 0x1d0c31e837d0995 0x1ba427a84290d5e)) (q (w 0x138a075c20907de 0xf640c0421788b2 0x100c10785e88303 0x87606d821c841f) (w 0x7ce06d81f305e9 0x8612081c10041 0x85a00ec07f0039 0x183431386710312))) (q (q (w 0x1b9c67b86410aca 0x249203fc3890e02 0x341c4be41c18146 0x704027831f042f) (w 0x175c49e89250dbe 0x8ae4ce874d133e 0x1444ca831f17ed 0x1d2c38086e9004e)) (q (w 0x146492849d0456 0x223c0e0c1c10025 0x1ba4013405180a2 0x223c30d8924804f) (w 0x1b6c4cf86bd0382 0x1441158047132e 0x249436f8216808f 0x11642c540518652))))) (q (q (q (q (w 0x189c05887250cce 0x24f20e0c5b70e02 0x74c03f405180a2 0x1b6c3a3893c80ff) (w 0x1274028807f132e 0x10642d54217933e 0x1b5c52a86b9067a 0x183426185651776)) (q (w 0x85c26485b70382 0x8c374805100fe 0x1d444cf849d0e02 0x1d2c1158047127a) (w 0x2f34324817a808f 0x8c37481c10cce 0xed448c4051804e 0xf5426787fb0f8a))) (q (q (w 0x85e3618ab480ff 0x9c115c0a31231 0x114a117c41900a2 0x40c207850701fe) (w 0x8c609186f28207 0x3fc4e742338db6 0x40c11988830a02 0x8ce2e884c50aca)) (q (w 0x14ac20780710871 0x124428484fa846b 0x140449b840f15ae 0x1c4426280ff046a) (w 0x79c0a188670c3e 0x174437486790346 0x24e445280d10db6 0x2f3411581c08347)))) (q (q (q (w 0x24fc35f86e90466 0x1d20f3c023045e 0x74c0bd8bcd0c4e 0x8c0f389410c82) (w 0x62427141e7806e 0x74c0bd8bcd0c4e 0x8d601186e90c82 0xd3401b807f0345)) (q (w 0x24e4452852701a2 0x286c07f8bb080ff 0x219c66f81b51106 0x1284253840f15ae) (w 0x344293807f091a 0x624324835d114a 0x1b6c01b84c50046 0x1ba40e086271282))) (q (q (w 0x1e74654407f9272 0x34429381ab02e2 0xd7423588a500ee 0x24e431386490cd2) (w 0x149c50d4077869a 0x28c463418981a2 0x129c43381b10312 0x2c441318675091a)) (q (w 0x22ec27d854900ee 0x337c44180fd01fe 0x24dc20783eb15ae 0x24e4271807f0172) (w 0x8c37486270382 0x250436d8037098a 0xe3203bc93f046a 0x1474324834902b2))))))) (q (q (q (q (q (q (w 0x2f342b2817b1776 0x1ba438081e700ee 0x8bc01b84c50046 0x33dc119894080ef) (w 0x1afc01187010aca 0xb2a03fc22f127e 0x149c379868b0d12 0x3f619286bf01a2)) (q (w 0x22945328d1b118d 0x2f340e0893901fa 0x1ba449f807700fe 0x1de01b822f0046) (w 0x341403fc0a31145 0x4b40df41598402 0xc441dc83c10e7a 0x4b428341898dd2))) (q (q (w 0xee41e0873d02ca 0x77404f412d8dd2 0x7ec0fa8099014a 0x2e42ed812d06fe) (w 0x6ec33a86790c82 0x3f410b89a0813f 0x2644c788d702b2 0x138c23382010406)) (q (w 0x4449040a58c4e 0x27c1018099014a 0x2c4271845908ce 0x8bc3138d050402) (w 0x2740138037098a 0x2f1437487010266 0x2482008c02300ee 0x224a052c981010e)))) (q (q (q (w 0xc9436f80871386 0x228c07e8926810f 0x3a40d280a5010e 0x38410d80bf0782) (w 0x26404284ad00da 0x1b615b8203064a 0x21e24a842308a5 0x2a9450888d11251)) (q (w 0x31444540a58292 0x29445488c11242 0x3a407f81dd0b5a 0x21404c81e3010e) (w 0x1b405c8679095a 0x14d428a8a3b0206 0xe040ad82b70c52 0x20431e837d0d52))) (q (q (w 0x15940bd8bbb0a26 0x9c04e8011001a 0x131403b8bc50266 0x8c3748701006e) (w 0x119c04f4011845e 0x2f6c27186a108b2 0x1b631380271a0a 0x2040dd81a90451)) (q (w 0x1b2034c0690172 0x1ba43808133013a 0x3f4451406d8046 0x2f14682806d1242) (w 0x16ec08c812c80db 0x130c374840f08a6 0x248203bc17b0aca 0x1dc451806901fa))))) (q (q (q (q (w 0x56c15b831b0a6a 0x1b400385650102 0x249c09980270432 0x1ba438080a31232) (w 0x44002822f0046 0x1d643aa80c701f6 0x1b5a002c74b008e 0x1c2b284630102)) (q (w 0x13242db868d0382 0x8c37485ab000a 0x31c07d8011045e 0x1d2c02387590eaa) (w 0x138c0e98074800b 0x189c45282d501fa 0x14f468d823480d3 0x24e437d891900d2))) (q (q (w 0x190404a88d7127e 0x138a034c6e90382 0x1a40138a610086 0x5ec00380438c4e) (w 0x1d5400880050c82 0x31c07d822f0046 0x163a580470eb2 0x19040bd80430015)) (q (w 0x47448f40118046 0x10e05189290b46 0x10c034c0a3124d 0x19e405c87790087) (w 0x26415b81e30406 0x147c22c84670a1e 0x34142718a3b02be 0x8bc22086270382)))) (q (q (q (w 0x1ba43808133178a 0x78c112406d804e 0x2924024803d0086 0x24a435183110312) (w 0x4400180090146 0x1aa40bd84c3004e 0x14d428f82b71776 0x1de42b2808102b6)) (q (w 0x9e2b28bbb0d52 0xc1a01ec0fd00fd 0xf44908981059a 0x14d4013832500d2) (w 0x18f41be86a902b6 0x15940bd8bbb0102 0x24011806d0016 0x8bc00280110006))) (q (q (w 0x11c3ac80c701f6 0xd0c52a40278e96 0x2c61084631776 0x18a431387230286) (w 0x288415280230dd2 0x8ac2db80510d26 0x1400885ab004e 0x31c07d8023045e)) (q (w 0x1602387590e96 0x226a008c1ad131d 0x9e4d686db19be 0xf63a780a31261) (w 0x1214021ccc71261 0x143a786c1007a 0x1894187403d808e 0x159422980810072)))))) (q (q (q (q (q (w 0x240018a490016 0x83a01cc6650cc6 0x902024c0b90c82 0x7f401d8253035a) (w 0x1401e8bfc8077 0x34944984005808e 0x263c0d68214807b 0x7940c780ef0432)) (q (w 0x6b417b40518376 0x1ff4379406986be 0xbd2036c6db0d82 0x460f280ef0022) (w 0x2ba03ac3790261 0x24ba03bc1d303fe 0x11c3aa8899198e 0x24ba03fc6c1000a))) (q (q (w 0x1fc00980858146 0x1d543ac8005128e 0xc5c027407f808e 0x1fc4c24087863e) (w 0x160238755000a 0x1b6c6838319125d 0x158406940478eae 0x1c0412884ab0522)) (q (w 0x11c4d583891306 0x31c07d87570ab6 0x1d5c497874b000a 0x1bec19e812e808f) (w 0x11c4c2407f871a 0x347401b40478eae 0x25626284bb055a 0x1c005800d006d)))) (q (q (q (w 0x27629b85310133 0x24a204fc3210ba5 0x260204fc09f0146 0x27c13f40a586e2) (w 0x1c0467b84ab0c92 0x8c2ad874b013a 0x29406380fb000a 0x1d2c2ad870119ee)) (q (w 0x11c06380fb000a 0x19cc20a8676808f 0x1dc0f585e90b4a 0x27e0e981ff0c8a) (w 0x2be49f8035124d 0x1439780351101 0x1aec27f83f6817f 0x1d2c141859b01a6))) (q (q (w 0xa4437487010ab6 0x31c07d82510956 0x158410e40c5800a 0x246440b807f0256) (w 0xf0c0b68b9b075a 0x13fc54889531272 0x156c3a580dd0156 0x11c12882910e02)) (q (w 0x12ac0b1847d0906 0x38600280c701f6 0x58c1c88cc71231 0x1406380fb017e) (w 0xec10c40fd8d82 0xa44188803f042a 0x9b437982510956 0x4bc510824904ce))))) (q (q (q (q (w 0x180466f85b70cce 0x1c043a586c101fa 0x12ac023805f0522 0x3ec12880e1017e) (w 0x248201dc005018e 0x2a12070c939006a 0x166c0038a5508b6 0x39421a8a190212)) (q (w 0xa0c350825109fe 0x156c3748389013a 0x246436f80c481cb 0x38401d8389013a) (w 0x31c07d874b008e 0xb2408f40c5800a 0x26ec0ec891f15de 0x167c0d280c5006a))) (q (q (w 0x1ba414186d1015e 0x2fc06581bf0ab6 0xe2404e80d301ca 0x1d2c02380e10076) (w 0x3ec12884ab0522 0x3163808005018e 0xe00180630b39 0x18e54c80e31a61)) (q (w 0x47c348804d0141 0x228c0ae81a70012 0x99c0ec800300c6 0x12cc064886911be) (w 0x247c0158aef09c6 0xe044dd8bbd0272 0x8ac01a83fd178a 0x2fc0df80cb018a)))) (q (q (q (w 0x34c36880af01ca 0xec1c4809d0506 0x156c02380e10e96 0x12ac14886e90e02) (w 0x1406380fb04a2 0x2ac04a807e8007 0x164c23c82910e02 0xd1c255809d0912)) (q (w 0x13f45cd81950ab6 0x434128808d06ee 0x23404e8167020e 0x31c07d874b0006) (w 0x56c1fe4003800a 0x9fc0cf84ff0e22 0x27402f81550506 0xa44001802319ee))) (q (q (w 0x156c38086e90956 0x31c07d874b04a2 0x2f32001c005008e 0x20c23540098946) (w 0x3b45d0866c8057 0x341a01ac4ff027a 0xd401dc89b0656 0x1d4405289ad0db6)) (q (w 0xd60018005090e 0x4f40768ba10011 0x48c441400989fe 0x2436d80479a0e) (w 0x121c01a89391282 0x23a004c003000a 0x1d444d686db02a2 0x1b6c01d80358006)))))))) (q (q (q (q (q (q (q (w 0xc3a880a5135a 0x250436d8bf48077 0x17e24d83de809b 0x18e0e1809b0b91) (w 0x5bc00a814d03c1 0x105c600871502e2 0x2a243f1882107e6 0x1fec3f887f70f42)) (q (w 0x562d386c7099e 0x162c1c682cf04d1 0x54060842f0e86 0xfc0318ad7127e) (w 0x24cc374855b0622 0x22ec4a489371286 0x5627f874b1522 0x1ba42ad85e713ed))) (q (q (w 0x69400a8d0680c7 0x128c22f863708ca 0x110c5e6804d08a2 0x4f40b6805f09ba) (w 0x156c243874b09fe 0xc004851f000a 0xec4a086db1272 0x24e44a086db008e)) (q (w 0xb0401b40098076 0x4ac01040159206 0x30441f1854511d6 0x1c42008a4912ae) (w 0x1ba42ad80b90322 0x73406e84a909fa 0x34409d89188043 0xee06e8015127e)))) (q (q (q (w 0x48409483ef0059 0x12a42ad83f90dee 0x36c0c38036805b 0x1d0c2d782fc808f) (w 0x192435786a10d6e 0x1ba42ad84291002 0x10bc5bb404d89fa 0x17e074812b060a)) (q (w 0x19240f180ad00b1 0x13407880f503f2 0x2e6c07588170b9e 0x7a402f8a131002) (w 0x1f3c3d789c100f6 0x82401688311052 0x44c27e84131232 0x219c4a1803f039a))) (q (q (w 0x169c05388bb05be 0xd9401d8047127e 0x1ba406e8015021a 0x25244a086db0ab6) (w 0x43401080351272 0x121c3a5800902aa 0x2600280030ab6 0x2944d6864b1135)) (q (w 0x5600480030ea2 0xc4a486c70461 0x2faa010c8830db6 0x8449c402d807e) (w 0x2600480151282 0x242f787510849 0x1a6c0ed40098006 0xcc49a8178802b))))) (q (q (q (q (w 0x2b7457140218bda 0x74c04f81750bc6 0x1c2435686e70c82 0x1401f8a2a8067) (w 0x33dc5ca80331262 0x190401089a70d82 0x25e44c385ef0ab6 0x1d443a580090af2)) (q (w 0x860018487000a 0xa0439f855b0bdd 0x12a42f9843b15be 0x143a587510042) (w 0x2437384870c82 0x17b449a40218006 0x246436f8ce88067 0x1af42cd84ff1106))) (q (q (w 0x21842b983231292 0x128c01084250ab6 0x1400184870012 0x2c5c64040358e96) (w 0x1fdc11187e3040a 0x30402a84cf041a 0x26cc0be82fd10ce 0x19d40c0829704c6)) (q (w 0x147c2218465114a 0xcc56b893f006a 0x1b9c2bc8bcd0946 0x543a289391292) (w 0x15cc191803f0c82 0x1ac4356893710c2 0x10942ad8cf70e12 0x243a580050042)))) (q (q (q (w 0x33a00ac003090e 0x17ac24582890082 0x1d143568015080a 0x1d2c212855b19ee) (w 0x1b9c2438641000a 0x5601080030012 0x19043378adf0501 0xcc186873e8067)) (q (w 0x8400a84a90be6 0x121c00486410dce 0x2600180050e96 0x21200ac003004d) (w 0x1ca00ac0150e9a 0xd840ec801b021e 0x3bc1df82fb044a 0xa3400a81e50136))) (q (q (w 0x1d2c39b86530366 0x1ac434e8009000a 0xe7c22f859e802b 0x1734012845704ea) (w 0x263c0cd863103e2 0x6e00480050e96 0x8607b81170a19 0x17bc00b874d1309)) (q (w 0x1d12013c00301f6 0x24010801b002a 0x1ab434e80f70a1a 0x9c2ad86e91a8e) (w 0xaa00ac74b000a 0x16442cb81d915e2 0xefc10a80e706c2 0x6cc1468635032e)))))) (q (q (q (q (q (w 0xc4439b8653048e 0x1d14034898e8037 0x8418881bf0036 0x1a7407b850d0012) (w 0x351c35780630d62 0x9c3a5855b0dd2 0x5430080050006 0x26b42e98986802b)) (q (w 0x6c3a6816a8037 0x226a00ac0150006 0x6e4d6898702c2 0x26144d581611131) (w 0x8400a801b0e9a 0x140048003004e 0x1b444d40158e96 0x8600189ad130e))) (q (q (w 0x26ac497821f1131 0x2ac010874d0d7a 0x540048005004e 0x12cc00e8156802b) (w 0x45c27084350a1a 0xdfc05584ff094a 0x76409b40218ab6 0x261c01e889a8057)) (q (w 0xc01380150042 0xd63a580050012 0x8444c831f11c1 0x140048027002a) (w 0xd43a6892f0e96 0x55c1c3801c802b 0x10d428684b3099a 0x2ac27f84a5022e)))) (q (q (q (w 0xc224401d8ab6 0xc09389868043 0x24ba01ac005007e 0xd43a686bd17da) (w 0x5600a8005007e 0x1c006800b016d 0x24842e98928800f 0x360df80a30017)) (q (w 0x34055813d000d 0x3201ac0050012 0x140048035022e 0xd60518420801b) (w 0x85c494400d801a 0x1d0c38380068077 0x1e374855b0bbe 0x292c2c287d510ed))) (q (q (w 0x143a5889b1116 0x3ba020c0090006 0x1ca023ccc5031e 0x43c10c82250cb6) (w 0xd7c01587d505ea 0x1d2c4c78385035a 0x540dd8013000a 0x11c006800903ca)) (q (w 0x3400a874b0376 0x11e002855b0012 0xc49885211251 0x2fb40028047007e) (w 0x1401f800316ce 0x5c3c74047808e 0x11c07d82bb0842 0xc006801316ce))))) (q (q (q (q (w 0x126c04c400d8012 0x74c0dd80a9163a 0xc2023c6410af2 0x107c2ad840d097e) (w 0x34023803f0316 0x143a58009002a 0x17ac02286fc8063 0x19042e786e7019e)) (q (w 0x1162ad8cf70d5a 0x264251862b0ce9 0xd40228405009b 0xc44c78385056e) (w 0x142bc80090e96 0xd600a800d0c82 0x168428284050089 0x9b435882f7074a))) (q (q (w 0x157c69b867519ee 0xe1400986410936 0xadc026835f056e 0x1d2c01a8031131e) (w 0x190400285790012 0x642006c015001a 0x68405c85030112 0x9c44584a90c0e)) (q (w 0x43407d80170012 0x56002800d0e96 0x3343b9816912fd 0x14e409283630f96) (w 0x2304139820901f2 0x29c2b1855f07ba 0x222c46e86070342 0x5c00480270842)))) (q (q (q (w 0x343a5810d01f6 0x560028015007e 0x54013c53b0841 0x143a5810d01f6) (w 0x1d340214015801a 0xc010c29d0042 0x1b0c0068413071e 0x14004801503ae)) (q (w 0x248404588a28063 0x85201ac9311102 0xe40038219074a 0x156c040824304da) (w 0x192443d8ca70342 0x2e425481bb0cee 0x7dc00b811a800f 0x1c07d85ef09ce))) (q (q (w 0x6ec6538617006a 0xc3a580310172 0x75c0e481d1001a 0x1e0028009002a) (w 0x1401881a10076 0x6201ac009001a 0x1040a483510412 0x222c43c88771126)) (q (w 0x1b7c10d803f03a2 0x240e481d70036 0xc00a81a5000a 0x2604000897e8033) (w 0x62fc8a2b1182 0x16ac35c80bb0215 0x1c1c26185530c06 0x329c01c85450c4a))))))) (q (q (q (q (q (q (w 0x64000824315be 0x92415b851f006a 0x13f4040817301da 0x7243a5855b0dd2) (w 0x1d40d084a9007e 0x1c0eb800d0436 0x24002801503a2 0x139a000c0310006)) (q (w 0x75c00080fb004e 0x60028009002a 0x34209838f0041 0x2d9c00480010026) (w 0x43c02840078006 0x19240c787d50022 0x2e40dd80470cee 0x1d2c0f280070952))) (q (q (w 0x4009800d000a 0xb400240118012 0x2440018b671126 0x3400384fd0ab6) (w 0x40098011000a 0x2d9c66340018012 0x156c048800b0006 0xfc006800709fa)) (q (w 0x60008011000a 0x5c0d08beb1301 0xfc003800101f6 0x2400680050022) (w 0x2482000c00316ce 0x902001c0010fe6 0x282002c26704da 0x89c13586430516)))) (q (q (q (w 0x1e035819d0482 0x1b6c004c0010dd9 0x323c494400b8d86 0x2202006c0011242) (w 0x249448f892f001e 0xcac0a040118002 0x467c40158dea 0x24e200dc00d0033)) (q (w 0x1b7c000801b0fe6 0x31f441b400d801a 0x43f9401b8002 0x437a402180b6) (w 0xd34060817e804f 0xf5401284db099e 0x1bc2012c5251412 0xc84013402d8002))) (q (q (w 0x467c89208063 0x51c0328036806b 0x13fc06c81cd027e 0xd3c29640378426) (w 0x126c4fa40399146 0x70c04d846d0132 0x130c0a9403b8ec6 0x27414140418e0e)) (q (w 0x1160cd8b428087 0xdfc06183690396 0x344237404d8ec2 0x6cc05e40518002) (w 0xe1c0de83b70336 0xd8402283c080ab 0x1660f2876703a2 0x16e3608001103d))))) (q (q (q (q (w 0x18f45eb40218042 0x66c0d9865f15c6 0x260202fc3b7052e 0x131a005c0210016) (w 0x14bc1cb4063802e 0xe2032c34f1146 0x18e201cc0010332 0x171c1f0842b000a)) (q (w 0x187404d81cf00ae 0x1a65b386f080af 0x152035c1bf004d 0x9a02ac36103ca) (w 0x2c009888b063e 0x844908021001a 0x3652889188017 0x31a40828a5f0a19))) (q (q (w 0xffc0ef80710a02 0x13140c183d08043 0xffc1b38b9b029e 0x992036c4fd08d2) (w 0x249457781c51a46 0x1ce38686c10002 0x3600080310019 0x92c0178c69051d)) (q (w 0x1240e980710a02 0x1acc1ff86410836 0x128c04c402f84b6 0x33dc35680330732) (w 0xc62bc87630ab6 0xb1445c81ab14e9 0x1345e285a31146 0x2bbc4408931091e)))) (q (q (q (w 0x1b04000892f123e 0x24bc48f800f001a 0x6ac409400f8002 0xb1445c863d052e) (w 0x52c4f483b91146 0x1d840268bc505ca 0x24c4007848f06fe 0x4497891f0022)) (q (w 0x3e492800d0016 0x1cc37a82d90f01 0x247c4978001124e 0x282416d804a8067) (w 0x17c41b801b10d6 0x6e00087310e66 0x26a400d80450185 0x72c1bf800b0c9e))) (q (q (w 0xb5c27781448037 0x66c0f78ae30e92 0x321a022c37f076e 0x1e44078c97004a) (w 0x263c1c381f1000e 0xdfc292870d0002 0x1e00581c70396 0x178c0ff89a90089)) (q (w 0x960e586e70bca 0x1c012801b0de9 0x228c01985a9038e 0x24bc48f801100a2) (w 0x34360800b0002 0x1e492800f0a4a 0x2c42b285750a81 0x52c36881350bc2)))))) (q (q (q (q (q (w 0x1a007c7610712 0x1aa003c00114a2 0x108400580070042 0x17404c40078146) (w 0x6e320876502f6 0x19043b28b1d00c6 0x2c00381bb03a6 0x8400e4007801a)) (q (w 0x64c0358767008e 0x1e005800d000e 0x19a006c1df00d9 0xb3c0d6821104be) (w 0x35c08081f300fa 0x84c1b780d90222 0xc34480f2803b 0x71c493801d1146))) (q (q (w 0x247c49289190016 0x193c596401d800e 0xb3c0d6806704a6 0x35c08081f300fa) (w 0x1b9c1b780d90222 0x26c11040258426 0x203c4938a090b52 0x6dc344857f01e6)) (q (w 0x9445182c50006 0x249448f848f003a 0x404785b71232 0x1c49786c10016) (w 0x5448c40038022 0x86010801d8002 0x2bca001c00b0006 0x2b6457781c5030a)))) (q (q (q (w 0x963868001124a 0xa4230847105e9 0x26c30e85c70b96 0x84c01285a9038e) (w 0x1c00580110e1a 0xe00580210006 0x1d740e0817b0131 0x544a440218046)) (q (w 0xbea011c001011e 0x1dc0148253059e 0x16a414d809b0c3a 0x36413c402583a6) (w 0x249c1a6834f01aa 0x247c0e2802500e6 0x84c0178919124a 0x1b9c32080210046))) (q (q (w 0x7400580070006 0x182c184400380b6 0xb4c033401d802e 0x170c03b83fb04a6) (w 0xa6c04d861d0ad6 0x1240e986e70b52 0x1094001801c805f 0x16cc17a40038006)) (q (w 0x171c2e5802908c2 0x16a40e3809b0c3a 0x207c008401d83ca 0xc00986c10002) (w 0x3c01e4011800e 0x1c00180930016 0x114c05985ba8053 0x15341c4809901be))))) (q (q (q (q (w 0x8040c685b7045a 0x24c448087610e02 0xa468f80130dce 0x79436080010126) (w 0x4400583ff000e 0x11842c440298006 0x171c2e5805707f6 0x77c2d4809b0c3a)) (q (w 0xf54575403387fe 0x61457d811500de 0x6e452986f510ca 0x220456c8927192e) (w 0x224201ec5250002 0xf436f8cbf1966 0x2d4014870d0066 0x4420981df07fe))) (q (q (w 0x79400986c10002 0x4600580070006 0x19040e98b1d0035 0x18200dc1bb0eca) (w 0x4449286df0d82 0x2c00380030036 0x59c021400380c6 0x156c373875f0b6e)) (q (w 0x1c00180230023 0x81c0bb40238016 0x297401c8041071a 0x1438384c30452) (w 0xf9c123824904ce 0x118431c83e9003e 0x171c2e583991232 0x16a40e3809b0c3a)))) (q (q (q (w 0xc008800d0ab6 0x16011800b000e 0x542ad80dd006d 0x249c1bd885500ca) (w 0x448c8aef15b2 0x1c002800d0022 0x16c011800b0006 0x109430582ea800b)) (q (w 0x92002c017000a 0x227401d802f03da 0x182c63785790dce 0x74c01884bf084a) (w 0x1c0058001000a 0x14a002c003002e 0x21d44bc8b95063e 0x24c4da89311196))) (q (q (w 0x228c0ea8926802b 0x207c4978881123e 0x34008801d002a 0x64c0238b010056) (w 0x4c0f2876700b2 0x1b040038003000a 0x1de4001c00b0002 0x1e0018034800b)) (q (w 0x222c0078965198d 0x1c49c89210026 0x1a4001800b000a 0x222c490831f0dbe) (w 0x400389390026 0x1bc2006c003000a 0x6bc28f84df0d02 0x24e40278695010e))))))))) (q (q (q (q (w 0x42a580f90032 0xc00289210dba 0x154610820a801f 0x1d841008695070e) (w 0x3c46080071272 0x25f4002800b0dce 0x3e006800312f6 0x344bd86dd0011)) (q (w 0x26001800f16ce 0x365b38cb31115 0x1c49c80e10026 0x400489210dbe) (w 0xb2004c0050006 0x24e418c802116ce 0x190449086df0036 0x2c37380050012))) (q (q (w 0xcec006400f8006 0x400389390026 0x3c4bd86dd03a6 0x2c00280091242) (w 0xc9401340038006 0x216c00140058006 0x437a80050026 0xc1948026800f)) (q (w 0x245dc80968013 0x1c00180050002 0x2e5dc888e8013 0x2412780071101) (w 0xc0008bb90006 0x4c57e893c800f 0x4003800b0002 0x9a000c003000a)))) (w 0x8003007e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h52 h60 h81 h91 h106 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2045150 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z932 u81 81),Z1800,(R Z2694 u124 124)⟩,⟨⟨Z290,(R Z3924 u91 91),Z290,Z290⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u57 Z2917 57)⟩,⟨⟨Z543,Z4036,Z543,Z543⟩,Z1343,Z2258,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z719,(R Z4117 u106 106),Z719,Z719⟩,(R u127 Z1583 127),Z2463,Z3333⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1013 u52 52),Z1845,Z2790⟩,⟨⟨Z400,Z3944,Z400,Z400⟩,Z1202,Z2049,(R u121 Z2933 121)⟩,⟨⟨Z592,(R (R Z4054 u91 91) u106 106),Z592,Z592⟩,(R u60 Z1407 60),Z2335,Z3199⟩,⟨⟨Z774,Z4141,Z774,Z774⟩,Z1636,Z2486,Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,(R u101 Z1891 101),(R u127 Z2837 127)⟩,⟨⟨Z459,(R Z3970 u106 106),Z459,Z459⟩,Z1228,(R u57 Z2083 57),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z614,Z4072,Z614,Z614⟩,(R u85 Z1482 85),(R Z2377 u106 106),(R u127 Z3259 127)⟩,⟨Z808,Z1658,Z2580,Z3568⟩⟩,⟨⟨⟨Z178,Z3897,Z178,Z178⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R Z2885 u52 52)⟩,⟨⟨(R Z508 u106 106),Z4009,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1311,(R Z2194 u44 44),(R u57 Z3013 57)⟩,⟨⟨(R Z668 u69 69),Z4090,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1538,Z2417,(R u127 Z3294 127)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1750,Z2639,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,Z1810,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3928,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R u57 Z2921 57)⟩,⟨⟨Z556,Z4040,Z556,Z556⟩,Z1364,(R u37 Z2278 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z736,Z4124,Z736,Z736⟩,(R u127 Z1595 127),Z2470,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1020,Z1852,Z2794⟩,⟨⟨Z404,(R Z3950 u106 106),Z404,Z404⟩,Z1216,Z2054,(R u121 Z2937 121)⟩,⟨⟨Z596,(R Z4058 u91 91),Z596,Z596⟩,(R u60 Z1412 60),Z2345,Z3207⟩,⟨⟨Z779,Z4149,Z779,Z779⟩,Z1641,(R u121 Z2516 121),Z3508⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1896 101),(R u127 Z2841 127)⟩,⟨⟨Z473,Z3977,Z473,Z473⟩,Z1232,(R Z2112 u106 106),(R u57 Z2953 57)⟩,⟨⟨Z619,Z4077,Z619,Z619⟩,(R u85 Z1493 85),Z2382,(R u127 Z3263 127)⟩,⟨Z813,(R u37 (R u1 Z1677 1) 37),Z2590,Z3574⟩⟩,⟨⟨⟨Z183,Z3904,Z183,Z183⟩,(R u85 Z1107 85),(R u101 Z1941 101),Z2891⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,Z1319,Z2203,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z678,Z4096,Z678,Z678⟩,Z1542,(R u127 Z2425 127),Z3304⟩,⟨Z899,(R Z1760 u106 106),Z2645,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,Z1817,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z333,Z3932,Z333,Z333⟩,(R u85 Z1170 85),Z2029,(R u57 Z2925 57)⟩,⟨⟨(R Z564 u91 91),Z4044,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1394,(R u101 Z2307 101),Z3162⟩,⟨⟨Z752,Z4129,Z752,Z752⟩,Z1613,Z2474,Z3412⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3792,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1028,Z1866,Z2798⟩,⟨⟨Z429,Z3956,Z429,Z429⟩,Z1220,Z2059,(R u121 Z2941 121)⟩,⟨⟨Z602,(R Z4063 u91 91),Z602,Z602⟩,Z1432,Z2358,(R u127 Z3245 127)⟩,⟨⟨Z786,Z4158,Z786,Z786⟩,Z1647,(R Z2562 u52 52),Z3517⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,(R u85 Z1073 85),Z1905,(R u127 Z2852 127)⟩,⟨⟨Z478,(R Z3985 u91 91),Z478,Z478⟩,(R u121 Z1271 121),(R Z2140 u44 44),(R u121 Z2977 121)⟩,⟨⟨Z647,(R Z4082 u106 106),Z647,Z647⟩,Z1519,(R Z2406 u63 63),(R u60 Z3277 60)⟩,⟨Z819,(R u101 (R u65 Z1703 65) 101),Z2594,Z3617⟩⟩,⟨⟨⟨Z187,Z3909,Z187,Z187⟩,(R u85 Z1111 85),(R u37 Z1961 37),Z2906⟩,⟨⟨Z524,Z4024,Z524,Z524⟩,Z1332,Z2217,(R (R u60 (R Z3075 u44 44) 60) u188 188)⟩,⟨⟨Z697,Z4104,Z697,Z697⟩,Z1546,Z2430,Z3317⟩,⟨Z922,Z1770,Z2677,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z988 u81 81) u91 91),(R (R Z1839 u44 44) u52 52),Z2764⟩,⟨⟨(R Z349 u69 69),Z3936,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1188,Z2043,(R u57 Z2929 57)⟩,⟨⟨(R Z587 u44 44),(R Z4050 u91 91),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u60 Z1401 60),(R u101 Z2320 101),Z3181⟩,⟨⟨Z760,Z4135,Z760,Z760⟩,Z1632,Z2480,Z3437⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,Z1870,Z2803⟩,⟨⟨(R u65 Z443 65),(R Z3965 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,Z2064,(R u121 Z2945 121)⟩,⟨⟨Z608,(R Z4068 u106 106),Z608,Z608⟩,Z1447,Z2370,(R u127 Z3255 127)⟩,⟨Z795,Z1654,Z2568,Z3528⟩⟩,⟨⟨⟨Z163,Z3878,Z163,Z163⟩,(R u21 Z1081 21),(R u101 Z1933 101),Z2863⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,Z1299,Z2170,Z2999⟩,⟨⟨Z657,Z4086,Z657,Z657⟩,Z1532,Z2413,(R u60 Z3283 60)⟩,⟨Z823,Z1726,(R Z2619 u52 52),Z3635⟩⟩,⟨⟨⟨Z258,Z3919,Z258,Z258⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z2911⟩,⟨⟨Z531,Z4030,Z531,Z531⟩,Z1337,Z2221,(R u57 Z3111 57)⟩,⟨⟨Z707,Z4112,Z707,Z707⟩,Z1551,(R Z2457 u44 44),Z3325⟩,⟨Z926,Z1796,Z2685,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z933 u81 81),Z1801,(R Z2695 u124 124)⟩,⟨⟨(R Z294 u69 69),Z3925,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R u57 Z2918 57)⟩,⟨⟨Z545,Z4037,Z545,Z545⟩,Z1346,Z2267,(R u121 Z3137 121)⟩,⟨⟨Z720,(R Z4119 u106 106),Z720,Z720⟩,Z1587,Z2465,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1014 u52 52),Z1849,Z2791⟩,⟨⟨Z401,(R Z3945 u91 91),Z401,Z401⟩,Z1213,Z2051,(R u121 Z2934 121)⟩,⟨⟨Z593,(R Z4055 u91 91),Z593,Z593⟩,Z1408,Z2336,Z3201⟩,⟨⟨Z775,Z4143,Z775,Z775⟩,Z1637,Z2487,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1046 21),(R u101 Z1892 101),Z2838⟩,⟨⟨Z466,Z3971,Z466,Z466⟩,Z1229,(R u121 Z2102 121),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z615,Z4073,Z615,Z615⟩,(R u85 Z1484 85),(R Z2378 u106 106),(R u127 Z3260 127)⟩,⟨Z809,Z1659,Z2586,Z3569⟩⟩,⟨⟨⟨Z179,Z3901,Z179,Z179⟩,(R u85 Z1104 85),(R u101 Z1938 101),Z2886⟩,⟨⟨(R Z509 u106 106),Z4013,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1312,(R Z2195 u44 44),(R u57 Z3014 57)⟩,⟨⟨(R Z669 u69 69),Z4092,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,(R u127 Z2418 127),(R u127 Z3298 127)⟩,⟨Z883,Z1751,Z2641,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,Z1811,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z308,(R Z3929 u106 106),Z308,Z308⟩,(R u85 Z1167 85),Z2009,(R u57 Z2922 57)⟩,⟨⟨(R Z559 u91 91),Z4041,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1365,(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨⟨Z747,Z4125,Z747,Z747⟩,(R u127 Z1599 127),Z2471,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1021,Z1859,Z2795⟩,⟨⟨Z405,Z3951,Z405,Z405⟩,Z1217,Z2055,(R u121 Z2938 121)⟩,⟨⟨Z597,(R Z4059 u91 91),Z597,Z597⟩,(R u60 Z1413 60),Z2346,Z3208⟩,⟨⟨Z781,Z4150,Z781,Z781⟩,Z1643,(R Z2537 u81 81),Z3509⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,(R u85 Z1064 85),(R u101 Z1898 101),Z2842⟩,⟨⟨Z475,Z3979,Z475,Z475⟩,Z1235,Z2135,(R u57 Z2954 57)⟩,⟨⟨Z621,Z4079,Z621,Z621⟩,Z1496,Z2389,Z3264⟩,⟨Z815,(R u37 (R u1 Z1678 1) 37),Z2591,Z3577⟩⟩,⟨⟨⟨Z184,Z3906,Z184,Z184⟩,(R u85 Z1108 85),Z1957,Z2895⟩,⟨⟨Z518,Z4020,Z518,Z518⟩,Z1320,Z2204,(R u121 Z3039 121)⟩,⟨⟨Z684,Z4099,Z684,Z684⟩,Z1543,Z2426,Z3305⟩,⟨Z904,(R Z1762 u106 106),Z2646,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,Z1818,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z335,Z3933,Z335,Z335⟩,(R u85 Z1171 85),Z2030,(R u57 Z2926 57)⟩,⟨⟨Z565,Z4045,Z565,Z565⟩,Z1396,(R u101 Z2310 101),Z3172⟩,⟨⟨Z753,Z4131,Z753,Z753⟩,Z1619,Z2475,Z3432⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1030,Z1867,Z2799⟩,⟨⟨(R u65 Z434 65),Z3957,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,Z2060,(R u121 Z2942 121)⟩,⟨⟨Z604,Z4065,Z604,Z604⟩,Z1434,Z2359,(R u127 Z3246 127)⟩,⟨⟨Z790,Z4159,Z790,Z790⟩,Z1648,(R Z2563 u52 52),Z3521⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),Z2855⟩,⟨⟨Z480,Z3987,Z480,Z480⟩,(R u121 Z1280 121),(R Z2141 u44 44),(R u121 Z2979 121)⟩,⟨⟨Z648,Z4083,Z648,Z648⟩,Z1527,Z2409,Z3278⟩,⟨Z820,(R u101 (R u65 Z1704 65) 101),(R Z2615 u52 52),Z3619⟩⟩,⟨⟨⟨Z189,Z3914,Z189,Z189⟩,(R u85 Z1112 85),(R u37 Z1969 37),Z2907⟩,⟨⟨Z528,Z4025,Z528,Z528⟩,Z1333,Z2218,(R (R u60 (R (R Z3076 u44 44) u52 52) 60) u188 188)⟩,⟨⟨Z698,Z4105,Z698,Z698⟩,Z1547,Z2435,Z3318⟩,⟨Z923,Z1771,Z2679,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,(R (R Z1842 u44 44) u52 52),Z2770⟩,⟨⟨(R Z350 u69 69),Z3938,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1194,Z2045,(R u121 Z2930 121)⟩,⟨⟨(R Z588 u44 44),(R Z4051 u91 91),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1402,(R u101 Z2322 101),Z3182⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,Z1633,Z2482,Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨(R u65 Z446 65),Z3966,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,(R u57 Z2067 57),Z2946⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,(R u21 Z1449 21),Z2371,(R u127 Z3256 127)⟩,⟨Z804,Z1655,Z2573,Z3563⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,(R u21 Z1083 21),(R u101 Z1934 101),(R Z2880 u52 52)⟩,⟨⟨Z499,Z3999,Z499,Z499⟩,Z1300,(R Z2191 u44 44),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z660,Z4087,Z660,Z660⟩,Z1533,(R u127 Z2414 127),Z3284⟩,⟨Z824,Z1729,Z2626,Z3639⟩⟩,⟨⟨⟨Z261,Z3920,Z261,Z261⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u57 Z2914 57)⟩,⟨⟨Z532,Z4032,Z532,Z532⟩,Z1338,Z2222,(R u57 Z3112 57)⟩,⟨⟨Z710,(R Z4114 u106 106),Z710,Z710⟩,Z1552,(R Z2458 u44 44),Z3327⟩,⟨Z927,Z1797,Z2686,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,Z1808,(R Z2698 u124 124)⟩,⟨⟨(R Z295 u69 69),Z3926,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1158 85),(R u101 Z1997 101),(R u57 Z2919 57)⟩,⟨⟨Z547,Z4038,Z547,Z547⟩,Z1362,(R (R Z2273 u106 106) u124 124),(R u121 Z3138 121)⟩,⟨⟨Z723,(R Z4120 u106 106),Z723,Z723⟩,(R u127 Z1588 127),Z2466,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1016,Z1850,Z2792⟩,⟨⟨Z402,Z3946,Z402,Z402⟩,Z1214,Z2052,(R u121 Z2935 121)⟩,⟨⟨Z594,(R Z4056 u91 91),Z594,Z594⟩,(R u60 Z1409 60),Z2341,Z3205⟩,⟨⟨Z777,Z4144,Z777,Z777⟩,Z1638,Z2488,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3841,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z2839⟩,⟨⟨Z471,Z3972,Z471,Z471⟩,Z1230,(R u121 Z2106 121),(R u57 Z2951 57)⟩,⟨⟨Z616,Z4074,Z616,Z616⟩,(R u85 Z1487 85),(R Z2380 u106 106),(R u127 Z3261 127)⟩,⟨Z810,(R u37 (R u1 Z1666 1) 37),Z2588,Z3570⟩⟩,⟨⟨⟨Z181,(R Z3902 u91 91),Z181,Z181⟩,(R u85 Z1105 85),(R u101 Z1939 101),Z2888⟩,⟨⟨(R Z510 u106 106),Z4017,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1313,Z2198,(R u57 Z3015 57)⟩,⟨⟨(R Z670 u69 69),Z4094,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,(R u127 Z2420 127),(R u127 Z3299 127)⟩,⟨Z896,Z1754,Z2642,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,Z1813,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z309,Z3930,Z309,Z309⟩,(R u85 Z1168 85),Z2011,(R u57 Z2923 57)⟩,⟨⟨(R Z561 u91 91),Z4042,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1366,(R u37 Z2291 37),Z3158⟩,⟨⟨Z749,Z4126,Z749,Z749⟩,(R Z1600 u91 91),Z2472,Z3399⟩⟩,⟨⟨⟨Z87,Z3789,Z87,Z87⟩,Z1022,Z1862,Z2796⟩,⟨⟨(R u1 Z408 1),Z3952,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,Z2056,(R u121 Z2939 121)⟩,⟨⟨Z598,(R Z4060 u91 91),Z598,Z598⟩,(R u60 Z1414 60),Z2347,Z3209⟩,⟨⟨Z782,Z4152,Z782,Z782⟩,Z1644,Z2541,Z3512⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,(R u85 Z1066 85),(R u101 Z1901 101),(R u127 Z2849 127)⟩,⟨⟨Z476,Z3981,Z476,Z476⟩,(R u57 Z1239 57),(R Z2138 u44 44),(R u57 Z2955 57)⟩,⟨⟨Z622,Z4080,Z622,Z622⟩,Z1500,Z2395,(R u60 Z3275 60)⟩,⟨Z816,(R u101 (R u65 Z1692 65) 101),Z2592,Z3578⟩⟩,⟨⟨⟨Z185,(R Z3907 u106 106),Z185,Z185⟩,(R u85 Z1109 85),(R u37 Z1959 37),Z2897⟩,⟨⟨Z519,Z4021,Z519,Z519⟩,Z1325,Z2205,(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u188 188)⟩,⟨⟨Z688,Z4100,Z688,Z688⟩,Z1544,(R u127 Z2427 127),Z3306⟩,⟨Z920,(R Z1763 u106 106),Z2674,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,Z981,Z1819,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z343,Z3934,Z343,Z343⟩,Z1180,Z2031,(R u57 Z2927 57)⟩,⟨⟨Z577,Z4046,Z577,Z577⟩,Z1397,(R u101 Z2311 101),Z3173⟩,⟨⟨Z756,Z4133,Z756,Z756⟩,Z1625,Z2476,Z3433⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1035,Z1868,Z2801⟩,⟨⟨(R u65 Z437 65),Z3959,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2062,(R u121 Z2943 121)⟩,⟨⟨Z606,Z4066,Z606,Z606⟩,Z1437,Z2365,(R u127 Z3247 127)⟩,⟨⟨Z792,Z4163,Z792,Z792⟩,Z1649,(R Z2565 u52 52),Z3524⟩⟩,⟨⟨⟨Z160,Z3876,Z160,Z160⟩,(R u21 Z1078 21),(R u37 Z1913 37),Z2859⟩,⟨⟨Z488,Z3990,Z488,Z488⟩,Z1288,Z2142,(R u121 Z2981 121)⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,Z1529,(R u127 Z2411 127),(R u60 Z3281 60)⟩,⟨Z821,Z1712,(R Z2616 u52 52),Z3620⟩⟩,⟨⟨⟨Z190,Z3916,Z190,Z190⟩,Z1128,(R u37 Z1970 37),Z2909⟩,⟨⟨Z529,Z4028,Z529,Z529⟩,Z1335,Z2219,(R (R u60 (R (R Z3077 u44 44) u52 52) 60) u188 188)⟩,⟨⟨Z700,Z4109,Z700,Z700⟩,Z1549,Z2438,Z3321⟩,⟨Z924,Z1773,Z2680,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1003,(R (R Z1843 u44 44) u52 52),Z2771⟩,⟨⟨(R Z352 u69 69),Z3940,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1200,Z2046,(R u121 Z2931 121)⟩,⟨⟨(R Z590 u44 44),(R Z4052 u91 91),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u60 Z1403 60),Z2325,Z3183⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,Z1634,Z2484,Z3454⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u101 Z1889 101),Z2806⟩,⟨⟨(R u65 Z449 65),Z3967,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1226,(R u57 Z2070 57),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z612,Z4070,Z612,Z612⟩,(R u85 Z1475 85),Z2375,(R u127 Z3257 127)⟩,⟨Z806,Z1656,Z2574,Z3564⟩⟩,⟨⟨⟨Z175,Z3895,Z175,Z175⟩,(R u21 Z1085 21),(R u101 Z1935 101),(R Z2881 u52 52)⟩,⟨⟨Z502,Z4001,Z502,Z502⟩,Z1309,(R Z2192 u44 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z665 u69 69),Z4088,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1536,Z2415,(R u127 Z3292 127)⟩,⟨Z825,Z1732,Z2627,Z3652⟩⟩,⟨⟨⟨Z262,Z3922,Z262,Z262⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R u57 Z2915 57)⟩,⟨⟨Z539,(R Z4034 u91 91),Z539,Z539⟩,Z1339,Z2254,(R u57 Z3124 57)⟩,⟨⟨Z715,(R Z4115 u106 106),Z715,Z715⟩,Z1553,Z2459,Z3328⟩,⟨Z929,Z1798,Z2689,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,Z1809,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z297 u69 69),Z3927,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R u57 Z2920 57)⟩,⟨⟨Z551,(R Z4039 u106 106),Z551,Z551⟩,Z1363,(R (R Z2275 u106 106) u124 124),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z724,(R Z4122 u106 106),Z724,Z724⟩,(R u127 Z1589 127),Z2468,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1019,Z1851,Z2793⟩,⟨⟨Z403,Z3947,Z403,Z403⟩,Z1215,Z2053,(R u121 Z2936 121)⟩,⟨⟨Z595,(R Z4057 u91 91),Z595,Z595⟩,(R u60 Z1410 60),Z2342,Z3206⟩,⟨⟨Z778,Z4146,Z778,Z778⟩,Z1640,(R u57 Z2490 57),Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R u101 Z1895 101),(R u127 Z2840 127)⟩,⟨⟨Z472,Z3976,Z472,Z472⟩,Z1231,(R u121 Z2109 121),(R u57 Z2952 57)⟩,⟨⟨Z617,Z4075,Z617,Z617⟩,(R u85 Z1488 85),(R Z2381 u106 106),(R u127 Z3262 127)⟩,⟨Z812,(R u37 (R u1 Z1672 1) 37),Z2589,Z3572⟩⟩,⟨⟨⟨Z182,Z3903,Z182,Z182⟩,(R u85 Z1106 85),(R u101 Z1940 101),Z2889⟩,⟨⟨(R Z511 u106 106),(R Z4018 u91 91),(R Z511 u106 106),(R Z511 u106 106)⟩,Z1314,Z2201,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z671,Z4095,Z671,Z671⟩,Z1541,(R u127 Z2424 127),(R u127 Z3300 127)⟩,⟨Z898,Z1757,Z2644,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3759,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z968,Z1814,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z331,Z3931,Z331,Z331⟩,(R u85 Z1169 85),Z2028,(R u57 Z2924 57)⟩,⟨⟨(R Z563 u91 91),Z4043,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1367,(R u101 Z2304 101),Z3160⟩,⟨⟨Z751,Z4128,Z751,Z751⟩,Z1606,Z2473,Z3410⟩⟩,⟨⟨⟨Z88,Z3791,Z88,Z88⟩,Z1027,Z1865,Z2797⟩,⟨⟨(R u1 Z417 1),Z3953,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1219,Z2057,(R u121 Z2940 121)⟩,⟨⟨Z601,(R Z4061 u91 91),Z601,Z601⟩,Z1431,Z2348,Z3210⟩,⟨⟨Z784,Z4155,Z784,Z784⟩,Z1646,Z2548,Z3515⟩⟩,⟨⟨⟨Z151,Z3871,Z151,Z151⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R u127 Z2850 127)⟩,⟨⟨Z477,Z3983,Z477,Z477⟩,(R u121 Z1268 121),(R Z2139 u44 44),(R u57 Z2956 57)⟩,⟨⟨Z645,(R Z4081 u106 106),Z645,Z645⟩,Z1516,Z2400,(R u60 Z3276 60)⟩,⟨Z818,(R u101 (R u65 Z1698 65) 101),Z2593,Z3579⟩⟩,⟨⟨⟨Z186,Z3908,Z186,Z186⟩,(R u85 Z1110 85),(R u37 Z1960 37),Z2901⟩,⟨⟨Z522,(R Z4023 u106 106),Z522,Z522⟩,Z1331,Z2214,(R (R u60 (R Z3074 u52 52) 60) u188 188)⟩,⟨⟨Z694,(R Z4103 u106 106),Z694,Z694⟩,Z1545,(R u127 Z2428 127),Z3310⟩,⟨Z921,Z1765,Z2676,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z983 u81 81) u91 91),Z1822,Z2753⟩,⟨⟨Z344,Z3935,Z344,Z344⟩,Z1182,Z2042,(R u57 Z2928 57)⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,(R u60 Z1398 60),(R u101 Z2317 101),Z3179⟩,⟨⟨Z757,Z4134,Z757,Z757⟩,Z1631,Z2479,Z3436⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1036,Z1869,Z2802⟩,⟨⟨(R u65 Z441 65),Z3964,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1223,Z2063,(R u121 Z2944 121)⟩,⟨⟨Z607,Z4067,Z607,Z607⟩,(R (R Z1444 u91 91) u124 124),Z2369,(R u127 Z3252 127)⟩,⟨Z793,Z1653,(R Z2567 u52 52),Z3525⟩⟩,⟨⟨⟨Z161,Z3877,Z161,Z161⟩,(R u21 Z1080 21),(R u101 Z1932 101),Z2861⟩,⟨⟨Z491,(R Z3995 u106 106),Z491,Z491⟩,Z1290,(R Z2143 u44 44),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z654,Z4085,Z654,Z654⟩,Z1530,Z2412,(R u60 Z3282 60)⟩,⟨Z822,Z1724,(R Z2618 u52 52),Z3632⟩⟩,⟨⟨⟨Z247,Z3918,Z247,Z247⟩,Z1129,(R u37 Z1972 37),Z2910⟩,⟨⟨Z530,Z4029,Z530,Z530⟩,Z1336,Z2220,(R (R u60 (R (R Z3078 u44 44) u52 52) 60) u188 188)⟩,⟨⟨Z704,Z4110,Z704,Z704⟩,Z1550,(R Z2456 u44 44),Z3322⟩,⟨Z925,Z1785,Z2683,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1011 u52 52),(R (R Z1844 u44 44) u52 52),Z2777⟩,⟨⟨Z379,Z3943,Z379,Z379⟩,Z1201,Z2048,(R u121 Z2932 121)⟩,⟨⟨(R Z591 u44 44),(R Z4053 u91 91),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u60 Z1404 60),Z2329,Z3184⟩,⟨⟨Z773,Z4139,Z773,Z773⟩,Z1635,Z2485,Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1040,(R u101 Z1890 101),Z2812⟩,⟨⟨Z455,Z3969,Z455,Z455⟩,Z1227,(R u57 Z2074 57),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z613,Z4071,Z613,Z613⟩,(R u85 Z1481 85),(R Z2376 u106 106),(R u127 Z3258 127)⟩,⟨Z807,Z1657,Z2579,Z3566⟩⟩,⟨⟨⟨Z176,Z3896,Z176,Z176⟩,Z1102,(R u101 Z1936 101),(R Z2884 u52 52)⟩,⟨⟨(R Z507 u106 106),Z4006,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1310,(R Z2193 u44 44),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z666 u69 69),Z4089,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1537,(R u127 Z2416 127),(R u127 Z3293 127)⟩,⟨Z827,Z1734,Z2632,Z3653⟩⟩,⟨⟨⟨Z285,Z3923,Z285,Z285⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R u57 Z2916 57)⟩,⟨⟨Z542,Z4035,Z542,Z542⟩,Z1340,Z2256,(R Z3129 u63 63)⟩,⟨⟨Z718,(R Z4116 u106 106),Z718,Z718⟩,Z1582,(R Z2461 u44 44),Z3331⟩,⟨(R Z930 u81 81),Z1799,Z2692,Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
