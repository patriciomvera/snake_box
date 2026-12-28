import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 11732417495893935570990) (lf 6913040483)) (node (node (lf 86321394720901) (lf 3178845) (lf 86321394720901) (lf 86321394720901)) (lf 7315365933) (lf 12027736550504854511622) (lf 128108608430249)) (node (node (lf 10182836931262867980292) (lf 105563719991326) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8855301943827497320616) (lf 6375989263) (lf 9445818464107210014896)) (node (lf 18144022421519) (lf 4094124083) (lf 8191327264458147414166) (lf 1153060609606975676))) (node (node (node (lf 4630814725) (lf 3309863) (lf 4630814725) (lf 4630814725)) (lf 96218610196615) (lf 12819292335) (lf 8707908163813707907236)) (node (node (lf 113810124972175) (lf 3309933) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 44535120437257) (lf 13429788193594314358860)) (node (node (lf 10256777031044682629126) (lf 125356405981236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1482805) (lf 62128917192781) (lf 2007267)) (node (lf 8191075032088930599054) (lf 1548349) (lf 794715) (lf 17249050865))) (node (node (node (lf 2617434119) (lf 3178813) (lf 2617434119) (lf 2617434119)) (lf 26940786663433) (lf 141300197744829) (lf 128108608413863)) (node (node (lf 2951695242168969052172) (lf 86871082516496) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 8781505959783715618958) (lf 8560262142083443769480) (lf 1135037413527748780)) (node (node (lf 10404369013426366930962) (lf 126456722931776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9002857885867424645268) (lf 114912724066449) (lf 16443547829)) (node (lf 10625756967207516209168) (lf 95509714830349899919622172) (lf 52232641437727) (lf 3260675))) (node (node (node (lf 40133315338247) (lf 3293509) (lf 40133315338247) (lf 40133315338247)) (lf 8560118009301034107016) (lf 125907840311429) (lf 7047274537)) (node (node (lf 3025491222364862709779) (lf 1867876) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91882494582086001678942224) (lf 14027432133) (lf 1080995317645164718)) (node (node (lf 2214830101) (lf 138553498501216) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 14698569875) (lf 1702428837122097210)) (node (lf 55528894308389) (lf 139100905971885) (lf 14966972575) (lf 3326223)))) (node (node (node (node (lf 1106053) (lf 3293473) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 11732412989545260630046) (lf 1876069)) (node (node (lf 95118293049477) (lf 3342685) (lf 95118293049477) (lf 95118293049477)) (lf 15906250925) (lf 127008023060679) (lf 132506789159081)) (node (node (lf 98966516703378) (lf 125354929586206) (lf 98966516703378) (lf 98966516703378)) (lf 3959857203) (lf 14027448463) (lf 9445818463007429755056)) (node (lf 52231030448159) (lf 4228341787) (lf 9076798001593970114710) (lf 17249034431))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (lf 127004935774343) (lf 1581121) (lf 1892455)) (node (node (lf 927837190414786694) (lf 3285391) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 468418346611146760) (lf 139104396091621)) (node (node (lf 100615985488007) (lf 105565330604086) (lf 100615985488007) (lf 100615985488007)) (lf 33538661720085) (lf 62128917192721) (lf 2023651)) (node (lf 1318945) (lf 33539064504349) (lf 1024097) (lf 17248952513))) (node (node (node (lf 10134560903) (lf 3309885) (lf 10134560903) (lf 10134560903)) (lf 468400752277372964) (lf 9445602264933595480224) (lf 9076843046387410583718)) (node (node (lf 6493974569610265067656) (lf 123154966773776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688745) (lf 181425459019852) (lf 1648379043718676558)) (node (node (lf 120407060603027) (lf 123158724870216) (lf 120407060603027) (lf 120407060603027)) (lf 30239992635415) (lf 132506252353737) (lf 7986798679)) (node (lf 123705863954577) (lf 106115557187741) (lf 15101321435) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 3293511) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 163831125229612) (lf 1630279) (lf 7047258185)) (node (node (lf 12013723795) (lf 86871887822876) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 13758931085) (lf 508967238281003088)) (node (node (lf 103914654638235) (lf 131956831289446) (lf 103914654638235) (lf 103914654638235)) (lf 9076626847213796245654) (lf 5503483924) (lf 2056411)) (node (lf 10773132750418941878276) (lf 9298023808194401697964) (lf 53332689952801) (lf 3293461)))) (node (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 106115691372703) (lf 59930162274341)) (node (node (lf 918828891648401540) (lf 3342687) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 127008023044231) (lf 1080992018976014504)) (node (node (lf 30238650327059) (lf 105564391079976) (lf 30238650327059) (lf 30238650327059)) (lf 3959840787) (lf 16040845519) (lf 1007715)) (node (lf 52231030431767) (lf 4501284810151336230938) (lf 15034163400) (lf 16846151871))) (node (node (node (lf 13221666949) (lf 3178801) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 35738221944865) (lf 56631493189671)) (node (node (lf 44531361898505) (lf 3162491) (lf 44531361898505) (lf 44531361898505)) (lf 12819243183) (lf 128107132035271) (lf 139104396091565)) (node (node (lf 819742003734659206) (lf 125356540198966) (lf 819742003734659206) (lf 819742003734659206)) (lf 32988905898004) (lf 101553901350691461298487312) (lf 2056403)) (node (lf 53328528793617) (lf 68723839311925) (lf 1024029) (lf 141304224555201))) (node (node (node (lf 11208351879) (lf 3277119) (lf 11208351879) (lf 11208351879)) (lf 97318121824421) (lf 5167980613) (lf 62129454243941)) (node (node (lf 7674638256168252850312) (lf 1294366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941055115281) (lf 14631420108) (lf 132507192058063)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 531458844581576726) (lf 8855378520966094717072) (lf 2023639)) (node (lf 123708011454621) (lf 139100906021021) (lf 123710025162911) (lf 3293449))) (node (node (node (lf 110512261111943) (lf 3244363) (lf 110512261111943) (lf 110512261111943)) (lf 12483674284) (lf 56630687899719) (lf 7584161833)) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 5436465223) (lf 508966138500743216)) (node (lf 720662262378037388) (lf 101717107974313) (lf 423386199232135190) (lf 8389615725)) (node (lf 95119098552453) (lf 1564735) (lf 141302345441489) (lf 3277079)))) (node (node (node (node (lf 1409392645) (lf 3162407) (lf 1409392645) (lf 1409392645)) (lf 10846928735012546469894) (lf 105015911309471) (lf 486445941139210276)) (node (node (lf 87420906365063) (lf 3342691) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 1646665) (lf 62129722662957)) (node (node (lf 47830836371463) (lf 100067638165556) (lf 47830836371463) (lf 47830836371463)) (lf 12148170899) (lf 53331750412361) (lf 679987)) (node (lf 88521357615247) (lf 12819325083) (lf 745499) (lf 1153058960070918334))) (node (node (node (lf 1543577607) (lf 3326257) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 292768064666468384) (lf 4353900032388126785574)) (node (node (lf 44532435656713) (lf 3309947) (lf 44532435656713) (lf 44532435656713)) (lf 16040452263) (lf 8560262142083443769540) (lf 130307497500845)) (node (node (lf 50029859676187) (lf 109964048269376) (lf 50029859676187) (lf 50029859676187)) (lf 9002857885867424759972) (lf 132506252353743) (lf 1728691)) (node (lf 53330676293649) (lf 33538661785629) (lf 53332690001999) (lf 3187075))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123428) (lf 6778560517) (lf 7584161895)) (node (node (lf 1812111379) (lf 1572928) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 630853) (lf 16040911055)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 679955) (lf 16577650871)) (node (lf 1351717) (lf 106115557073053) (lf 122610245099679) (lf 3326221))) (node (node (node (lf 110512261177481) (lf 3178833) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 56630151012359) (lf 128108608659657)) (node (node (lf 29139004465157) (lf 131951865233436) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833297) (lf 6375989319) (lf 132507192074449)) (node (lf 846764701413179532) (lf 105565532897448) (lf 119311441649815) (lf 139105067180221)) (node (lf 125905424130181) (lf 35738356211743) (lf 1153045214564909216) (lf 3195163))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 155653) (lf 155653)) (lf 1026915284316102788) (lf 11732417495893935570974) (lf 194620404039779)) (node (node (lf 95117487743109) (lf 3244381) (lf 95117487743109) (lf 95117487743109)) (lf 3984766962290204639244) (lf 118211393167559) (lf 132506789388489)) (node (node (lf 99516339626131) (lf 109961766567966) (lf 99516339626131) (lf 99516339626131)) (lf 8855234388183685070992) (lf 4058707078566841466894) (lf 8892402629997261095088)) (node (lf 34636831121431) (lf 4094124059) (lf 9076798002144061571222) (lf 1153060609606910140))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 12819292319) (lf 9003056068993060733092)) (node (node (lf 113811198713999) (lf 3342701) (lf 113811198713999) (lf 113811198713999)) (lf 3154436111) (lf 468418346611163204) (lf 13429734148748914294828)) (node (node (lf 100615985488019) (lf 126455917625396) (lf 100615985488019) (lf 100615985488019)) (lf 33538661834789) (lf 62128917192777) (lf 2007251)) (node (lf 8191210140627843104918) (lf 35738222026805) (lf 1024091) (lf 17249050849))) (node (node (node (lf 4764917767) (lf 3195197) (lf 4764917767) (lf 4764917767)) (lf 57727649128487) (lf 141300197728433) (lf 131407143297191)) (node (node (lf 2951695242168969035784) (lf 100065222246416) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1450033) (lf 647245) (lf 1957999)) (node (node (lf 87421711769747) (lf 131954281152576) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 132506252353741) (lf 974951)) (node (lf 88521357631633) (lf 95509714816837451367415836) (lf 12913153249393756454942) (lf 3293443))) (node (node (node (lf 40134925950983) (lf 3342661) (lf 40134925950983) (lf 40134925950983)) (lf 385069) (lf 112163609419908) (lf 7584161893)) (node (node (lf 10134659219) (lf 1884262) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491191824) (lf 15906513101) (lf 1974385)) (node (node (lf 1946329101) (lf 126459138850916) (lf 1946329101) (lf 1946329101)) (lf 7010591510958326464662) (lf 119861130453138) (lf 2072827)) (node (lf 55528088969221) (lf 139100905971869) (lf 1843297) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1204357) (lf 1204357)) (lf 25841275035655) (lf 106115691405495) (lf 59930162520133)) (node (node (lf 112710479093893) (lf 3211615) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 118210990497927) (lf 1080992019110461608)) (node (node (lf 98966046916740) (lf 126454441230366) (lf 98966046916740) (lf 98966046916740)) (lf 3557187603) (lf 14966972615) (lf 1007735)) (node (lf 17044242358287) (lf 8254906427) (lf 123709622509769) (lf 17248936159))) (node (node (node (lf 11074117765) (lf 3260715) (lf 11074117765) (lf 11074117765)) (lf 100617059360903) (lf 35738356260913) (lf 57731273252903)) (node (node (lf 927837191354310790) (lf 3309935) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449468943) (lf 114912455614661) (lf 132507057823949)) (node (node (lf 118208171532423) (lf 109963377180726) (lf 118208171532423) (lf 118208171532423)) (lf 32988906012708) (lf 101553901350691461298487368) (lf 2023635)) (node (lf 35736342749213) (lf 68723570860085) (lf 794653) (lf 17248821441))) (node (node (node (lf 11208302727) (lf 3326269) (lf 11208302727) (lf 11208302727)) (lf 468396903785332744) (lf 9445602264933327044768) (lf 9076870068535266164902)) (node (node (lf 7674566190327676371080) (lf 125353990062096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622097) (lf 1695949) (lf 1648379043718479918)) (node (node (lf 120409073885339) (lf 125357748158536) (lf 120409073885339) (lf 120409073885339)) (lf 34638307581975) (lf 123709085524113) (lf 7986798647)) (node (lf 123708011454623) (lf 139101174472891) (lf 123710025195679) (lf 3178761))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1433773) (lf 47834058006599) (lf 7047258153)) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 15906480269) (lf 508967238281003056)) (node (node (lf 86322065875085) (lf 138553901154406) (lf 86322065875085) (lf 86322065875085)) (lf 9076653869361651826838) (lf 1761367) (lf 2056379)) (node (lf 10773348923201055662084) (lf 9298023808194401697948) (lf 6510223393) (lf 3326229)))) (node (node (node (node (lf 1409359877) (lf 3260709) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 12953575607) (lf 486445941139456068)) (node (node (lf 25840603766799) (lf 3162467) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 963883583378350214) (lf 1941613)) (node (node (lf 47830836371475) (lf 109962437656616) (lf 47830836371475) (lf 47830836371475)) (lf 11289668611578937106450) (lf 16040714383) (lf 1007667)) (node (lf 2287540397372235497486) (lf 12819341499) (lf 1794139) (lf 16040845503))) (node (node (node (lf 13221798021) (lf 3244337) (lf 13221798021) (lf 13221798021)) (lf 819750800968704134) (lf 292768064666468384) (lf 61029808136231)) (node (node (lf 44533509398543) (lf 3187075) (lf 44533509398543) (lf 44533509398543)) (lf 16040468655) (lf 128106595147913) (lf 132507057627309)) (node (node (lf 963857191810515078) (lf 126456051843126) (lf 963857191810515078) (lf 963857191810515078)) (lf 103916265447589) (lf 123709085573321) (lf 2056371)) (node (lf 53330676293663) (lf 35738221912093) (lf 12839492374438240419868) (lf 141303419248833))) (node (node (node (lf 13355835527) (lf 3309887) (lf 13355835527) (lf 13355835527)) (lf 128105521160359) (lf 6778593349) (lf 7047274597)) (node (node (lf 7674638256168252833928) (lf 1376296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695672361) (lf 1679437) (lf 132507192058031)) (node (node (lf 981871590655615122) (lf 123159664394326) (lf 981871590655615122) (lf 981871590655615122)) (lf 531454995955236886) (lf 1728595) (lf 2023607)) (node (lf 123708011454609) (lf 106115557138605) (lf 15101321423) (lf 3178765))) (node (node (node (lf 92918464454789) (lf 3260747) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 47833655336967) (lf 62129453998121)) (node (node (lf 29139004465171) (lf 117658213859356) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 6376005711) (lf 141303419363565)) (node (lf 846764701413228692) (lf 106115288719529) (lf 531476438915366934) (lf 8389615677)) (node (lf 125905692598437) (lf 35738356244535) (lf 141302345441441) (lf 3293463)))) (node (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (lf 10847144907794660253702) (lf 12819325111) (lf 130307766132933)) (node (node (lf 96216999387271) (lf 3178861) (lf 96216999387271) (lf 96216999387271)) (lf 4228259887) (lf 44535120453701) (lf 68727060930637)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 62127843434569) (lf 549504032302579762)) (node (lf 105014166282395) (lf 16845889723) (lf 14698569883) (lf 1153058959534047422))) (node (node (node (lf 2617319431) (lf 3162419) (lf 2617319431) (lf 2617319431)) (lf 26940786663461) (lf 35738289045536) (lf 4353927054535982366758)) (node (node (lf 44533509529617) (lf 3342715) (lf 44533509529617) (lf 44533509529617)) (lf 12819226767) (lf 7969930299079227113608) (lf 139104127393965)) (node (node (lf 50031738740763) (lf 117660629778496) (lf 50031738740763) (lf 50031738740763)) (lf 9002857885867424759956) (lf 123709085573265) (lf 9224480056518695862450)) (node (lf 10625612834976808796176) (lf 68723570810925) (lf 53332690001951) (lf 3195139))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 11953940561512800755716) (lf 62129454243913)) (node (node (lf 3422724115) (lf 1638472) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 7315497029) (lf 16040911023)) (node (node (lf 1946378261) (lf 125359358771296) (lf 1946378261) (lf 1946378261)) (lf 101717107859607) (lf 5839151123) (lf 2056315)) (node (lf 29140078370853) (lf 139101174472877) (lf 14967070879) (lf 3211535))) (node (node (node (lf 900799099506311300) (lf 3211601) (lf 900799099506311300) (lf 900799099506311300)) (lf 4094009381) (lf 56630687883271) (lf 128108608659625)) (node (node (lf 1946329093) (lf 138548935098396) (lf 1946329093) (lf 1946329093)) (lf 106114751733905) (lf 7449731143) (lf 132507057856721)) (node (lf 1302559) (lf 105565532881064) (lf 118211661586583) (lf 141304224653501)) (node (lf 99517413499013) (lf 35738356146207) (lf 1153045214564843680) (lf 3244315))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 155655) (lf 155655)) (lf 1026919682631049348) (lf 11732417495893935505438) (lf 15504023779)) (node (node (lf 95118293082253) (lf 3277149) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 127007486189767) (lf 132506789388457)) (node (node (lf 99516339626117) (lf 117658348077086) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 14027448519) (lf 9445818464107209818288)) (node (lf 52229017165847) (lf 8254890043) (lf 9076770979996205891734) (lf 1139548161054703804))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (lf 100616656707719) (lf 12819226783) (lf 9003074083391570215076)) (node (node (lf 96217938911367) (lf 3211631) (lf 96217938911367) (lf 96217938911367)) (lf 7449468967) (lf 468414498119122952) (lf 13429788193594314162220)) (node (node (lf 118208171532435) (lf 131953475846196) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834773) (lf 53331750363153) (lf 2007219)) (node (lf 8191210140627843104910) (lf 35738222026781) (lf 745501) (lf 17249050817))) (node (node (node (lf 4765048839) (lf 3244349) (lf 4765048839) (lf 4765048839)) (lf 26940786647049) (lf 9445602264933595545776) (lf 9076870068535266394310)) (node (node (lf 88520417992841) (lf 109960827043856) (lf 88520417992841) (lf 88520417992841)) (lf 35737416622121) (lf 745549) (lf 62129856897103)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (lf 34638307680295) (lf 123709085556881) (lf 974935)) (node (lf 106113677910173) (lf 95509714830349899516968988) (lf 12913148743045081579550) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 3211591) (lf 40134925950981) (lf 40134925950981)) (lf 483373) (lf 125357748953220) (lf 62129454227529)) (node (node (lf 14161191059) (lf 1966192) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 14027432077) (lf 62129856946225)) (node (node (lf 4093878293) (lf 131956697071716) (lf 4093878293) (lf 4093878293)) (lf 9076653869361651925158) (lf 679957) (lf 16980599003)) (node (lf 55528894341157) (lf 139100905906333) (lf 6510338129) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 12953575611) (lf 59930162520101)) (node (node (lf 112711552835717) (lf 3277151) (lf 112711552835717) (lf 112711552835717)) (lf 11611185293) (lf 127007083520135) (lf 1049465172316979368)) (node (node (lf 98966516703364) (lf 131951999451166) (lf 98966516703364) (lf 98966516703364)) (lf 3959873587) (lf 16040714439) (lf 974931)) (node (lf 52231030431771) (lf 3959840795) (lf 15034163414) (lf 17248936127))) (node (node (node (lf 13221601413) (lf 3309867) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 35738356260897) (lf 61029808365639)) (node (node (lf 9346855575561) (lf 3342703) (lf 9346855575561) (lf 9346855575561)) (lf 4058562945784431820814) (lf 110514274869385) (lf 132507057823917)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 32988906012692) (lf 101553310987325458780586000) (lf 2023603)) (node (lf 53328528793629) (lf 35738221977645) (lf 1024077) (lf 141304224686305))) (node (node (node (lf 13355786375) (lf 3211583) (lf 13355786375) (lf 13355786375)) (lf 468400752277372936) (lf 9445602263833815416992) (lf 9076870067985174806694)) (node (node (lf 7674638247921714299016) (lf 126453501706256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446959) (lf 1794253) (lf 1648378493358686254)) (node (node (lf 120407194820755) (lf 126457259802696) (lf 120407194820755) (lf 120407194820755)) (lf 279253416822489110) (lf 132505178546321) (lf 7986667575)) (node (lf 106113677893777) (lf 103916399665309) (lf 123710025162959) (lf 3211529))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 92918464454791) (lf 92918464454791)) (lf 1532077) (lf 56630151028807) (lf 57731139051561)) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 1062963875027648652) (lf 4169459615997977296944)) (node (node (lf 103914386186389) (lf 138554572243056) (lf 103914386186389) (lf 103914386186389)) (lf 9076653868811560468630) (lf 52232641372183) (lf 16846119099)) (node (lf 10773348927599370608644) (lf 9298023808194401632412) (lf 53332622835744) (lf 3211543)))) (node (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 12953575599) (lf 486445941139456036)) (node (node (lf 9961593105863934074886) (lf 3228003) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8707709976289488437388) (lf 1035941177416278150) (lf 68727060930661)) (node (node (lf 47832446984211) (lf 125355600674856) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 8781650092566125265038) (lf 811091)) (node (lf 3468267126628559306766) (lf 12685107355) (lf 778331) (lf 1153058960071049438))) (node (node (node (lf 7231862348606289805445) (lf 3260721) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583082487942) (lf 35738289143856) (lf 4353927054535982596166)) (node (node (lf 18143082815497) (lf 3219847) (lf 18143082815497) (lf 18143082815497)) (lf 12819226791) (lf 119310502109321) (lf 139104127590605)) (node (node (lf 17044376608787) (lf 131953610063926) (lf 17044376608787) (lf 17044376608787)) (lf 103916265447573) (lf 132505178595529) (lf 1859795)) (node (lf 53328528777233) (lf 68723839311917) (lf 1826911) (lf 1157563658807279808))) (node (node (node (lf 11208417415) (lf 3326271) (lf 11208417415) (lf 11208417415)) (lf 101716705222821) (lf 4899512325) (lf 57731273498697)) (node (node (lf 1204243) (lf 1474612) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 663629) (lf 16175194319)) (node (node (lf 981886983952629915) (lf 125358687682646) (lf 981886983952629915) (lf 981886983952629915)) (lf 531458844581478422) (lf 712787) (lf 16577781975)) (node (lf 864779649745649808) (lf 106115557138589) (lf 15101321375) (lf 3244301))) (node (node (node (lf 110510650499205) (lf 3293515) (lf 110510650499205) (lf 110510650499205)) (lf 3288703013) (lf 56629748359175) (lf 7047028777)) (node (node (lf 1946329107) (lf 125354795368476) (lf 1946329107) (lf 1946329107)) (lf 106114751766673) (lf 7449747535) (lf 132507192107217)) (node (lf 846764701413228684) (lf 106115288703145) (lf 531472590289027094) (lf 8389500989)) (node (lf 99517145063557) (lf 35738356244511) (lf 1153045214564909264) (lf 3326231)))) (node (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (lf 10847144912193109417990) (lf 12819325087) (lf 9003074085041039229124)) (node (node (lf 113809185431687) (lf 3195245) (lf 113809185431687) (lf 113809185431687)) (lf 3288719375) (lf 40136939708425) (lf 68727060930605)) (node (node (lf 47832446984199) (lf 109963242962996) (lf 47832446984199) (lf 47832446984199)) (lf 12282388627) (lf 62128917192783) (lf 2023669)) (node (lf 105014166282391) (lf 16845856923) (lf 16846119067) (lf 1153056760510791870))) (node (node (node (lf 4764803079) (lf 3227955) (lf 4764803079) (lf 4764803079)) (lf 22542605918217) (lf 35738154827808) (lf 131407277777095)) (node (node (lf 2951623176328392572936) (lf 1179664) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040583343) (lf 8560226109437932765320) (lf 1080994217999302828)) (node (node (lf 10404368998033204142098) (lf 123158187999296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9002839869819446395028) (lf 123709085556937) (lf 16980549861)) (node (lf 10625756950164884652048) (lf 68723570810909) (lf 53332689936415) (lf 3227907))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 125907840344261) (lf 62129454243881)) (node (node (lf 1812127763) (lf 1753174) (lf 1812127763) (lf 1812127763)) (lf 62125695639569) (lf 893005) (lf 131407143362735)) (node (node (lf 4093878299) (lf 126458870415456) (lf 4093878299) (lf 4093878299)) (lf 135802102669479) (lf 14698602707) (lf 8389615675)) (node (lf 55528357437477) (lf 139101174472861) (lf 14967038159) (lf 3244303))) (node (node (node (lf 900812293645844612) (lf 3293521) (lf 900812293645844612) (lf 900812293645844612)) (lf 7315234853) (lf 12027664488512367419398) (lf 132506789404873)) (node (node (lf 3557007381) (lf 98966650126366) (lf 3557007381) (lf 3557007381)) (lf 132504104607913) (lf 5302181903) (lf 132507057660081)) (node (lf 18144022454295) (lf 1531963) (lf 122609976533143) (lf 1153060609606975724)) (node (lf 125906229502117) (lf 34638576148511) (lf 9445746397715736690848) (lf 3277083))))) (node (node (node (node (node (lf 141838207991812) (lf 3244321) (lf 141838207991812) (lf 141838207991812)) (lf 1368103) (lf 11732417495893667069982) (lf 15436906723)) (node (node (lf 112710479126669) (lf 3293533) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 113812943986823) (lf 128108474212521)) (node (node (lf 85771907383428) (lf 123155906297886) (lf 85771907383428) (lf 85771907383428)) (lf 3691421747) (lf 16040730831) (lf 9445818464106941382832)) (node (lf 52229017165839) (lf 4228341811) (lf 9076798002144061472918) (lf 1153060609204256956))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 7084410014100092207262) (lf 9003074085041038983332)) (node (node (lf 783713206245908614) (lf 3260783) (lf 783713206245908614) (lf 783713206245908614)) (lf 4228243471) (lf 468418346611163144) (lf 13429788191944442740780)) (node (node (lf 118209782145171) (lf 138550545711156) (lf 118209782145171) (lf 118209782145171)) (lf 29140480991253) (lf 62127843385361) (lf 2056439)) (node (lf 8191210140627843072142) (lf 68723839311931) (lf 794701) (lf 17248952545))) (node (node (node (lf 9597689991) (lf 3277117) (lf 9597689991) (lf 9597689991)) (lf 57727649128485) (lf 9445602264933595545760) (lf 9076870068535266394278)) (node (node (lf 97317584773257) (lf 117657408552976) (lf 97317584773257) (lf 97317584773257)) (lf 26941189333009) (lf 745551) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680279) (lf 132505178579089) (lf 974903)) (node (lf 123705863954589) (lf 106115557187765) (lf 123710025195735) (lf 3326211))) (node (node (node (lf 40134926016521) (lf 3227975) (lf 40134926016521) (lf 40134926016521)) (lf 483375) (lf 125358017388676) (lf 62129454227497)) (node (node (lf 10403111059) (lf 2064508) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 15906480325) (lf 62129722499121)) (node (node (lf 2213753419977885646860) (lf 138553766936676) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 9076653869361651925142) (lf 565269) (lf 16980598971)) (node (lf 55528894275589) (lf 7084401006900703232156) (lf 6510338081) (lf 3277077)))) (node (node (node (node (lf 9798992004) (lf 3195173) (lf 9798992004) (lf 9798992004)) (lf 30239321546759) (lf 106115691372719) (lf 55531981545509)) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 127008023109831) (lf 1080992019110232232)) (node (node (lf 1237015) (lf 138549069316126) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 13893165199) (lf 974899)) (node (lf 34636696838159) (lf 8254873627) (lf 14564376776) (lf 16846282943))) (node (node (node (lf 11074183301) (lf 3326251) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 35738356162593) (lf 61029808365607)) (node (node (lf 26939175854089) (lf 3252619) (lf 26939175854089) (lf 26939175854089)) (lf 11879702695) (lf 119311039013063) (lf 139104396091597)) (node (node (lf 118209782145159) (lf 123157516910646) (lf 118209782145159) (lf 118209782145159)) (lf 29140413874196) (lf 101553901283135817486237712) (lf 2056419)) (node (lf 35736342749201) (lf 35738221977629) (lf 630813) (lf 141304224686273))) (node (node (node (lf 10134610055) (lf 3244351) (lf 10134610055) (lf 10134610055)) (lf 468400752277356552) (lf 1613893) (lf 1908841)) (node (node (lf 7674638256168252850316) (lf 1277980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605737) (lf 1794255) (lf 16175194343)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 531458844581576742) (lf 132506252353681) (lf 2023655)) (node (lf 123705863938193) (lf 139100906021045) (lf 15101321431) (lf 3227913))) (node (node (node (lf 110510650499207) (lf 3195211) (lf 110510650499207) (lf 110510650499207)) (lf 1532079) (lf 43435608825863) (lf 7584161865)) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 1695823) (lf 508967238012370992)) (node (lf 6936696433977169445004) (lf 106115288719541) (lf 531476438915366982) (lf 2072701)) (node (lf 99517413531813) (lf 9298023808193998979228) (lf 141302345490649) (lf 3227927)))) (node (node (node (node (lf 4630585349) (lf 3326245) (lf 4630585349) (lf 4630585349)) (lf 56628540137479) (lf 12953575583) (lf 468429893160960036)) (node (node (lf 9961593105864873598982) (lf 3309923) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433647) (lf 1035945575462789254) (lf 62129722662989)) (node (node (lf 30238650327047) (lf 126455112319016) (lf 30238650327047) (lf 30238650327047)) (lf 12550840499) (lf 1712209) (lf 811059)) (node (lf 88521357615255) (lf 16845873339) (lf 1007707) (lf 1153058960071049406))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (lf 1035927981531652230) (lf 35738289143840) (lf 4353927054535982596134)) (node (node (lf 26940249612297) (lf 3277179) (lf 26940249612297) (lf 26940249612297)) (lf 11745419407) (lf 128107668971721) (lf 139104127590573)) (node (node (lf 32437673631771) (lf 138550679928886) (lf 32437673631771) (lf 32437673631771)) (lf 6936804533563976614036) (lf 114912858284177) (lf 1859763)) (node (lf 53330676293661) (lf 68723839311901) (lf 53332690034775) (lf 3162371))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (lf 6789194545579406164104) (lf 6778626117) (lf 57731273498665)) (node (node (lf 1543675923) (lf 1490998) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 7315529805) (lf 16175194287)) (node (node (lf 981886983952621714) (lf 126458199326806) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015777091751) (lf 745555) (lf 16577781943)) (node (lf 1008894837821505680) (lf 139101174472885) (lf 14967070935) (lf 3260685))) (node (node (node (lf 110512261111941) (lf 3342667) (lf 110512261111941) (lf 110512261111941)) (lf 4094042157) (lf 56630687948871) (lf 132506789404901)) (node (node (lf 3556941843) (lf 126454307012636) (lf 3556941843) (lf 3556941843)) (lf 132504104607917) (lf 5436465167) (lf 132507192107185)) (node (lf 846763051944411276) (lf 101717040857256) (lf 531476438915268630) (lf 68727664902204)) (node (lf 125906229469349) (lf 35738356211759) (lf 1013431976446263456) (lf 3162395)))) (node (node (node (node (lf 4630683653) (lf 3260711) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 105015642808479) (lf 9003074085041039229092)) (node (node (lf 96217938927759) (lf 3244397) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 44535120453641) (lf 68726792429613)) (node (node (lf 10256632915856606773254) (lf 123157382692916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550824083) (lf 62127843418185) (lf 2056437)) (node (lf 87421577519247) (lf 9224227824150620029082) (lf 1126021967331868826) (lf 1126035162746568894))) (node (node (node (lf 4764852231) (lf 3309875) (lf 4764852231) (lf 4764852231)) (lf 57727112241189) (lf 106115691421873) (lf 131407277777063)) (node (node (lf 2951695233922430500872) (lf 85771570872336) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040452239) (lf 8560262138234951729288) (lf 1135039063399170220)) (node (node (lf 10404369013426501156891) (lf 125357211287616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9002857884217955877012) (lf 132505178579145) (lf 16980549813)) (node (lf 10625756967207516225564) (lf 95507501207548606221221916) (lf 52232909938719) (lf 3252619))) (node (node (node (lf 22541129293831) (lf 3260741) (lf 22541129293831) (lf 22541129293831)) (lf 8560118009301034123400) (lf 125907571875973) (lf 7047274569)) (node (node (lf 3422740499) (lf 1835104) (lf 3422740499) (lf 3422740499)) (lf 62126769446929) (lf 630797) (lf 16040714415)) (node (node (lf 33537319477269) (lf 131956428636256) (lf 33537319477269) (lf 33537319477269)) (lf 100617327796375) (lf 14430134419) (lf 8255135803)) (node (lf 29139809902597) (lf 103915996946589) (lf 14967038111) (lf 3293455))) (node (node (node (lf 9887797121271134789636) (lf 3342673) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4094009357) (lf 12027736546106405347334) (lf 132506789404841)) (node (node (lf 3556941829) (lf 100066161770526) (lf 3556941829) (lf 3556941829)) (lf 132503030800529) (lf 7449862223) (lf 9445818464107210014928)) (node (lf 52229017165851) (lf 4228358203) (lf 9076798002144061571270) (lf 9445872513900345131196)) (node (lf 125905692565637) (lf 34638307647519) (lf 1859683) (lf 3293467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25be0d583f9086d 0x15ba4b8c4710add 0xdaa4b9c4770b72 0xd021b1c3630e5a) (w 0xf7c19bc3370e4a 0xd9a0fdc10503f6 0x7d419b4341862a 0x15542b9436b820a)) (q (w 0x103420a827092eb 0x15dc386857092ef 0x1e1c38f87828ae3 0x1d442ee857e8aef) (w 0x18e438b83528e1b 0x1e5c15c836c8f07 0xf441f282710842 0x1c8431347878aee))) (q (q (w 0x1cdc32346218c42 0x1cc43ca46278e5a 0xe540ab49798e56 0x15ca0abc17102f2) (w 0x13424bdc70f0e32 0x25fe2e9897d8b92 0x46c4c0c30706a1 0x160439585869307)) (q (w 0xad41ab82368b03 0x207e454881e8b0f 0x1e024c2c6010c69 0x21ba4c3c7630f4a) (w 0x13243ed8989916a 0x1e023edc001012e 0x1cfc4c3498b8ec6 0xf843c0498d87ae)))) (q (q (q (w 0x9c24c7c7a30ec6 0x108c1b14991884a 0x1d4c21183669327 0x265e34388e0932b) (w 0x235c469837311b1 0x1d5411386489333 0x1224324499b8912 0x236c4cd88d2933b)) (q (w 0x266e46b88e311ba 0x266a4cfc99511ad 0x238c46d88d30d02 0x234c1ba88d89337) (w 0x268e3b1877e9343 0x173c4d2c48b0b01 0x26a63d1898a934f 0x1fe24d5c767073d))) (q (q (w 0x7bc13847f9916a 0x26be396833a935b 0xd3a4d8c2ef04e1 0xcba153c2a70546) (w 0x1a4c3c249b3860e 0x26de2ef8580936b 0x1fca4dcc6a90aed 0x223c43a47c58f8a)) (q (w 0x1fce13484c9105a 0x3a4ddc22506d1 0x7bc19b49bd8916 0x1aa436b8700937f) (w 0x1cfc1eb87809383 0x9a43e4882e9387 0x27163a98366905f 0x1e024e3c7170c2d))))) (q (q (q (q (w 0x10ea4e4c3e30e7e 0x22bc3f749cb87e2 0x12fc27084c08fdf 0x1fd63e487f4939b) (w 0x15da4e7c28504e1 0x198c47049d18d5e 0xc7400749d391ca 0x89c3ab864a93ab)) (q (w 0x27661f1833a93af 0x23824edc41b04e1 0x1a4c2bb49dd8d2a 0x27862aa856893bf) (w 0x15a24f1c7650b3d 0x20b413449e58e32 0x1a04114825e905b 0x12344ea836893cf))) (q (q (w 0x1df24eac2270eae 0x167a3c3c7870e4a 0xda20a4c5610292 0x1cfc4ec49e98eb2) (w 0x1cc43cf49d9862a 0x1db63b6873a93d7 0x22924f6c1b311a1 0x1e524f7c4c91312)) (q (w 0x19c45e49f18ec6 0x27d645787bc93e7 0x1afa4fbc0071052 0x27e630e8623051e) (w 0x27ee1e783e104e1 0x132400389f510e1 0x27f6183832a93eb 0x18524ffc8af10e1)))) (q (q (q (w 0x51c2cf4a018e22 0x281635a861c9407 0x1cea503c6b50c3d 0xd3a18fc31f0ece) (w 0x21c0654a09860e 0xf441f282709417 0x1f1e3e487c687a3 0x1cea3e4c7150c25)) (q (w 0x40c4ec4a0d8636 0x28460f08248941f 0xc6c1384a138cce 0x276608289d8942b) (w 0x15ba50bc7650e75 0x134250cc5550e9a 0x1c1c38085050d66 0x1c1c14486fe9437))) (q (q (w 0x260e3a68982943b 0x1dda50fc76b04e1 0x14a42f64a218d3a 0x1efc3de80069447) (w 0xad415784488f7b 0x28960a281a28f7f 0x24823b6c55d0ed9 0x24aa513c91d08a6)) (q (w 0x1192514c93108a6 0xc5419c44658066 0x28b611182709457 0x28aa4fbc9f704d1) (w 0x20a41344a2f83fa 0x28c638b834e9053 0x184a519c3f10f3d 0x21c42644a358e22)))))) (q (q (q (q (q (w 0x28de1e3827090e3 0x28e61ef83cd04e1 0x28ee22986650945 0x28f63b485db1405) (w 0x284a51fc6b90c3d 0x27941974a1385b6 0xa2e145833a9483 0x1a521c6b70c3d)) (q (w 0x13423dbc7b90f6e 0xfe41aa47b9828e 0x1d8c3cb4a458e9a 0xd54387834c948f) (w 0xd561838352869b 0xfb6148839707d9 0x33a387c4230f3d 0x22cc3fb4a49810a))) (q (q (w 0x292e20e879e8fef 0x2822526c0fd0659 0xeec3bb4a4f87f2 0x26244454a518d3a) (w 0xfa22e2c5c50992 0x1dac52543e9872a 0x2a615b80a89313 0x28da525c3bd11dd)) (q (w 0x9b41f74a3787a6 0x6a42fd43eb87d6 0x294e2e885f687df 0x295619787170c29) (w 0x295e38384e30e01 0x28da52cc2b70155 0x296e225844705d2 0x4de09b81390fe5)))) (q (q (q (w 0x4e600580090265 0x9c252ec08502f1 0xa1c1814a5f8db6 0x298622584470566) (w 0x298e2ae85c70afd 0x1d64093855f0b09 0x104c2e7879894cb 0xf641384a678eb2)) (q (w 0x17543cc4a698792 0x216e45a885a94d7 0xda2536c1d10899 0xcda537c05700b2) (w 0x1c5431c4a7183b2 0x29d6302864694e7 0x112c226840f14d1 0x29e624f86ee94ef))) (q (q (w 0x1e5253dc6950eed 0x149c2544a7d8d86 0x2a06157844a94ff 0x25dc51b82f50899) (w 0xd9252dca5b082a 0x29cc2ba4a83845a 0x2a16205827094e7 0xd92543c145073d)) (q (w 0x235a544c7530826 0x190c3cf4a8b8826 0x29c60788a70951b 0xd02533c7ab14cd) (w 0x19844a64a8f8ea6 0x1541194a918cea 0x1dfa1b0c2b506c2 0xac44e74a938d52))))) (q (q (q (q (w 0x2a563a28974939f 0x192254bc64d0d1d 0x1cdc19e4a998e9e 0xacc3cb4a9b8e42) (w 0x1a0c2a48706953b 0x1f1e3e38006953f 0x12a2550c5cf0b01 0x2a041b24aa380ce)) (q (w 0x27c0d34a81881e 0x276e21089da954b 0x2a9e3a082010679 0x1e5c554c2b906c9) (w 0x2aae3a987630842 0xc541a082b506d1 0x2abe3008636955b 0xd02541c7571505))) (q (q (w 0xa2c19e4ab18eae 0x2ace361879e8517 0x18e21cbc3970e75 0xb744724ab58c02) (w 0x104c5474ab7917a 0x2ae60508514951f 0x2aae18a8aab13f5 0x32255dca1f0f2d)) (q (w 0x41a55ec04b00a2 0x287a55fc00d0012 0xf2c1384ac18566 0xacc5234ac387b6) (w 0x1ccc3cb4ac59586 0x24dc1db88ec958f 0x1e6436b8a1e9593 0xedc47b4acb8f3a)))) (q (q (q (w 0xfc43cc4acd92d6 0x2b3e389875b06a2 0x116c26489ff10b9 0x26244c88aca93ff) (w 0x18924c4c74f0d9e 0x2b4e3be8ad18e5e 0x287c138841d0f31 0x1e6c393879c95ab)) (q (w 0xac14682028f37 0xa360288a588057 0xfb2054c0510151 0xdbc54743ed8ef2) (w 0x263e39f898e8f3b 0x279a4d3c58b134d 0x1cf450349e780e2 0x290e39e8a42940f))) (q (q (w 0x25ca4b8c74912e1 0x46c52249738e92 0x296639e8ad2948b 0x2b3a221c4431589) (w 0x1d8c3c34a8f8e16 0x1f0e3e180068f0f 0x1a3ddc7bb000d 0x209413440078f82)) (q (w 0x209641382688f83 0xc4a134c82b04d1 0x20fc1894827907a 0xc4e41d83129057) (w 0x132241dc86d0991 0x21cc264483d90de 0x21b643a84c8907f 0x180a264c8770991))))))) (q (q (q (q (q (q (w 0x2264301486f912a 0x21d644b860290e7 0x1d82301c8930c05 0x22ec3b04877916e) (w 0x225645c87609127 0x20623b0c8b10ec1 0x22cc3e048199166 0xc4e45983128f83)) (q (w 0x180a41dc8b31075 0x22cc3b046039166 0x203e45a880e8ec3 0x2272421c8b51085) (w 0x22d43dd4897916a 0x209645a88248f77 0x1f3a41ec8b51079 0x22bc3f247cf915e))) (q (q (w 0x204645788108fcb 0x217240ec8af1039 0x22bc433485d915e 0x209e457882690cf) (w 0x204a437c8af10dd 0x22a445348139152 0x217e454885e9133 0x20d23ebc8a90fad)) (q (w 0x22a400348359152 0x9a64548268800f 0x1f4241fc8a9107d 0x223c3ef47d1911e) (w 0x1fa644787e88fbf 0x20223ffc88f0ffd 0x223c4304809911e 0x21a6447886890c3)))) (q (q (q (w 0x221a43ec88f10f9 0x223c3e14887911e 0x21b6447886c8f87 0x1f8242ac85710a9) (w 0x215c40b47e190ae 0x200642b8800902f 0x1faa411c8571045 0x215c42547eb90ae)) (q (w 0x1f6642b87d89097 0x20e2405c8571015 0x10fc221483990ae 0x1e1e3a987868887) (w 0x186242bc1e114a9 0x271c195488f83c2 0xec447d489d83c2 0x19ac4a548a7875e))) (q (q (w 0xc244fb48a98cea 0xcb40ef88af8616 0x46c1a848b18662 0x192245ac3f91167) (w 0x22e611388b78eae 0x22ee35585430dfd 0x1e024e3c5d309a1 0x81252ac6bd0522)) (q (w 0x1a044f3825d050a 0xc1c19642058452 0x2b3e4ed89c4958b 0x109a569c3af0879) (w 0x1d8c4f88799057a 0x17042df886c95af 0x2b6e16f843a95b3 0x2b7648486691205))))) (q (q (q (q (w 0x2b7e331866f1295 0x2b8649886691255 0x2b8e4b3866312d9 0x2b96329866312d1) (w 0x24aa52aca550ef9 0x260a573c90307f2 0xedc4b74ae987f2 0x19bc29386f095d7)) (q (w 0x1b3c113864695db 0x2bbe3a986850c0a 0x1e643cd82871581 0x177c20b844b088e) (w 0x7841954ac18ea2 0x110c20a844a95e3 0xbd454244439586 0x2a16226844705d2))) (q (q (w 0xce2221c443088d 0xac0bc402f805e 0x155c4fa402b866e 0x148c25445578ab2) (w 0x2bd64f2832c95e7 0x2bde106821313ed 0x92257cc7630f31 0xba41384afb840e)) (q (w 0x14842644afd85ea 0x37409e45218a3a 0x2c061088aae95ff 0x2a1a581c9b50de1) (w 0xb6c21e4b05862e 0x17642ae8a02960f 0x49407745d98eca 0x40c0a183190abe)))) (q (q (q (w 0x21b445086a69613 0x2c3618783509617 0x2be2587c21d0491 0x2c4e3a88b118bbe) (w 0x101a58ac75115f1 0x23fa201c40304ce 0x28aa203c413082e 0x182c38d4b1786de)) (q (w 0x211e13488469633 0x105c58a4b1b8786 0x18e258ec7a50bbe 0x120c3864b1f8422) (w 0x2c8e30886f09643 0x2be2592c20f06a5 0x1a4c3744b278f4a 0x134429b80d29653))) (q (q (w 0xd9a595c08100ea 0x13fc3744b2d86de 0x2cc60968900965f 0x2cce478848911ed) (w 0x184a4d2c12b1349 0x9a44284b358d2a 0x112259bc37f080a 0x1d443cf4b3987e2)) (q (w 0x2cf64bb8b149677 0xcdc19f831506f1 0x20ec44d86a4967f 0x2d0e13c84d71683) (w 0x20c25a2c2791681 0x1862418c2e30f82 0x20ec43c4b47803e 0x2d2e13c86a49693)))))) (q (q (q (q (q (w 0x2d3618a836f0675 0x2be25a7c7a113e1 0x1b3c4f84b518846 0x2d563d08b1496a7) (w 0x2d5e1c388271051 0x104c22283d31595 0xd325acc7a906de 0xd3a5adc29b0532)) (q (w 0x10c31c4b5d8536 0xa7c14c8aae96bf 0x2d8e367896a96c3 0x18d25b2c6010c29) (w 0x2d325b3c4f909fe 0x2d7a5b4c73f07ae 0x177c3cc4b5f8082 0x2dae3b184230ea2))) (q (q (w 0x2d2a5b6c5df121d 0xfc41a744d789ae 0x2dc6367870696df 0x6525b9c6010c25) (w 0x78c5a34b758282 0x136426e8618968f 0x2de641788a296ef 0x1e944a14b7b9696)) (q (w 0x1ea44a24b7d8f42 0x184a5becb7d12da 0x1b3c3cd4b7f89ba 0x2e0e24486449703) (w 0x2d7a5c2c6cf0cfa 0x243a5c3c7430c02 0x177c47f4b898846 0x2e361d281669717)))) (q (q (q (w 0x2c4255ac7431569 0x1862588c7510f42 0x183438d4b8f8d3e 0x28d43bb4b918ee2) (w 0x2cb618a8b2c946b 0x3a27bc4f70bd9 0x1dd430c40338066 0x2e56300871a9727)) (q (w 0x2e5e1d383f5086d 0x64a5bac29d16e9 0x92a5ccc29b053a 0x1b3c3da4b9b803a) (w 0x2aba5cec7990f3e 0x4b41b64b9f8e86 0x2e8e3ad879e9743 0x27c25d2c3fb0875))) (q (q (w 0x1ac44d14ba78daa 0x262a5d4c73f07c2 0x11224c5c73f0f42 0x105c0e28acb05ee) (w 0x22843514bab8f52 0x1ac414a4bad90da 0x219c4384baf810a 0x1e7c1b085889763)) (q (w 0xb14167882c9767 0x1b4c1168646976b 0x2ee63d08ba8976f 0x104c5ac82f71595) (w 0x10225acc7a90ea6 0x1cd43224bbb90a2 0x19f424486cf0b12 0x2efe397879e977b))))) (q (q (q (q (w 0x2ea45e0c9db0f31 0x1e125e1c7630f42 0x1d2c5804bc58ece 0x1ea44bb8aca978f) (w 0xbac4bb8aba9793 0x18e255dc7a905ee 0x180432b8b0109f6 0x295a580c2110e96)) (q (w 0x2aec5e5c67d0d9e 0x1dfa5e6c7a90d9e 0xaf456a4bcf8ece 0x2ea65d48b1513e2) (w 0x9325e8c6d30c95 0x10945654bd38416 0x2f5e2ef890297ab 0x26525ecc5df1211))) (q (q (w 0xbac1384bdb825a 0x1ccc19e4bdd85ee 0x2f862d4893697bf 0x2c7a5f1c48309a1) (w 0xbb40674b1f8e96 0x130401484b897cb 0xbe017833a97cf 0x27c45f4c2bd0dc1)) (q (w 0x4bc2c04beb962a 0x157c0074bed8916 0x2fc618a8bda97df 0x17b25f9c0990191) (w 0x2fd628c84a309f2 0x17b25d2c2cb1749 0x11423e4b6796ce 0x2fe611b825a97ef)))) (q (q (q (w 0x1d2c1fb8215069d 0x2ff610b835297f7 0x2ffe27a84f10c69 0x11a42514b6796ce) (w 0x34401180ce9803 0x300e2de85ec8047 0x15fa602c21f06c9 0x1d445c24c078bae)) (q (w 0x30261d88776970b 0x15c285857d0925 0x1c3f8811e9817 0x303e3a98a46981b) (w 0x110a608c6a90ef9 0x28d2221c4130ea6 0x1b3c55d4c138d2a 0x114c2524c158e9e))) (q (q (w 0x30663558708982f 0x110a60dc3b11825 0x1e9452344438f4a 0x307e29185ec983b) (w 0x3086362846d0c69 0x2a52611c977088d 0x197c48b4c258236 0x216422d4c279226)) (q (w 0x2140694c298f6e 0x6cc2dd85ec9857 0x30be302861e985b 0x3a554c2bd1551) (w 0x15411a4c318206 0x30d613e8b409867 0x2cd261bc2890889 0x2aa450f4c398c02)))))))) (q (q (q (q (q (q (q (w 0x30ee4ed879b0f32 0x8d261ec40b139d 0x30f45154c3f855e 0x31062a48708987b) (w 0x2a9a517c3df145d 0xb7c3774c43820a 0x18043288614988b 0x30c60828c30988f)) (q (w 0x31262c585490bf9 0x69a625c6d70f35 0x288a626c79b057e 0x162c2fa4a238362) (w 0x153c2fd4c4f8a92 0x314e242864498a3 0x1e5262ac74f0db2 0x55a62bc74f0d9e))) (q (q (w 0x1d545c1408b8116 0x316e2e9879a98b3 0xf742bb4c5d8daa 0x31862ea879a98bf) (w 0x1cf43b183db0efd 0x1d8c4e4477f8d6e 0x319616c843a98c7 0x1e62633c6c30c69)) (q (w 0x17ea1cec39d0732 0x15c2c14c6983a2 0x6cc21d4c6b8afe 0x1622637c3f918db) (w 0x118c3114c718256 0x1e545f4879898e7 0x31d617f870697d3 0x2a62608c73d1821)))) (q (q (q (w 0x31de24686050452 0x269263cc3070e35 0x14f42fb45d18ba2 0x2f3e3548bce934b) (w 0x1afa63dc2b10e09 0x18143114c7d8526 0x278e2e389e298ff 0x167a549c73d1525)) (q (w 0x192a640c5c90ed2 0x2882641c7550912 0xa4435f4a21876a 0x321e2ae8c6a990b) (w 0x34a644c2db0ddd 0x2a4a645c547010e 0x1c1a646c76307c6 0x1e845d44c8f8a6a))) (q (q (w 0x1a3611c868c9753 0x15fa648c6d50e0d 0x15742c14c93892a 0x325e3b18a66992b) (w 0x10d212ec22704b9 0x1d641b64c9987e2 0x1aa43d0877c9937 0xda264ec73d0ec6)) (q (w 0x30dc4d14c9f844e 0xc543a0833c986f 0x2e9e2e98ba6867b 0x1c3a650c81d0439) (w 0x108c1b6470f8ea6 0xdc419d4ca38ea6 0xdc40fb833c994b 0x32a64bd8352994f))))) (q (q (q (q (w 0x287c51c841d1609 0x12445f74b0584e2 0x2fbe3aa85810b06 0x27da655c08702e1) (w 0x2fec1a983f301ae 0xc5c19c4cad869e 0xb944d84caf83ee 0x32c63ab83649363)) (q (w 0x1912659c5550ae9 0x16542644cb58e9e 0x1d5c5064cb789ba 0x192e3a7864a941b) (w 0xf8c4774cb98d9e 0x32f630288b89977 0x308255cc5371571 0x6cc460465b8cb6))) (q (q (w 0x72c5604c218372 0xf445e24ac18f56 0x3fc3e34bc584e2 0x15744f14cbf81ee) (w 0x1cac3d18a6a93c7 0x14f4268472b8e62 0x19bc4b44cc18a66 0x276c6074cc38cbe)) (q (w 0xa441c98270981f 0xcb2662c7810efa 0x157460348af915e 0x846064c078ea2) (w 0xcb419883070616 0x1ae43124cc78ace 0x32f633d8cbc9993 0x204408e8b2503d5)))) (q (q (q (w 0x2c9641688290f86 0x332e15f85130dc1 0x15d2666c7331501 0x333e08e8353008a) (w 0x2252668c4f108fd 0x4bc4dd4cd390da 0x33560d584369377 0x114c30b4cd7876e)) (q (w 0x894073813299b3 0x29d61168a7499b7 0x290a66ec6051709 0xfc45894cdf83fa) (w 0x1b3c3a78a4699c3 0x1a4c1d0878499c7 0x339e3788ce5887a 0x33a616f85290372))) (q (q (w 0x189a5c1c6051705 0x139c2314ceb8566 0x33be398858899db 0x1a8c3bb4cf18f3e) (w 0x33d63a7879899e7 0x2f4267bc7a71701 0xf1c6574bd18446 0x323a67cc3750e82)) (q (w 0xc6c1b24c8f8daa 0x33f61d089de99f7 0x33fe27582930d79 0x29d2680c6d71585) (w 0xc6c5434a758eae 0x1d4c2098c1c9a07 0x1ac43678c0e9a0b 0x34261ee89d09a0f)))))) (q (q (q (q (q (w 0x135a63ec4eb18f9 0x162c2e844d78dce 0x1dfe3d2877e8ba3 0x3422671c7a119c5) (w 0x194c55a4d098f5e 0x2e7e3298b9e956b 0x28ba5c3c653170d 0x1cf45e74a2f8e82)) (q (w 0x26ee3ac89ba979f 0x32aa646c7a11919 0x1d046574cab839e 0x2f4633f8bd0995f) (w 0x2ef245ac74d1169 0x1b9c5a14bbd8ea2 0x2e960d78ba49687 0x2f0a102c0090409))) (q (q (w 0x1d3c5e64bc38ea6 0x2fae3a88bea979b 0x32ca59ac6631669 0x1d346674cb38e8a) (w 0x2ece3a88bb2999f 0x32a261dc7531875 0x1d3c5ce4ca98e9a 0x424005810c973b)) (q (w 0x43632b8bc68213 0x2ea2102c0710409 0x19ac4b14ba98ea2 0x7844d94bc78cc2) (w 0x16842d384c89a17 0x18040f086169a1b 0x309e5488c269a1f 0x24a24f9c9f311b5)))) (q (q (q (w 0x33f44474b319662 0x344e3348d11913a 0x15dc68accff02f1 0x35c5af89f69a2f) (w 0xcbc195829b06fe 0xc1c50483530492 0xcaa68cc2110e96 0xc1c68c824904ee)) (q (w 0x4c1974d198422 0x195c12583071a32 0xcba68cc6010422 0x1e8c4f84d1b83ce) (w 0x31463d38c509a3b 0x17e42fd85490b1d 0x2d463a98b509a3f 0x34861bf8381069d))) (q (q (w 0xa6c518ca310c6d 0x1e9467a4d23853e 0x1d4c39d4cf58ec6 0x1e9462f4d258ec6) (w 0x4ec0c783909a4f 0x222c2e1413b8ebe 0x11c42ba475f907a 0x1a5c30947498e92)) (q (w 0x1d442ae85889a53 0x45418783529a57 0x34be15286cc9a5b 0x34c63db87e30201) (w 0x11ac50c84f3094d 0x34ce13a81ec9433 0x34d616982d10a61 0x253a69bc80d03d9))))) (q (q (q (q (w 0x2b7e56f89650cd2 0x29ea69cc6db0f3d 0x6d44744a019402 0x6c445f41b59182) (w 0x19320dac1b5035a 0x1a9245fc74f14be 0x1c5430b861304fa 0x45408e8d309183)) (q (w 0x1d442e7858894bf 0x34f62a185fa9a77 0x34fe14c82a50ddd 0x350629985d30bf5) (w 0x2c2a535c41714d5 0x350e37486ef04f2 0x482652c3151949 0x35161a8834f0082))) (q (q (w 0x351e02a80590b01 0x3526024804d0b01 0x185426d86990fe5 0x122453144db8c2e) (w 0x21ac23f4d4b8eaa 0x353e29d84d09a9b 0x1e8c5a84d518a8a 0x295435b877c9aa7)) (q (w 0x355e26a85ec9aab 0x35663e188210435 0x1fca5c1c6791705 0x2540ca4d5b85aa) (w 0x89c33d86469abb 0xa143814d5f8c0a 0x1edc3e54d61851e 0x7ac3e188149ac7)))) (q (q (q (w 0x20b43fd8b749acb 0x8625bac7c30f7a 0x1bba10cc829103a 0x165c6694d678a46) (w 0x21dc38d4cd38e36 0x10f41f98bb49ad3 0xc640074d6b886e 0x29b65348a6c9adb)) (q (w 0x238a6b7cc2511a1 0x260c4684d71821a 0xfc4209841711ae 0x1d6409385829ae7) (w 0x1e144734d758abe 0x7841974d778b52 0x34066808c1c9af3 0xa4e149829102f1))) (q (q (w 0xcac196801d1ac9 0x125436785509acb 0x32fc4394d7b8a0a 0xf9a6bec47108e6) (w 0x28aa6bfc26b04de 0x12443244d8186e2 0x34c26c1c7550452 0x16dc4384d8581ae)) (q (w 0x87c50a4d878b72 0x1e7a6c4c363159e 0xebc5264d8b93b6 0x363e22889f49b1b) (w 0x357a64fc757193d 0x19dc3234d5f8eae 0x21c4433847e9b23 0x36561088a089b27))))))) (q (q (q (q (q (q (w 0x9326cbc69d0fe5 0x30cc1b34d998422 0x1d3c3cb4c3386ca 0x35363e38d4c9b37) (w 0x30722b9c1150ae5 0xc541b24d9d8e9e 0x9ec14086149b3f 0xe8c1d6882e9b43)) (q (w 0x369639283649b47 0x343a649cc6b1925 0x77c1274da788a6 0x36ae3d386fe9b53) (w 0x29ca6b1cd6300d5 0x20a2539c47b023a 0x2bdc1244dad9022 0x36c641788ac9b5f))) (q (q (w 0x1fca6d9c0590929 0x7846234db58d8e 0x7641984c478d2a 0x36e61d084349b6f) (w 0xcaa029c0530929 0x2e1c3e14dbb8612 0x774167824e9b7b 0x2d265a485309b7f)) (q (w 0x185a6e0c6330499 0x2ad26e1c1e308b2 0x1c6a109c21308f6 0x162c5294827904e) (w 0x37162a585f694a7 0x371e414820f0f79 0xd326e4c2db0869 0xdc41a04dcb8422)))) (q (q (q (w 0x18042298b349b9b 0x373e16b8434966b 0x9e43744dd1876a 0x27826eac6ef1ba7) (w 0x4f41c84dd7889e 0x37661848390827b 0x206a09fc389027d 0x13543784389904a)) (q (w 0xe261c4821a9bb7 0x32ca6dcc2db1b71 0x1ec462f4b87970e 0x12cc256862098bf) (w 0x12ce13a832a895b 0x18da6eec4531139 0x19c2534ddf8e22 0x46c4bd88b49bc3))) (q (q (w 0xfcc3f9497b8b76 0x32a408e87bc9bc7 0xaa431b4de59a5a 0x8ec1954de78542) (w 0x37ae21a8de99412 0x37b66a280070fe1 0x1ef26f7c2810de1 0x13ec3774df181fe)) (q (w 0xf4022824c9be7 0x13c46f94df588fe 0x13fc27986ee9bef 0x22f42a58c2a9bf3) (w 0x6a446f88d1035e 0x15bc0218d849857 0x37ee2aa8745152a 0x4c6fec1e3049d))))) (q (q (q (q (w 0x354e2ea8d529bff 0x44c2d188d111ce 0x37d443287bb107a 0x2a542b78df70086) (w 0x15542b4845909b2 0x2e943664df78e8a 0x1bac378852d0b86 0x223445585b30d2a)) (q (w 0x20fc43688791102 0x37dc2ca8df91076 0x15a426c82db11be 0x33446f94df78aaa) (w 0x10c3e3886b1bea 0x15543a28a950ade 0x10ec0af84349be7 0x380627c857482bf))) (q (q (w 0x380e54a81151be5 0x32cc08a811d0f8d 0x132443888671bea 0x116470185951bf2) (w 0x15a426c82db11c2 0x1e8c57c4e038aaa 0x14415b82349c0b 0x328c2118e07834e)) (q (w 0x115c5bf4e09838e 0x23b465188e896ff 0x383636586369c17 0x3822707c5970e35) (w 0x11ec5c34e098baa 0x20fc44285b2970f 0x1b3c3a789f09c23 0x2d4e3ab8b529c27)))) (q (q (q (w 0x314270ac4c70b65 0x1e9c3cd4e178baa 0x16844384e198846 0x17b42b78d5709e2) (w 0x13226abc5550e8a 0x1a7c3bb4e1b8b46 0x84469689f49c3b 0x32ee1eb8cba9c3f)) (q (w 0x3886476879d11dd 0x262c3c28b291285 0x2402711c73f0ec6 0x389649e89291aa6) (w 0x2cb21c3c3871055 0x3302208c7570822 0x1eac0d185fb028e 0x243a596c1cb0baa))) (q (q (w 0x25ac49b89450822 0x93c14c821c8823 0x13e441d4e278496 0x16c45968e209c53) (w 0x104447f892b125e 0x15d4203810f0f3a 0x15543a284f90b82 0x38ae022824a8823)) (q (w 0x16ca67ac41719e9 0x9944154e2d9102 0x1d746794e2f83da 0x20ec3f9889b19e7) (w 0xc546514e318b46 0x38d63ae87769c67 0x7b412682630439 0x389a71bce271a66)))))) (q (q (q (q (q (w 0x38c47164e399046 0x2bfc1c84e2d9076 0x33ce1d38cf29c77 0x1122704c3151c11) (w 0xe0438d4e3d8586 0x10dc1c181929c7f 0xb145da809507ea 0x390e44a871a9c83)) (q (w 0x1f0c40d88151c6d 0x34cc1264e458f76 0x12746144e478496 0xb7c3784e49802e) (w 0x1e9c2ea8d1e9c97 0x7841d783309c9b 0x211e42383c09c9f 0x2eae5d583d91595))) (q (q (w 0x13fc40d86351c4d 0x93c14c87f3104a 0x7941984e518496 0xed470e4e53875a) (w 0x239c3d18c629c3b 0x318e46a88df119e 0x234272ac5a50b46 0x44c72bc8d71aa6)) (q (w 0x35bc46b4e59822a 0x1b6c5238c0f084a 0x132423b88e30e9e 0x26a44fd8e590f8e) (w 0x10c39f87a3131e 0x35be2aa87450ade 0x235c46886291c11 0x219c08a811308fe)))) (q (q (q (w 0x43c26488710f8e 0x276c3cb4e098086 0x1b3c65a8a1d0e5e 0x23943d385490cfa) (w 0x114c46d88d71bee 0x1d3c46f85550ad2 0x1e9c68f4df791c6 0x23940e38e4c9cb7)) (q (w 0x37dc6128e0311a2 0x16c44678e0908ee 0x236446f8d6f11ce 0x136454a856b11aa) (w 0x18243a2856f08d2 0x15a472a845308b2 0x32244924df78aaa 0x382634a86e89c07))) (q (q (w 0x393646a898d11cd 0x309446884171659 0x237c467879d11ae 0x16c472ac8db11aa) (w 0x2a540878df71c9a 0x37de2aa856908a6 0x21c4406881d1c6d 0xb6c1274e5d9076)) (q (w 0x30446b788e50042 0x1e8c3b185a51c92 0x13644738c631cb2 0x15543a2856f0086) (w 0x238446f88d5152a 0x23943678ba29adf 0x1d4c2ea84230e36 0x23443018c8911c6))))) (q (q (q (q (w 0x13c427d847711ae 0x45406f811310b2 0x10c614845b13fe 0x1f1c08a8e369747) (w 0x11c426488171046 0x10c5d1846b093a 0x3144355897c9747 0x1e9c34187091a82)) (q (w 0x22f4472854b039e 0x93c16182d905b6 0x115400b802111b6 0x16c42d188cf1746) (w 0x1d142b78a951ade 0x237c2aa856909b2 0x163c2fc4ba391c2 0x175420b81cb165a))) (q (q (w 0x30942d888d1119e 0x1eac4c688d711ce 0x237c5d188d90f3a 0x2a54087856b11aa) (w 0x1c6c1a48e46965b 0x20344118e369747 0x39726b7c60310e6 0x37c6b7871b0b2e)) (q (w 0x165c5d14e459c8a 0x30425d1c873102a 0x397e3d18e5d8ec6 0x92c3188e3910e5) (w 0x1c6c43488749c73 0x21a6263859708fe 0x38b2730c6791971 0x38b62d187f3074e)))) (q (q (q (w 0x2092731c3a71c69 0x206c44bc89719e6 0xb6c71684771c4e 0x93c1258299059e) (w 0x33ce26c80170042 0x84461480210495 0x27d2732ce4908e2 0x14b2733c45508d6)) (q (w 0x1f0c5d14e6985ba 0x155422a8e670f8e 0x10c08a8e651c92 0x181454c4ba389b2) (w 0x37dc5964a998cf2 0x364c314868a965b 0x1bc428b84f10972 0x35dc472869305b6))) (q (q (w 0x1cfc1f187631316 0x239c46788d911b6 0x11a42b588d50b1a 0x15543a2856f0086) (w 0x16a42d085e3152a 0x1fca345c6090b56 0x20a26fbc477041a 0x32ec7114ca19942)) (q (w 0xe1438d4cbb928a 0x113c229868a9c47 0xc08f468b89b2 0x1fd668689ff0fea) (w 0x11ac24e8ba31c89 0x13642aa897108aa 0x1746e04ba38086 0x145c27884bb1b26))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c16d86f10dd6 0x1d8c6468d7711ca 0x23643a083e311b6 0x23842c688e7119e) (w 0x1364227856b11aa 0x16842f1804308d2 0x15bc5d185ab0b52 0x2e8e3a28a950aaa)) (q (w 0x1fd62d084d90fe9 0x93c16c82db0a5d 0x21e400b8021185a 0x136441d89ff0fea) (w 0x272447a452f8b42 0x30b63b187a11cba 0x25944a78a9912d1 0x2544730896a9533))) (q (q (w 0x1a2e3458ba29aef 0x2cb434585a91c99 0x2362345c5550ad2 0x8c43244b2d9c9a) (w 0x102c20782709747 0x27d21b3c3671b83 0x391607d85a50b5e 0x93a5cdc0131735)) (q (w 0x318a730c013003a 0xa4c3824e6b8ede 0x1e9c1b6879313b6 0x1d4c2a781cf18a2) (w 0x233c45e88e5062a 0x12a2736c8df11ae 0x39b25a4c46b1692 0xb0c16c82db040e)))) (q (q (q (w 0x4c00e8e610496 0x2a5408780f11bf6 0x934060806a9cdb 0xfec1fa821d176a) (w 0x13f42358477032a 0x1f3440d8e4509e2 0x56c60687bb0f86 0x39b407d816102c6)) (q (w 0x1d142b7804301ae 0x385a0adca950aaa 0x22f447288d1039e 0x32e20b1c8df119e) (w 0xb6c0b14e6d8cfa 0x1e844e44e6f85b2 0x39c63b188cf11ca 0x1ba2739c8e705b6))) (q (q (w 0x235a73ac4f109f6 0xb1c4144b6996d2 0x76c1d683309cef 0x76c13b83309cf3) (w 0x227414083c09cf7 0xa043524e7d8c32 0x39fe0f088570662 0x3a0624e84711c4d)) (q (w 0x93c741c0c11ac5 0x9fe13b827f1d0b 0x37dc743c81d1c4d 0x27fa744c24b1052) (w 0x24d2745c97312e2 0x1e1a746ca291cba 0x23d44b189651a0e 0x3a3e4d4895e9a0f))))) (q (q (q (q (w 0x296435488f907a2 0x113c7468d070e7a 0x93415286ec9a0f 0x181465a4e8d8592) (w 0x2422748c6770d9e 0x3a4e498895b1aa6 0x20a45da83fb0869 0x165c38d83090646)) (q (w 0x30a42388e6710ea 0x78460687bd0f86 0x10c26c855503be 0x3a046b1824e9d2b) (w 0x20a440d8bb5174a 0x30343de87bb0f86 0x357408f4e978086 0x1f7c3e284c70b32))) (q (q (w 0xb6421584311d12 0x92c1278299176a 0xcc41848e97002e 0x136473c8e95065e) (w 0x341c47347df8086 0x20a414b8e8d16fa 0x168c38d86a70612 0x126c43a85970b4a)) (q (w 0x228c24c84711cce 0x1ef43e18e491852 0x77c0f081db0f8e 0x3a5626c855503b2) (w 0x16941248df71be5 0x1a9441483c10592 0x30a442b8da10eea 0x228c422881b1d02)))) (q (q (q (w 0x13643e387bd0f76 0x1d142b780430ad2 0x1c5c1988a950aaa 0xf02740c32f0612) (w 0x3a2442085a50b46 0x93c73d82990f82 0xc2474080170496 0x1f7c74a832f0662)) (q (w 0x10c2b484d9021e 0x2a542aa87450ade 0x341c3d1895e9083 0x1264238849b0de2) (w 0x18b43758e8e9a0f 0x1a4c3548d0710d2 0x113c749873d0c4a 0x15542cb871b0bfe))) (q (q (w 0xe840f081d911ce 0xa5e16282970762 0x20ec42f846b08b5 0x13642d98881110a) (w 0x2174238845a90d3 0xa5c38d882910de 0xe8c1d888690b2e 0x78426c85551b1a)) (q (w 0x21b443a429783b6 0x180a683c46b08e2 0x116c4ff885908ee 0x21a43b9871b1a0e) (w 0x14ac0604e8189b2 0x3a3e12686eb00d6 0x3a4c74ac73d130d 0x3a042d188e71c4a)))))) (q (q (q (q (q (w 0x390a74bc3a10aaa 0x390e2358d0710da 0x11dc3b088750e35 0x116c4ff885910c2) (w 0x16c42d283a91c86 0xcb40f082971d2e 0xc1858113065e 0x15a426c810f1082)) (q (w 0x15543a2856f0086 0x10ca14bc68b152a 0x9341fd8d63035e 0x1f0c3de8bb51052) (w 0x10cc1fa83908867 0x1c6c6be88750c62 0x1f0c2aa85970b32 0x76c0f080ff01ee))) (q (q (w 0x10ca3b0c329064e 0x165c449443395ee 0x2106195871b0746 0x24a274bc75306d9) (w 0x20a274cc8ed07ba 0x1a9a74dc2d30592 0x168c4384e9d89ba 0xb4473b4e9f8b5a)) (q (w 0x2ed4141843285a3 0x10ce3e18309064a 0x92a73bc1c11ab9 0x20a416882991ac6) (w 0xeac6dd4ea18f7a 0xe145ca821c9b77 0x358c7134b9584ce 0xfd41fd88289d47)))) (q (q (q (w 0x235c3ce88d49d4b 0x2a543cec10f11b2 0x135412284a89d4f 0x1d8475285b3086a) (w 0x222407e81db0652 0x872754c567197e 0x2ed4124843507f6 0x2104755c309064a)) (q (w 0x11c465f85551d52 0x377c1c848419afa 0x2ed40be8d4d0d96 0x10dc261823b058a) (w 0x1d8475285b3086a 0x1ef40ed83270652 0x22b406b80ff0f86 0x3f40218cbf1112))) (q (q (w 0x377e2618e148ec3 0x6bc38d83250879 0x93c1248d630c62 0x3a941d18dd89c2b) (w 0x166470a82cf176a 0x37663e187bd0b2e 0xeb41d18bb51b5d 0x137c26e84330656)) (q (w 0x35343e18dd90b66 0x3a946e444339bbe 0x10cc0ed83290ec2 0x3f43a285551082) (w 0x22243e187bd181a 0x3fc3dd881b197e 0x2ed23b0c0d70086 0x3a9435184351c6a))))) (q (q (q (q (w 0x76c755832a9083 0x13ec23b8c891082 0x168c2d684c909e2 0x1ef460687610762) (w 0x206c65f88a30f86 0x35c02180ff0f76 0x127c69f8a128ec3 0xe8c21986a51052)) (q (w 0x2ddc71383b1075a 0x7844478d0f113a 0x1d142aa85670ec2 0x22243de8c0d01fa) (w 0x1eec40d8cbf1146 0x10ce06b804301fe 0x135425480671ced 0xe3c2d982670716))) (q (q (w 0x1d8644485971126 0x210615082a30329 0x92414e829b0329 0x10046ae4daf9082) (w 0x16640a04d5d9b5e 0x389c03381c11aba 0x1d8438d8309064e 0x11ac2388d7d1d3e)) (q (w 0x213c65f85550ade 0x1ef440387fb0fba 0x3f407f87bb1036 0x60c15647618ace) (w 0x9346b180931d1e 0x6526ecc7bb0f9a 0xb4414e829b0382 0x201c4148dd9053b)))) (q (q (q (w 0x37663de87d500fe 0x14ac70ac0bd05c5 0x3aa473486e89d53 0x60c74782451d53) (w 0x3764133813b0722 0x166438d86310c5a 0x16cc353807f0b2e 0x1f343de88330faa)) (q (w 0x10c6ef8d4d0f76 0xab40c180c08277 0x24e1268d630126 0x50438d862d053a) (w 0x1fec4498af71052 0xa7602187bd100e 0x5f46ecce830499 0x1c6c1c886310316))) (q (q (w 0x60405f4e838086 0x30c04a40bf8382 0x18dc11e80bf032a 0x1f747418711071e) (w 0x10c6a687bd100e 0x18c412640c384ce 0xe2c060871b1ac6 0x1b2c0618183031e)) (q (w 0x99c0218d4d0de2 0x1b2c16e8e768187 0x1c6c31b838f0716 0x5f41c84e8384ce) (w 0x62c1c8417d8306 0xb8c0be80bd031e 0x3a0c388862d0dd2 0x99c061823b048a))))))) (q (q (q (q (q (q (w 0x137c26e84d5053a 0xc9c194813b098a 0x22b4451887f03b6 0x1ef441988070fba) (w 0x10c4448ddf1a9a 0x3a8412440c381ae 0x1a84141413b95ee 0x2e405a818b8dde)) (q (w 0x2b4058818a816b 0x358c31980b5032a 0x3572056c24f0492 0x2b4058c2d10382) (w 0xc9409d82630802 0x201c3ee884f0612 0x652056cd4d0f7a 0x2dc05782d106fe))) (q (q (w 0x38e43188d630492 0x1664056832b0e36 0x35343de85b30b2e 0x2c414140ad9bbe) (w 0xc2419281410276 0x201c3fd87dd109e 0x18c412440b18f7a 0xf0444982770e36)) (q (w 0x2dc0578194816b 0x38e43188d630492 0xe141bf83830e36 0x1374058832b016a) (w 0x30c05684c509be 0x22246068ddf1a9a 0x35c3de88451146 0x2fc42040ad8086)))) (q (q (q (w 0x1ef44038093047a 0xa6c0e08b748127 0x504414809305a2 0xc9c03f871b0eba) (w 0x201c3fd87d503b6 0x238a049c0d70f7a 0x2a6446d86831972 0xb441248df3040e)) (q (w 0x358c47087bd08d2 0x10c3dd881b1c4e 0x2a542aa87450ade 0x11dc43a80931b76) (w 0x168c74f84f109f6 0x32fc3b080ad0b5a 0x3fc3e187bd181a 0x15bc219804301ae))) (q (q (w 0x3f454a85550e8a 0x99c1bf8e768127 0x16cc73e80670b32 0x377474f8e2716ee) (w 0x1f74235847108a6 0x2b60f08845100e 0x22746a687751bbd 0x3f42b3888f1a1e)) (q (w 0x2be65f888901fe 0x1eec40d8433015a 0x30343de8cbf1112 0x10c04980fd01fe) (w 0xa5c54a80d70ade 0x2352049c5550e8a 0x2b6049829702b6 0x2f4058c6e905c5))))) (q (q (q (q (w 0x2de122860d016b 0x87205cc2dd1ac5 0x11ac23884c91046 0x2b40498ea6817f) (w 0x399c43a8e0e8127 0x26cc2b481e109b2 0x11c43a28555060e 0x282411e84a8815b)) (q (w 0x16cc1f984d50187 0x35f438d85971126 0x2224183855503c2 0x824414415b8ace) (w 0xab20c7c2490317 0x56c0564283854e 0x36343e387c30e8a 0x1364614415b860e))) (q (q (w 0x84465642978ad2 0x165c1c28892853b 0x239c5618e94864b 0x1006750818e8707) (w 0x10ce07f81df1365 0x155468580ad052d 0x56a262c4330f86 0x56e08a811d0866)) (q (w 0xeb41d18bb5031d 0x56a0c7c3070656 0x1f0c3de818f1d3e 0x11ac08a811d0866) (w 0x13541c580c282b7 0x159c2cb85b31126 0xcaa061c0fd1112 0x3a7c18380c3064a)))) (q (q (q (w 0x15541838d7d0e36 0x29e412740c388d6 0x90426b84a88c1b 0x99c69086cd0c1a) (w 0x2ddc1408e7d0d4a 0x114c6ee888f1d3e 0x11c40ad80c303c2 0x22b4451874508d6)) (q (w 0x10cc3de88450f8e 0x45408e84c501fa 0x1f1c4448dde82b7 0x135e03f8e8e88e3) (w 0x183626f84d51bb1 0x21fc15382a909ae 0x1f343de87d50f8e 0x18b426b42a78f76))) (q (q (w 0x25c1c5860d0e36 0x1f1c43f82a7164a 0x1f343de87dd0faa 0xa9e6a682110f76) (w 0x2d226bc07f1d51 0x18b426b84df09aa 0x2c9404b838b0e36 0x3a741538d23048a)) (q (w 0x1f543e388a310fe 0x353410888330fba 0xa743de8807037e 0x35346ca830703b6) (w 0x25e2aa80fd08e2 0xcac13b8d211d41 0x353410880970492 0x25e07e830708e2)))))) (q (q (q (q (q (w 0x2d674282411c29 0x20a204bc0af012d 0x1c6c21a838b07ee 0xa740de887505b2) (w 0x63c1d881db1ad6 0x376214ec807060e 0x1c6c03f875d0316 0x334443a84c309fa)) (q (w 0x1f1c43587c31a9a 0x3a7a0c5c7bd0faa 0xa6c41442a78f7a 0x1c6c11d875d1412) (w 0xa9c23b88750316 0x1ef42aa830703b6 0x62a261c0fd0f86 0xeac1dd8ea10276))) (q (q (w 0xa740df84c30656 0x201c3e18555060e 0x25c05780fd0f7a 0x1d1421984c502b6) (w 0x25e08e811b022a 0x258c48485d51311 0x1d3c53540af92ca 0x247c47e892302b7)) (q (w 0xd2415688288317 0x56a1a3c30d068e 0x35ac596415b8f56 0x37ec3e1816502c2) (w 0x1d142b780970d16 0x2a5408a811d0aaa 0x1a2c6fd85b10126 0x15543a2856f012e)))) (q (q (q (w 0x318a261c093152a 0x25c34584c301f6 0x24c54a87450ade 0x34d441744d78aaa) (w 0x20f438d887b0eba 0x3a7c2d1886f0992 0x11ac25484d509ae 0x844104801f1cc2)) (q (w 0x74009824b0692 0x15bc04b868b0986 0x1d142aa8093152a 0x137e72a88d889af) (w 0x46c08784d71cde 0x1a2c2618e6101f6 0x2a543a2856f012e 0xf1226bc5550126))) (q (q (w 0x21f41c8853105b2 0x228c45085991096 0x9e43528b7b1686 0x200471d460d8dce) (w 0x168c70d87750fe6 0x9e423584a90c1a 0x137c16c81628c1b 0x1c443068c630d2a)) (q (w 0x135c6e18b4716ee 0x92c104834b0692 0x7c00e8e6101f6 0x25c34584c30026) (w 0x2a54087811b0ade 0x24e2aa87450126 0x251449f8e5d1285 0x390c711832c812f))))) (q (q (q (q (w 0x15546838e670616 0x343465f85690987 0x11ac2aa85a10b4e 0x1d142b7804309af) (w 0x137e2d48555152a 0x217c1d186031ad1 0x25cc22d832d10b2 0x1f7c29780030616)) (q (w 0x15543a2856f0086 0x159c2d385a1152a 0x10c08a84c48a5f 0x1d142b78a950a5e) (w 0x13162b384df0aaa 0x14be6148e491b51 0xe1438d8e8b10e9 0x21840ed884b0782))) (q (q (w 0x116c196832f10c6 0x3a221c2c0030616 0xcbc12583090532 0x14bc0ef84331cf6) (w 0x13141c28c291c92 0x15bc02185ab0ace 0x137c54a85550e8a 0x10d21c2c5a70b42)) (q (w 0x63c12683290696 0x6cc0dc8c0d1ac6 0x3fc3e187bd1aae 0x1d142b7804301ae) (w 0x28221e0ca950aaa 0x10bc1958c0d0476 0x355c18483a30366 0x3fc3e187bd176a)))) (q (q (q (w 0x1d142b7804301ae 0x137c54a83c10aaa 0x8ee2aa83850ad2 0x5041248daf0439) (w 0x6521e0c309064e 0x1c6c449838f0716 0x99c6b443c18782 0x934127821d064e)) (q (w 0x30341e081b11ac6 0x206c3de87fb000e 0x258a1e0c0d70f76 0x35da262c94b1cda) (w 0x2df454c84c51822 0x282474e82070dda 0x1d6c449838b04ca 0x21d41e083070e36))) (q (q (w 0x25cc27884fb09fa 0x35c45187c308d2 0xf063a2856f0086 0xc2419382d11d45) (w 0x13163dd881b0f7a 0x65474e81b10161 0xe3c1c5826504ce 0x3034262871b1126)) (q (w 0x21d43de88331146 0x37a2058c0d70f86 0x1c6c44983250716 0xf0443a80b1060e) (w 0x25cc27884fb09fa 0x32fc3e1823b1a1a 0xe142b480d701fe 0x15bc02185ab0b42)))))))) (q (q (q (q (q (q (q (w 0x137c54a85550e8a 0x2c604985a90126 0x24844938c9d1249 0xe166168a988477) (w 0x93c16d8e730475 0x16a46fd8013003a 0x2c434580930b56 0xe2c0588b2c8717)) (q (w 0x25a058c0930b52 0x25e5be823b1386 0x39fa1c5ce2111d5 0x228c5088cd11a7e) (w 0x4ec4168ea110d6 0xc2c18487c70f86 0x16a422c84530502 0x215c19783310b4e))) (q (q (w 0x303209dc1e10ad2 0x1ef40c78d570366 0x1d142b780430f86 0x389a0c7ca950aaa) (w 0xb746b181bb0236 0xa0435285ed0dde 0x227427884fb08d6 0x159c686888f1a1e)) (q (w 0x32fc45185ab0b4e 0x1eec40d87bd100e 0x4ec07f80f7031e 0x1d142b78a950086) (w 0x24c05881e10aaa 0x17b209dc0930b52 0x2bfc1c883c50862 0x212c10e811b0696)))) (q (q (q (w 0x226c45187f71032 0x2d145a58b7b09e2 0x63e13c82990086 0xe2c46c8d2711cd) (w 0x2bfc1e28390843b 0x20143fc8843104a 0x87408d834b0376 0xb6c16e86e70bda)) (q (w 0x1c443008693031e 0x92c14c82790e2e 0x746ff8dc3168e 0x169c2d58dfb0026) (w 0x1a2c05880930b42 0x15bc54a810f0276 0x24c2d485550e8a 0x1d4c4ed8af88127))) (q (q (w 0x30443be89350d6e 0x257a058c73d0ec6 0x2c409dc7a30f42 0x6ee23984c2831f) (w 0x259448487a116a1 0x1e84472421d9262 0x296210ec21d0162 0x1aa44dc83a11b6e)) (q (w 0x2c605888e0871f 0x8742dd83c18276 0x11cc73343c58b6a 0xf14473445188a2) (w 0x221c6ef43c58126 0x2d041d788a10b72 0x39e41988b770d4a 0x130e0f088570b2a))))) (q (q (q (q (w 0x13164978b51120d 0x15d426fc03d1c55 0x16fc2648cbf0232 0x234227ec5550b82) (w 0x115c27e88d716a2 0x4ec68881e10b6a 0x23fc5a9890a8a5f 0x384c499460d8f42)) (q (w 0x1ef4109860d16a2 0x1e8468884571b0e 0x14bc47285bb0b6a 0x14be07b80ff0e8a) (w 0x239a306c0390495 0x24c261852f8a5e 0x15d4020860c8987 0x130c1e244df89be))) (q (q (w 0x16d405888e6878b 0x1ef444f40b196fa 0x2ddc22c830b1cfe 0x14bc0f08569065e) (w 0xf1405881e109be 0x2c62aa87450126 0x2b4c2e181890869 0x222c2f28e11075e)) (q (w 0x1364585883d0de2 0x37e42b485951cf2 0x13746ed43c585b6 0x37e42df84c39c22) (w 0xe8464c452f81fa 0x1d8c4d487530f32 0x354c46b460d91fe 0x131439e82db0c1a)))) (q (q (q (w 0x13143d188de898b 0x130a262ce930b6a 0x239a261cdf90b2a 0x131616d852f098a) (w 0x32fc21e832909bd 0xb6c6fc8d0d0bce 0x13143a28555078a 0x2c40498555078a)) (q (w 0x1d4c2098b26878b 0x14be498893f098b 0x6ec306c1190ae9 0x77c18589ff0f8e) (w 0x13242aa8331065a 0x14bc39e87808c5b 0xe84473868b8ec6 0x13642da85c10c5a))) (q (q (w 0xc2457b86368d43 0x77c0ed87170616 0x1b0c198832d1266 0x1e6c1d087530e9e) (w 0x3894203868b164e 0x1a8635088e70b6a 0x21d412483230e35 0xb2437586c7054a)) (q (w 0xee441788771616 0x1324708883f0752 0x15542e08ad90c5a 0x1e94712462d89b2) (w 0x25143d589608d4b 0x1654350862d0d4a 0x1a2a316c5550ad2 0x2c9c3a9868b9d32)))))) (q (q (q (q (q (w 0x276a350ce25080e 0x1d8c3a98af91aaa 0x24f2345c4d30d16 0x3842352c7a50f46) (w 0x1a842e085bf0d16 0x239c470873d0d4a 0x1b8c2da862d01fa 0x24a438789008c5b)) (q (w 0x2402345c7630f4a 0x235a350c92916a2 0x1a842038b270ea6 0x1a843d288d88d43) (w 0x18b42dd88e70b6a 0xf1405880930e8a 0xf1603184a68163 0x116465b830b0f8d))) (q (q (w 0x7842b48857065e 0x170460685748c5b 0x116418584f90ddb 0x15542b4832f0c5a) (w 0x361c2d9462d83c2 0x1ef44448b770b2a 0x3f407f80f7197e 0x2c40f084df0c5a)) (q (w 0x2c604985550e8a 0x22042ba81150f6d 0x1d8626c85b310d2 0x21d23eec11501c1) (w 0x82438d84ff0c76 0x2c9443b80ad0992 0x1c3e182970f8e 0x10cc1d4815d0fba)))) (q (q (q (w 0xcb42ca8ccf0e8a 0x15542b484d9060e 0x15d2056c9b303b6 0x27fc3de81bb022a) (w 0x2b43b085b91b0e 0x10cc2b4859509b2 0x15541838ccf0e8a 0x224423885c2815b)) (q (w 0x30c1088d4c8377 0x6ec08d857506a6 0x32fc07e83070aaa 0x16546ef80f70f7a) (w 0x32fc44480fd0e8a 0x333c2198093015a 0x30e0588555060e 0x34320ddc6cf1b35))) (q (q (w 0x32fc06184718b72 0xc1c6678093015a 0x16ca056c0b10aaa 0x3f40f08b770b2a) (w 0x32fc2388cbf1112 0x333c05681e11366 0x24c2aa80b1060e 0x13246fc86a2815b)) (q (w 0x1edc3e382c51136 0xcc40ef8e791162 0x2f4a058c32d0616 0x21b43f98063176a) (w 0xb143e040c393fe 0x104351824d1136 0x13fc2ba8c890072 0x2c406184f909e6))))) (q (q (q (q (w 0x77c38983090eee 0xec473c8331065a 0x1bb426440b18e8a 0xc2c61487c71cce) (w 0x170a061c5550e8a 0x20f43e3888b0226 0x8f425344718992 0x218c439845b0c76)) (q (w 0x91411e82ac8ddb 0x180c106863a848b 0x914253845b10b2 0x1bb442a882f0806) (w 0x13cc28084ff0b82 0x3a0438d857508e2 0xcb40ed83ab0ee6 0x16c43a280c3065e))) (q (q (w 0x16542d680b10b52 0x14c2058c5550ad2 0x129c12682c9058e 0x11cc031887b0416) (w 0x30e4ff883d0fe6 0x58e74d82d102c5 0x129c126845b10ba 0x17042ba80390082)) (q (w 0xc2406184f909e6 0xb463a284df03b6 0x18ec22d886110e9 0x13fc01c8041094e) (w 0x30c38d857509e6 0xcb41d587731d02 0x2c426f81db05a2 0x16b42d485b10e8a)))) (q (q (q (w 0x2c62aa85690b2a 0xeec14c8e891ca1 0x92c12787170612 0x77c00b832f0662) (w 0x16542d680b10002 0x2c62aa87450ad2 0x13f474f8c0d1c01 0x3fc2aa84df0f7a)) (q (w 0xc9c061c5ad01ee 0x3642168c0b10e8a 0x13f63a786050d9e 0x104c3cc453191c6) (w 0x1d3c49946038ea6 0x236420386030f32 0x1f7e08f85748ec3 0x13243f884f90b82))) (q (q (w 0x3fc2aa8cbf000e 0x18c252481981ee 0xb6c718484188e6 0x170a421c5ad058a) (w 0x210c21a843d0312 0x16542d4883d1116 0x102421b48438b5a 0x9a44048851037a)) (q (w 0x21bc44f485f905a 0x38d438d88698d46 0xb64162885f0eba 0xe4020824d0c76) (w 0x13fc2e085751912 0x155442184f909e6 0x21de2d685a90e8a 0xb1c14d81c10325))))))) (q (q (q (q (q (q (w 0x1c6c3ae87f30282 0x11ec01f824d10de 0x4642ba803d008a 0x170c264880b1002) (w 0x155474f883d1116 0x16b42ca85a90e8a 0x1c6c4348776807f 0x24f43d48602858f)) (q (w 0x1e9c3b04869925e 0x2394163875b10d2 0x100e201813c8ec3 0x21bc42787fb1052) (w 0x1ba416487710e36 0x104126863b0ec2 0x13fc2e085750072 0x21dc01f84f909e6))) (q (q (w 0x30c0ed83291032 0xb442d485950b5a 0x16d43a280b101ee 0x155405685b10126) (w 0x137c061862c807f 0x15543a2803f03c2 0x1bb201fc0ad0126 0x45427984ff0f8e)) (q (w 0x3a0438d857508e2 0xcb42d485ad0ee6 0x16c42b489b30b2a 0xc1c66787450866) (w 0x84431d40b18aaa 0x282414d8dd88187 0x76c03f8b250412 0xb463db87d3060e)))) (q (q (q (w 0x1d7416887730655 0x6fc06188730e36 0x13fc2e084a3053a 0x3a7c27c84f30a02) (w 0x16c42d485670b5a 0x1ef43e18cbf0e8a 0x2c407b87b71006 0x10cc2aa8307199e)) (q (w 0x2c601f80ad0126 0x824508829b1411 0xeac1dd87c3105a 0x7844d9832b01ee) (w 0xc1c2198ccf0162 0x15543a280ad007e 0x1d2424e8e36807f 0x116c3e380df0aea))) (q (q (w 0x2c60d585c2815b 0xa7646f8d1f11c9 0x16cc0b380b11659 0x20fc442883d1116) (w 0x18cc6a182e28163 0x1f6c2ba8437017a 0x16ec3fa85e50bce 0x99c1c683810162)) (q (w 0x92c1278e2704ca 0x5c00d882b070e 0x2b4001802108aa 0x2054410883710b2) (w 0x1d14436883b0992 0x15542b484d90b2a 0x59e40f8e268163 0x30343f88021002e))))) (q (q (q (q (w 0x15d431a80df023e 0x2c427c84ff0b82 0x15542b487170e8a 0xb4640a8e2e8163) (w 0x116c27c84f30789 0x137c168886110da 0x136405880050002 0x15543a285690b2a)) (q (w 0xb4601f8b2c8163 0x2c601f80b10125 0x4d609a811301c1 0xb3c5da81371719) (w 0x389c125824f041a 0x1f1c01080170036 0x222c2e181ab026a 0x20f42648e111042))) (q (q (w 0x130a00dc4d910da 0x4de2da821d05b6 0x239c7498c89031d 0x6c27984ff0b82) (w 0x24c2ca80b10b6a 0x170a00dc5550ad2 0x27fc44584730c1a 0x2052058c001107a)) (q (w 0x129c723845b10c2 0x13cc2ba80390082 0x15d21c3c00109f2 0x11cc0318e470082) (w 0xe1c43689ff102a 0x6c59643878002 0x15a42ca84d9070e 0x1d142aa8093007e)))) (q (q (q (w 0x350c2118ab28037 0x8ec47e87630ea6 0xb6c673423b9232 0xe3434586a0871b) (w 0x8743b18d430d86 0x179c2d3823b0e7e 0x16dc2dc85b50bca 0x24c00d85bb11ce)) (q (w 0x11ec6fa401b807e 0x210408c8d330aea 0x3d407d8e4509be 0x20f4708881510ca) (w 0x8ee2b3855510da 0x130a1e0c5b50781 0xb6c11d83c58b5e 0x1d142ca85c10782))) (q (q (w 0x63e0c78e928783 0x4dc0b281610879 0x16d41e0818f05b6 0x17041c389f4826f) (w 0x4dc47341618b7e 0x246c3b18602826f 0x2da446c418f9232 0x4dc352818f0783)) (q (w 0x4de07885b511ce 0x24a07ac0f51c89 0x4de00d803f026e 0x1b0c49285e51911) (w 0x2c9c3cf87a11236 0x1d8c3a9842316a2 0x16ec2da891911fa 0x1d8c1c6821c831f)))))) (q (q (q (q (q (w 0x16ec2da85e50bce 0x63c1e0818f0e7e 0x6c09b88e701e2 0x364a00dc03f0126) (w 0x15d4108830f1cce 0x46c2e08a45116a 0xc3c09a41378aaa 0x83c09b413582c2)) (q (w 0x13642ca8745148a 0x11fa0c7c5550ad2 0x219400184551cca 0xe1c708883d026a) (w 0x1d1408d85c10aea 0x15542b484d90b2a 0x1d3c36d8d1c826b 0x25a41c6c9fb043b))) (q (q (w 0x1df414880af1822 0x2be39f87630f02 0x2bc4ad8c1112bd 0x1872057c7630276) (w 0xb6c6fc413b8cee 0xf0627f80c3015e 0x11c63af85b509f2 0x11c2239c1151619)) (q (w 0xe344a044718e8a 0xe3639f898d1352 0x30c1c6898d1279 0x16d43af84f909fe) (w 0x8400b824a871b 0xe32261cd2d0f8e 0x16543a288d508e2 0x4d42aa856909b2)))) (q (q (q (w 0x57c698413591ce 0x24920afc2db1cc2 0xe36490892309fa 0x11c600f84511a99) (w 0x34c41c280130951 0x11c411d80f509aa 0x83c108815f071a 0xfe45228473040e)) (q (w 0x1d1408d857508d2 0x17042df8b2d0aaa 0x13f44b6415f826a 0x57e0af88e68477) (w 0x83c2ba803d1c8d 0xe1640787bb023a 0x1bc21c6c03f11a9 0x2dbc3cd447185b6))) (q (q (w 0x30c31c86c30e2e 0xf143af45bf8422 0x38321e2c59505b6 0xd4c1a6871707ee) (w 0x22641e280af0422 0x13e42b685c3111a 0x2be2ca85b50e8a 0x222c1c280fb1cd5)) (q (w 0x15d406b85950b86 0x15543a2815f015e 0x1d1405783c1026a 0xfc00d815f0b6a) (w 0x2be473838d0126 0x62a07dc6050275 0x1d8c35288d9131a 0x24c01f815f015e))))) (w 0x4ee11c876f0036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,50779459684774047973294121),(17,7674638256168252850309),(21,564557484216872355952596328596),(23,9002857885867424759941),(25,108312969494662),(31,756661917841793065),(41,1035941177416278159),(69,539803820480350808250998997125),(73,756661918311833641),(75,76473782021170083232481332),(84,113260906021007),(86,168269113036224707265692628215109671362686380150213792274409635844),(87,415985333737669005947242553385),(88,160629894483976823965189739383252448747527),(90,125063971277144580354487948056967029635042591902204201661634756612),(91,1863596898966022293264608860182180866821342892512690421772),(92,279796211351214582156813713412),(95,1825632288867770111421064421892102),(97,35667370430758767548620841),(122,42882899812358),(125,9003096605238333579460),(132,12080873621),(134,495452590638030889),(154,20605143552882001385753123440952680468),(155,160629063594765189498326057864061826359302),(156,117658348609669),(157,76468395472814770903244841),(158,46857761528237877659098425386554589202),(159,10404369016175280226331),(164,1126021967331434643),(171,65892360838755939798630540),(173,1126026915536707743),(175,20605143552882001385753123440952680479),(176,10779734350194465729753547416247927484652175114244),(177,119687198177946159703900188),(179,992859347341563968786670878726),(190,36874451373274902995132439),(199,28715198242080483461816340),(218,711654512695975969),(221,1153058959735447742),(253,828761848849604741),(258,69823878703367138647023751),(265,463926292795170823),(268,17531416839961858464342022),(270,1139537714419056815),(285,9298199470568759066736),(290,33247747647359167246745609),(302,70126220762173494038659208),(308,220455974060076),(319,1159747652645296404145227591727190370659909636),(321,292187097019033137788999819302),(325,9002839869819446468756),(326,113260906135695),(329,1067448230181314708),(331,30226171080663987229081604),(334,9445732882515049185376),(339,562992835582803972),(355,170161456581006614329744240305647215067180),(360,6198664512300646924329),(393,14351828127814722674706),(399,76473634987712128386293907),(402,224308694573117),(411,846777897163456660),(414,8449437548707872800916),(416,9076653869361651949718),(419,980481758603432138102689423374),(422,34088551759894),(426,531454996156563478),(432,105014636109975),(433,855785096552431766),(435,74356059178275094828253334),(437,6936804533563372576901),(449,125907034816636),(450,534943489022271305158343104555215197716484),(451,1315885540795222874830707695464215449885286407),(452,30829748429675369062522886),(453,5756059726129482072092),(455,77380587593330981645754388),(459,74357940935336641697374386),(462,1153056759436763291),(488,139100905914525),(500,9298023808193998979227),(501,1135012671898681500),(502,1130533811484336284),(503,1153045214564843553),(512,539024550627188839164164020146809614680068),(513,3546202345348808409149722696811402628002185234),(515,106115690315806),(520,343036697153072989313206916928791655219254),(537,30240126869509),(545,1139516820946346144),(552,3320805786572240232466),(562,125357748953253),(568,4169450606598088564777),(569,531472588946726931),(598,8707894637619850805385),(601,270245118056210477),(609,8295797713178085907367099583741958),(610,139103120662711),(612,224306412503116),(619,2515310974928803032883668894261254),(621,2292169807269803029477903456124964),(623,35667148993257142550298631),(635,436900846203305999),(638,132506655170726),(656,1837530776884428881),(663,9335079444064575684662),(664,132506520436838),(683,373841655125557252),(696,51682885550102),(697,4353854987594686193683),(699,140754468831420),(704,999917878962077846),(707,1035932930072174726),(735,633892399851003345053795409961),(738,3505286745255513260062),(744,1013428127148531847),(748,1139531116677685405),(769,1153058958460068023),(784,1062977070777794724),(787,1071984270166614182),(805,1071984270166769830),(813,4353940564784773193801),(838,1049465172316979241),(850,141304223498304),(902,972895731106570438),(903,1126030763625996447),(917,1139534414944387231),(943,3542202753600092471326),(950,74357940935341591244529842),(959,139103590424749),(961,35667149065308140458000406),(963,9445872506199669448854),(973,140753462083774),(974,35187996393495),(987,213856219611140),(988,927853684095951003),(989,216055242866692),(990,218254266122244),(991,9445602263833211363488),(992,213858904293420),(993,222652312633348),(994,3318039),(995,224851335888900),(996,486445941139333188),(999,3252489),(1000,3318025),(1003,3285261),(1004,3350797),(1006,26297162090371741957390355),(1007,5638802049961597885530147710451718),(1008,3350799),(1010,3252501),(1012,3318037),(1013,3350805),(1015,3252503),(1017,3320765255823988736044),(1019,3186971),(1020,3219739),(1023,3318043),(1024,3350811),(1028,3318049),(1029,3350817),(1031,3219749),(1032,3252517),(1033,3285285),(1035,3350821),(1036,2393559569042402349379250429272070),(1038,3252519),(1041,3350823),(1042,216057927548972),(1043,8052418705686226400891200778698770),(1044,217707194990636),(1046,222105241501740),(1047,224854020571180),(1048,33852284393686771224117264),(1050,3285297),(1052,3350833),(1053,213861052039244),(1054,216060075294796),(1057,309515236472068124968053211177),(1059,37479061866046405432672284),(1061,3350845),(1066,3350847),(1067,3984965149811403989012),(1069,3219781),(1070,3252549),(1071,15952054454613563964508836140385796112),(1072,3318085),(1075,3252551),(1078,222657145061452),(1079,218259904036963),(1080,217709342736460),(1081,224307217989731),(1082,222108194734179),(1097,1837536825943212090),(1098,1819522427433730106),(1099,973058653942692927491902128172),(1102,3837377668281373466665),(1107,1134992872366907445),(1108,125357748199465),(1111,18135842856281024290144260),(1113,4353823448651587272735),(1114,391848905400533023),(1115,8560329705973257527462),(1116,8560329705973257527465),(1117,77380144857964065217847501),(1119,8523413684433733386406),(1120,901257829432703996034072281156),(1207,292766964819157021),(1208,463922444504809545),(1209,463924093772251215),(1210,64877494984726),(1211,12953575596),(1212,140753462083795),(1213,436896996973273119),(1214,123710025089228),(1215,15101321420),(1216,531458844581601302),(1217,391847256133115935),(1218,4353927054535982620742),(1219,139104597057724),(1221,139104395690165),(1222,16980123829),(1223,139103321890989),(1224,105015844110495),(1225,828762947891486870),(1226,828762948696793238),(1227,128106594902116),(1228,101709120978984),(1229,8338387735762541396008),(1230,74357498236005668642955430),(1231,828760198642581558),(1232,101716972797992),(1233,1153060609204256956),(1234,8302034751047589240992),(1235,1013428127148458119),(1236,139104597319868),(1237,9334908288592877338778),(1238,837769048171552933),(1239,9113790554088039424148),(1240,106115355779241),(1241,30240126828564),(1242,1139548161054310509),(1243,972895730300870806),(1245,7932928714643804070023),(1246,968384434159108228),(1247,6936804533563641110676),(1248,77380587593332633128796335),(1250,855785096552530070),(1251,123710025187532),(1252,1153060609606459549),(1253,105007722922016),(1254,8560262140434176327816),(1255,105015844151461),(1256,1153060609002676412),(1257,16107995241),(1258,571989054014914226403918659716),(1259,8781695141206178586793),(1260,9334881264245931221125),(1261,12819292332),(1262,125352715100269),(1263,140754468438125),(1264,5839028244),(1265,1139534415481462938),(1266,4563820564),(1267,8523301086745796616327),(1268,7932928714643804045462),(1269,1108016365116743870),(1270,86867928686625),(1271,201766424133708),(1272,1153060609338491102),(1273,109960826789897),(1275,2140029502323630850052),(1276,623995533130310267332200071364),(1277,139100905971886),(1278,32989040255012),(1280,37783101313563761207377956),(1281,9224371956382669463709),(1282,76473561146694288360972484),(1283,9335097462319832735908),(1284,531458844581601318),(1285,62871706505693199774892168),(1286,75566866777478066511241399),(1287,9334881264245931221139),(1288,3837377660034230853670),(1289,4169419059958408093734),(1290,100617327853740),(1291,76473634987712128990462130),(1292,3837314623934776664072),(1293,633898146676441616215547707565),(1294,9445818464106941382829),(1295,16845750444),(1296,563017031214440493),(1297,508960090515300369),(1298,67102393593621030745907350),(1299,1026930678283411508),(1300,1026930678417629238),(1301,9002857885867559002276),(1302,1040433780048076967),(1303,8449437548707872874653),(1304,35667370430758767011749926),(1305,1126035162746568767),(1306,4612172464368527114300),(1307,106115557138606),(1308,103915996954781),(1309,508962288599375942),(1310,120410617405597),(1311,73753035317191154129543332),(1312,37386952409108),(1313,9335097462319832473764),(1314,391848905400434719),(1315,1153060609338491070),(1316,62870636653085369849487502),(1317,7084252354570109820981),(1318,32988906012701),(1319,4353724365611360108575),(1320,563017031214342189),(1321,8302003221451882365087),(1322,77380587633871627583520972),(1323,9445818464106941358256),(1325,9445602261634590703761),(1326,6936754982421794029713),(1327,26296165952668867930267652),(1328,5192891141994123632034088530215056),(1329,9076811514592278274246),(1330,972895730301067411),(1331,1126023616330735799),(1332,106115557081245),(1334,77379554359465331444269213),(1335,9076694401758298259591),(1336,846777897162416149),(1337,35667149065317486306836487),(1338,8781695141208258961583),(1339,77378373727311667630702749),(1341,563017031214735420),(1342,1153058960070918255),(1343,4169432575156343152648),(1344,633899656173292975843179880608),(1345,8523251547150365376687),(1346,77378373745326616365760657),(1347,75564874335441879278280861),(1348,869295895434641574),(1349,12953575478),(1350,75566940564452161588019367),(1351,9445840973301669093398),(1352,126457259827241),(1353,9445872513900143747260),(1354,6308945942),(1355,4990067045656851374555240179499174),(1357,1022418282630906004),(1358,9445859000898815402159),(1359,77380144857962415681773744),(1360,1013428677844189334),(1361,3837283095438514528273),(1362,67102393539577835217404049),(1363,8449437547608159715461),(1364,9076874545743393079471),(1365,9445872480361213518005),(1366,9076626847213997645974),(1367,4353927054535982620710),(1368,8523251547150365401238),(1370,56631627399206),(1371,131951059410985),(1372,71939277553794800009076881),(1373,1108018015457779889),(1374,6494006103054195196039),(1375,10470203527),(1376,1013428126611865759),(1377,139101174472878),(1378,32989040254996),(1379,1153056760510529715),(1380,9297978754048064987190),(1381,9445840983753674440876),(1382,9298194926832661831741),(1383,828762948696899734),(1384,9261364533069014925476),(1386,9445840973305092604063),(1387,633901773749003314991627419806),(1388,1824010081726464031),(1389,508942496181780497),(1390,1026930676807311390),(1391,131956697792617),(1392,1026930678417924150),(1393,1135039062794535017),(1394,131956831232101),(1395,7379517371482253041727),(1396,391848905400557599),(1397,562985691240456221),(1398,508966136420106257),(1399,1085494519158726825),(1400,454896551270432809),(1401,4169432588350818648072),(1402,37387422310420),(1404,1153060609338359998),(1405,752158315597078564),(1406,106115355779217),(1407,10404368998033204142103),(1408,463926292258414633),(1409,626473226744986180251969781808),(1410,815247201609703581),(1411,508942496047636512),(1412,968373436358566035),(1415,5963285945831363328468749115490310),(1416,1139543211305844895),(1417,1153060607257723039),(1418,1153060607727689918),(1419,9002880406064719110308),(1420,36876591420795475506798642),(1421,37478951172067865758367772),(1422,139102650900639),(1423,3837386691973973729321),(1424,972895731106570441),(1425,34155991781788153232621605),(1427,1139545960554700990),(1428,1067415241476603984),(1429,539803519761609985081052635269),(1430,8322023476),(1431,4169450606599095320655),(1432,7932964725840985636894),(1433,7932996253789706584092),(1434,563012082741321801),(1435,2361467001749538963486),(1436,9445602263833278414911),(1437,1126030763626258622),(1438,9445872498505235833004),(1439,73751559392992931148497044),(1440,37480832969667857997201452),(1443,3984965149810598518789),(1444,152463782291859812992512113288832195100680),(1445,13429788193594314162225),(1446,9002880406064719110292),(1447,1139545961830138078),(1448,1153060607727427743),(1450,1139543211775811774),(1451,19042574141505591390339090),(1452,1085489568940482741),(1453,30239858483222),(1454,4353679326866038972454),(1455,4353900032388126400519),(1456,4353900032388327940143),(1457,1135039613288546406),(1458,486445941273698340),(1459,35667149065323536439697440),(1461,1153060607257665695),(1462,1135029716073283614),(1463,860252403705200678),(1464,9445818460808339390640),(1465,486445941273698372),(1467,57181383270436),(1468,200664764760108),(1469,307042983687456031321362907180),(1470,141295566585920),(1471,57181383442509),(1472,1153054011261960382),(1473,9076870067985376272585),(1474,1085494518957662409),(1475,56631627538439),(1476,1135012121739755550),(1477,1004420926617862174),(1479,4612154448318535409700),(1480,37783285785506447387672613),(1481,4612154448318535540772),(1482,48851522419517562392042369729408851974),(1483,562985691508899871),(1484,1807992606000289103894),(1485,468396903785209861),(1486,76171551048213166906933438),(1487,60480052568102),(1488,74356870862035935812698271),(1489,74357498236005667501957255),(1490,35737282273297),(1491,9445872511701120458959),(1492,9335137990867449979039),(1493,633899657944351549203500228765),(1494,33853944789827131569438764),(1495,626470504595802700874704461969),(1496,179776191578188),(1497,619041958920279965994392551591),(1498,1819489987478298665),(1499,74357830281905344559374511),(1500,139104395632813),(1501,14757679017633627095070),(1502,8892371097102147199126),(1503,1108016365452378302),(1504,9445859000900962934956),(1505,1139543211775549621),(1506,9335151509360161947805),(1507,126459138875433),(1508,1108018014384038060),(1509,9445818460256838688944),(1510,1085494517548261569),(1511,9445872508951535780027),(1512,9076883578782177681577),(1514,77380329338910100013023391),(1515,1004420927825969182),(1516,1026943325016195102),(1517,968375087236792479),(1518,132504104681649),(1519,9261364504478491115668),(1520,138550679707702),(1521,981902929958609095),(1522,72845455265533976401526924),(1523,8560262142083443769477),(1524,77380476935390587122335950),(1525,77380587588827933520355534),(1526,8191327264457543311495),(1527,8523395679932774531204),(1528,968375087236817055),(1529,53198639737299335484866695),(1530,3837359659931050475552),(1531,12027664488512367419431),(1532,4706088535477877643381044008779910),(1533,463906499438460975),(1534,4353895502396998729735),(1535,4353900032388126875727),(1536,896273505820680260),(1537,436893149621911583),(1538,74355948497810652570968233),(1539,120411020517574),(1540,563017030878896181),(1541,122608969900183),(1542,1992383480595044417540),(1543,1153060608801169580),(1544,1153060609606951141),(1545,4612194982366663966780),(1546,132506654875825),(1547,468429891483254792),(1548,77380144830940816776732848),(1549,37783101295547711215902773),(1550,1139545961628442814),(1551,508960090515644448),(1552,711647912471830561),(1553,9445602263833815384224),(1554,51682885427231),(1555,126457260343401),(1557,4077200137519685785670080755408929),(1559,9003074085041173471396),(1560,99516339626118),(1561,609136019573626447386241253544),(1562,37480832969667857997201445),(1563,633901773675085733208218075309),(1564,4612194982366798454852),(1565,9445732866023918813356),(1566,604173076889564994062798725297),(1567,1035925232349929606),(1568,77380144848956865694474416),(1569,8449437547608159789189),(1570,4169459613797343305745),(1571,4612194981816908029993),(1572,77380144799411771564171424),(1573,1153054010657718447),(1574,77379443665485141428658326),(1575,9445818456959444771017),(1576,1085491220153893009),(1577,74357719601440902302261449),(1578,1044962122311262409),(1579,1153058959735447774),(1580,8781695141208057897161),(1581,1153052361591742654),(1582,1153054010859184318),(1583,1139540463197888669),(1584,1153052361591603359),(1585,68176163799068),(1586,292768063391268881),(1587,8818075149170713051206),(1588,9445746397715199697053),(1589,9076798002144061571207),(1590,436884902143983647),(1591,436884901674221599),(1592,74357129229057803179778183),(1593,604184865318429934081275101316),(1594,77380144857964063808102545),(1595,8560329707622726180999),(1596,4501537032622733451317),(1597,77380144857966262831538351),(1598,138554573168781),(1599,9003056070092773687460),(1600,123709756686490),(1601,8781695141207319584934),(1602,1135039063399170237),(1603,9076798003793396162695),(1604,4169459613797343305769),(1605,72845344589573134576918664),(1606,1139543212245295261),(1607,9445818460806728720560),(1608,9445818460806795878576),(1609,609136020754362200886062203080),(1610,9076798003793396162710),(1611,1139534415212847287),(1613,7932955736241568268438),(1614,16980517093),(1615,8523224525002509721750),(1616,30829748465705265861550086),(1617,824256599485046934),(1618,9002857885317668872340),(1619,1031424932129874068),(1620,423386197419933718),(1621,8301958157414907936913),(1622,19608202186965514929376544240745627652),(1623,8449455565305607004329),(1624,8523251547150365376678),(1625,5839044630),(1626,1071984270166999238),(1628,1085495069048881318),(1629,475423683554211570950372589596),(1630,1040457421293019305),(1631,224853684822022),(1632,123709689569481),(1633,131956831232073),(1634,9445872513900344762542),(1635,2545920927288631943174),(1636,73752924623204367514050724),(1637,131957436235919),(1638,633901169285962898889598427296),(1639,391858251249369095),(1641,307044796670384116238207369266),(1642,292768064666329117),(1643,562985691710218269),(1644,468429893161000996),(1645,64684283618913795393675415),(1646,1085494519158989001),(1647,9335097462319832539309),(1648,1153060607257468991),(1649,139104396042430),(1650,76473782561600386900557856),(1652,626473226744648405331644784657),(1653,8560329680133324923046),(1654,130305551278212),(1655,9261373532570748764310),(1656,74357719556396108056346774),(1657,11419141316526901909939895848413386644594721079301),(1658,1139537714217492639),(1659,1085494518890610878),(1660,1031430430090764457),(1661,9076653871010986516646),(1662,140754467790909),(1663,131957302001805),(1664,9335160519309470974141),(1665,75564874335441879613825181),(1666,139104194404535),(1668,1139543210634780829),(1669,454893802491289620),(1670,27381211214),(1673,77380586962741263316983849),(1674,72544293960492768682025108),(1675,633901773527669405504108732564),(1676,3800484172986658922532),(1677,454892702778163205),(1678,1139545961628704990),(1679,9445818456959444762784),(1680,531458295094239270),(1681,35667149065299893718212646),(1682,9335151503865019818162),(1683,139104060186781),(1684,4169432590551519699012),(1685,999919528229519510),(1686,531472588476825619),(1687,1648378493358686247),(1688,1918587496001439842308),(1690,831924723608170158329017245737),(1691,14315123789751604518916),(1692,9224480049371601682607),(1693,1013428127752831126),(1694,9445818456959444689056),(1695,508963937866604583),(1696,1153045213558153376),(1697,2515298598550983041090666382344268),(1698,688330328327469298499432202258),(1699,999917878961823879),(1700,999917878961578119),(1701,8523409192380991725769),(1702,30830486416546749686530052),(1703,1013429776953213073),(1704,123709689569425),(1705,139103321907359),(1707,1783478785061609504),(1708,30829305680793252013326340),(1709,222852783929048799819505975313),(1711,1071983720276615337),(1712,8892402627796626940069),(1714,247606143699950350403966746630),(1715,4169459613798484222000),(1717,14905261978522136944672),(1718,99517815898244),(1719,17282032998601409581726821136954605572),(1720,1035888394213187625),(1721,106115690586165),(1722,999917878961954963),(1724,454892702778335252),(1725,72241029379841192283472006),(1727,864795044384989340),(1728,9002857885317668872356),(1729,8560329705974398263431),(1730,1918587497101152796676),(1731,1783478785128718412),(1732,7010591510957923836054),(1733,9224480053219892322476),(1734,35737685082141),(1735,27203708962205362278154244),(1737,30830929165428868883472390),(1738,4353895506245625225257),(1739,309519165997544756920166334510),(1740,3837386668332997222408),(1741,1153058959534121150),(1742,1139541563112169662),(1743,9076653869361651949734),(1744,468429893160902701),(1745,1842007985816510510),(1746,9076901570639759335590),(1747,3837386693623442481193),(1749,8892402629997261234384),(1750,161082346160172),(1752,201764276387884),(1753,1035941177416278183),(1754,279808000370424894123485380652),(1756,851242456342577193),(1757,68723436593188),(1758,14942326625993236824068),(1759,3837377666631099293704),(1760,106115691372716),(1761,468429893160738821),(1762,8302034751047320469649),(1763,143617668984422448746939432964),(1764,508942496182009897),(1765,463904850170945558),(1766,9076653868811761819798),(1767,508942496182009901),(1768,563012080190865453),(1769,4169459613797343174701),(1770,508967238012370989),(1771,13221158932),(1772,1159747652645032722915952963726920701702094852),(1775,1567320846488952860),(1776,3837283095438648746001),(1777,222852783929048802568687697964),(1778,119990241451739538463703044),(1779,4353900032388126728239),(1781,292173496603584993958035865641),(1782,2393537277658033766504393810690052),(1783,4169432579004164341805),(1784,1787958190533656582),(1786,807168341448865030987638505513),(1787,2089311044680134223620899460161575),(1788,508963938873499696),(1790,3837377657284981751813),(1791,3837377657284981858309),(1793,594265624577617304826616905769),(1794,1139545960756265150),(1795,569519520464782982939780833430),(1796,4612194985665400447056),(1797,53803323994527478711566364),(1800,4575224925327454732316),(1802,413801968990553399821884927436806659604488),(1803,1085491215993135249),(1804,8892402623949275848863),(1805,224308761313356),(1806,563017030409134125),(1807,19608202248872189333364267682101248004),(1809,4353872999243007352882),(1810,9334917245206341795870),(1811,727940178934492589958258294790),(1812,1751952487889862727),(1814,20771459311631944455990658296627691548),(1817,824258248752488598),(1818,68726724984891),(1819,400220582430492951235215441899464352120836),(1821,46857761528237877659098425386554589207),(1822,9445602264933595349041),(1823,4501537032622733500475),(1824,549941167971283193968315329027127933796358),(1826,351296715262935046),(1827,722988418703555085364703068164),(1829,4169450606598088564753),(1830,12953026612),(1831,3726535066004918345748),(1833,454899300049461268),(1835,139103320850462),(1836,1139534406621519891),(1837,1085491220154335392),(1839,139104396026081),(1840,468400752277233669),(1841,68726725025851),(1843,222855504012178968680335556614),(1844,6815169430293048153002001983479849),(1845,139094663790620),(1846,1085494517279801510),(1848,139100368535580),(1850,508966138500735047),(1856,1315880095612636722445664287819774122151608324),(1859,982955827027280926587477884934),(1862,34156139369251540314693640),(1864,132506655170758),(1867,855784546461073558),(1870,1639378441399468076),(1871,26576134222),(1872,17281424422311224789912552945005674500),(1874,1783461190794838047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076024,get4 s2076024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c42a8e8d0809 0x137426a8891061a 0x170c1a683531a62 0x13e42b68e450ebe) (w 0x8442df8d2d14e6 0x1d8c2ca80970276 0x57c2da87450d4a 0x1dbc00d8135015e)) (q (w 0x25e11c8093007e 0x248a09ac30d0e35 0x4ee47e891b19ea 0x62e3b7898d1975) (w 0xe366968b9b0201 0x844697818b0275 0x22ac3f1838d0277 0x17942d3886d1076))) (q (q (w 0x16d401f87450b56 0x16e42dd876f0036 0x8e404980970b6e 0x22ac09d84c28317) (w 0x169c43683871a1a 0x62c2b485ab0bca 0x16d401f87450aaa 0x16e42dd876f0036)) (q (w 0x8e404980970b6e 0x62e1868e228277 0x225421d83450e35 0xe341a2c18b176a) (w 0x21b43f588751ad6 0x16ac2f385a71a1a 0x16e401f87450aaa 0x6c04b813b0b6e)))) (q (q (q (w 0xf0611c80930ede 0x21d46b583450985 0x169c686886d070e 0x15541e085690bce) (w 0x1dbc00d803f0e8a 0x8e404985b70b72 0x34c209dc0970276 0x13221a2cb9b0b56)) (q (w 0xd142b485a70986 0x4ec1088d2d14e6 0x6c04b85b90b6e 0x24c3a285550ede) (w 0x7b204bc239007e 0x16a4473413b84fa 0x30321e0c097068b 0xe472343c581ae))) (q (q (w 0x15d2202c5750082 0xdbc46b447f88fe 0x204c27c84048adb 0x4043f187e71076) (w 0x1d7a202c0050002 0xf142ba85bf89f2 0x1f1427c87de8c1b 0x389c40d8821107a)) (q (w 0x18340018013003a 0x1e9c301460d880a 0x18b647288df11ae 0x1ba436682c90de1) (w 0x18e431688d88c73 0x364c3ad8771093e 0x38dc06d85750e36 0x21b44558d311b0a))))) (q (q (q (q (w 0x4c00e8e268c5b 0x204440e886f0c5a 0x101430685c11d3e 0x6c2d885950b5a) (w 0x16d401f87450aaa 0x18361e082390126 0x256c4ae84fd12bd 0x2a3c3a788e28c5b)) (q (w 0x318a316c62d0f56 0x16543af85af0b5a 0xf0411c803f0126 0x238429888e48d17) (w 0x200471d882e8a63 0x1dc43ba871b10e6 0xd2c29882d30dd2 0x2e6c10382090692))) (q (q (w 0xfc2d88a5f1cc2 0x15d427984ff0b2a 0x8e4049868b09f2 0x239c2aa87450c1a) (w 0x34d437542d3812e 0xff43b8882d0c72 0x22ac06d84730e36 0x36c316871a8a63)) (q (w 0x4d63ae81348c5b 0x4c7308d350951 0x14c63a285308d17 0x404298862d11b1) (w 0x364c09a882d0d16 0x34bc103820f0412 0x21bc4558879071a 0x3a7c56c883b0fca)))) (q (q (q (w 0x57c2ba85b10b5a 0x1d14169811b0b82 0x16541e085b5007e 0x24c2aa860d0ace) (w 0x2d64472415f8472 0x72c46842d391ae 0x2a0461943c191be 0x14c618a87530826)) (q (w 0xb4e46a82d311b1 0x235c46783d51699 0x235447088d90e82 0x3c411c803f0b62) (w 0x2e6c2d88d308c1b 0x18341088d2d14e6 0x57c11c803f0e8a 0x29f20afc09711ce))) (q (q (w 0x27e43b486ef0e52 0x152c25b84d1156e 0x145c2c78d410a7a 0xa7468f85fb0bf2) (w 0x233c3d5874103a2 0x16d42b588df11c2 0x236404b82390126 0x15a422785b10b52)) (q (w 0xfc46a815f0aaa 0x57e04b88e70472 0x10f225bc1191b09 0x210c16784350312) (w 0x92431888748a7b 0x1dcc5da81ed0e36 0x204429e83a7076a 0x13e474f875f10da)))))) (q (q (q (q (q (w 0x34c46c280db0aea 0x57c01f87450aaa 0x8e404985950b52 0x225c3f6454b8b5a) (w 0x17042ba860d823e 0xb3c16d8e2d09f2 0x152c0018e61058a 0x15542ca85ad080a)) (q (w 0x8e401f80930e8a 0x10162d885a902be 0x83c2ba8a450b7d 0x1d142aa854b14be) (w 0x10142d4815f007e 0x8e404985950b62 0x21bc38d454b8b5a 0x16fe1d387731052))) (q (q (w 0x1d740de88091769 0xd2c2df82c7086e 0x17042ba83498692 0xb6c1088e2d09f2) (w 0x2e6c16282cf05b2 0x16c42d6854b1cc2 0x8e404987450aaa 0x101620285a902be)) (q (w 0xa842a5c1bd0875 0x7b422d824900ce 0xb1440b880b10c2 0x35bc2df887310ea) (w 0x16fe3b9871b076a 0x129c03382410a95 0x2024428845b0812 0x20bc416826910c6)))) (q (q (q (w 0x37c2df863b041a 0x13cc27f8575181a 0x1d141c3875f09f2 0x15d22a5c3b5074e) (w 0x44c42e80ad1d02 0x21c426488151042 0x152c2e08ad902c2 0x217a056c745070e)) (q (w 0x116a0b0c2c505b2 0x202443081bd00ce 0x92412681ed102a 0x7b41508ca083db) (w 0x1d740b08435087a 0x6f421e41ed858e 0x116c25380670482 0x228c450880b10c2))) (q (q (w 0x18ec38887770d46 0x6f20f6c1ed0c6a 0x216c404845b1bc2 0x10f4204884d10a6) (w 0x99413182cf086a 0x322460680df03da 0x13e427984ff0aea 0x7b63a283870ebe)) (q (w 0x2b40f685c10a79 0x24c2ca8569007e 0x10142d685b10b52 0x2b611c815f0aaa) (w 0xb6c71685c10c19 0x93c2ba82c5059e 0xc010801719e6 0x15a41c385b10b52))))) (q (q (q (q (w 0x57c20285950b5a 0x155411c8093007e 0x20b2056c0ad0e8a 0x10ec1da81ed87ee) (w 0x4d40de8bb51ad6 0x2864402887500ce 0x16c414b83850f86 0x13fc061803f070e)) (q (w 0x1d7c27c8575022a 0x63c2d485950ad2 0x57c04984050b5a 0x2b42aa87450472) (w 0xb3c16c83488483 0x5c127824b058a 0x30c64482410042 0x13e427984ff0aea))) (q (q (w 0x16542b487450ebe 0x15542d685b10b52 0x10140af80ad031e 0x2ba00bc2390126) (w 0x57c11c80170b56 0x25ac6a1823a815b 0x259c10382111a5e 0x130a0c7c86d1156)) (q (w 0x63c1c68569070e 0x17942d38d0d0fd6 0x2bc2dc85b7015a 0x25c0af80170036) (w 0xfc04987450aaa 0xcdc46a40178472 0x93401c85748037 0x2b66d083be812f)))) (q (q (q (w 0x2be6fb8b610491 0x92415182a10325 0xb8c587415f9732 0x364c03381c102be) (w 0x1c6c5c886011c4e 0x40400280db01b2 0x207440588390aea 0x21c426484b70fca)) (q (w 0x1a7c3b885950ebe 0x99c70a415f8d2a 0x201c189807f037e 0x1f945c887d7106a) (w 0x137c12687e30fce 0xf1402080390202 0x14042e0857501ae 0x1a7c0af84f909e6))) (q (q (w 0x213c201415f8d2a 0x20743fc882515b2 0xa64713881b1042 0x370c5cd87170c02) (w 0x4009801d1bfe 0x1dc434f815f0006 0x16543a28555146a 0x16a42d885ad0126)) (q (w 0x159c11c803f002e 0x70404a819282bf 0x2cc05d8192812b 0x2545518067049a) (w 0xefc133837f172a 0x1f84411884b1016 0x13e470d8d930ebe 0x1406b80d90aea))))))) (q (q (q (q (q (q (w 0x24c2ca87450aaa 0x184c30087170b5a 0x159c3ba861903ba 0x8e401f85a90b62) (w 0xe41264095802e 0x99c05b80410167 0x1fc1df81bf0aea 0x13cc28084ff0b82)) (q (w 0x20d4424880709f2 0x1fa43f2883b0fae 0x40469887e30fce 0x184c30c81dd012a) (w 0x15540af8775168e 0x16b404985950e8a 0xfc00b85a90b62 0x1bc204ac5670472))) (q (q (w 0x389a05bc24d093e 0x4c00e8dc30c02 0x17d2000c1010002 0x2bc41640bb8b1e) (w 0x1dc434f871b0622 0x302057c6010c2a 0x1c4c29580e102fe 0x1ddc03586c70556)) (q (w 0x834056824d155e 0x1804002826716c2 0x1d7471f8e34815b 0x184403f80ad0fe6) (w 0x364c30080af03ba 0x212c3ec88790aea 0x21b441d81130f9e 0x16543af88710992)))) (q (q (q (w 0x1dc458c40ad800a 0x57e20888d88183 0x101c1e083d5088d 0x235446c856d0f66) (w 0xe2c06086e911ca 0x17042ba810f01be 0x2b427c84f309fe 0x11642d680930e8a)) (q (w 0x155404a856908a6 0xfc2d485b111be 0x235a056c0170472 0x23640bfc8d516b2) (w 0xb4c7348638831f 0x46430885751bea 0x22ac43c821309be 0x21b441d88670f7a))) (q (q (w 0x1d142aa875f10e2 0x8e401f80930b6a 0x64e00b845308b2 0x3034109815f11a9) (w 0x64c27c85c10aea 0x16543b78745015a 0x114c22c85ad0126 0x16a42aa80950ad2)) (q (w 0x25600b8239007e 0x2b65d2806b0499 0x2ed427c820b012d 0x1f8c3f4883b0f82) (w 0x362a04bc1011a62 0x37dc056415f9552 0x1f3c4368bb50fe6 0x18447318d9310e2))))) (q (q (q (q (w 0x15d46c980af03ba 0x1654436875f0226 0x38cc46840ad800a 0x19f4313411391ae) (w 0x248c4928ca30d9e 0x44c48c8a2711fa 0x2ed4089c249040e 0x20a40358e868327)) (q (w 0x1f4408982c505b2 0x1ddc1d383b50326 0x116430486150e22 0x1e9c14e406b88a6) (w 0x10f40d4811391ca 0x1c6c3ae877302c2 0x261403581dd0c1e 0x237c08780df0182))) (q (q (w 0x13fc2e085751c12 0x1405684f909e6 0xfc3a285550ad6 0x8e42d680930b6a) (w 0x114c22c80950b52 0x398c5da406b802e 0x137c2ba86111bea 0x219c3de81190426)) (q (w 0x1d14438886d0ebe 0x37e71a8160815b 0xe9c3b988271051 0x183c30882c501be) (w 0xe426f8dbf049a 0x17042ba8c0d0082 0x114c03580ad09f2 0xfc3a2855508b2)))) (q (q (q (w 0x16542d480170b5a 0x1ae11c8093012a 0x18040578b910c25 0x10d415080be815f) (w 0x6241c840bf8492 0x19c05f8e41176a 0x186471387710eea 0x1f84438881d10da)) (q (w 0x165427c8d930992 0x91405b86c8817f 0x34bc37540b7847a 0x61c05b824d1692) (w 0x2ed41fd8ba50876 0x2e4451a83a70fe6 0x2bc6c980bf03ba 0x13e4436875f1156))) (q (q (w 0x35c06d80d90aea 0x2be2ca8745000a 0x63f2881d0001 0x47c00981670fe1) (w 0x10da05bc4df1a62 0xb645c881bd16ae 0x99c1d3824d146a 0x34c404b80410072)) (q (w 0x261405b801d03ba 0x13e427f85c10aea 0x2bc00088071d3e 0x1d142aa806b0ad2) (w 0x16a400b85ad007e 0x8e404980950b2a 0xff43af40018b62 0x7745c7406b8fe6)))))) (q (q (q (q (q (w 0x13e46c9845300d6 0x11cc2ba82090422 0x155400281151a5a 0x5c00085ad0e8a) (w 0x8e404985950b52 0x4d47508346812b 0x1ef4305869f0182 0x99c05a8d20815f)) (q (w 0x1ddc13f83bf00fe 0x211441987d50dd2 0x2bc30a87110f7a 0x13fc2e08575037e) (w 0x3a7c27c84f30a02 0x155426f87bd100e 0x42d680930e8a 0x25411c803f0b52))) (q (q (w 0x2be00b845308b2 0x8240df81631bb1 0x1fc27985010b82 0x1f544038e9f1052) (w 0x16a42d680930f7a 0x114c22c80950472 0x2bc307813503ba 0x15543a28001002e)) (q (w 0x1ac1ff875e80ff 0x83c2ba834d09f2 0x2bc0ee807f023a 0x42d687450aaa) (w 0x24c2ca85a9002e 0x22cc3af407f8472 0x8e4049874500d6 0x2f2057c0010b5a)))) (q (q (q (w 0x20c440480b5837e 0x2d417140b7905a 0x1ff43fb88351006 0xd2c05b839115fe) (w 0x13cc28085c10aea 0x2e6c10480af09f2 0x34c400980191bfe 0x1a7c34a87750e2e)) (q (w 0x186430b84df0ee2 0x16542d4803f0e8a 0x15a404a82390126 0x5c000855500fe) (w 0x15d471487e28033 0x6400e8a5f0202 0x165404a807f0ad2 0xfc04987450aaa))) (q (q (w 0x6600085ad0472 0x182c34f81350801 0x1ef4200407f8f7a 0x662d88018816b) (w 0x1d1430884df00fd 0xe9c1da80b480ff 0x137c30a87110eee 0xfdc15640b58e8a)) (q (w 0x2ed428084ff0412 0x1ef43e18e9f1052 0x15d427c80ac816f 0x183c09a80b7023a) (w 0x114c03f80b503ba 0x16b43a2855508b2 0x16a400c80170002 0x25411c80930b2a))))) (q (q (q (q (w 0x1fe409e882480ff 0xd2c21b81bd100a 0xb6405784f90aea 0x22d46ff8b9b058a) (w 0x185c26f87171a62 0x16a400c803f0e8a 0x16c411c80930b2a 0x155403f8569012a)) (q (w 0x5c34f87710002 0xc3404b40ad8eea 0x1a7c056801d1722 0x642d6803f0e8a) (w 0x16c411c80930b2a 0x155403f8569012a 0x25a000c0170002 0x28d45a383a7076a))) (q (q (w 0x25403f85690002 0x1d142aa85950b62 0x16b411c803f0126 0xb42000c019002e) (w 0x11fa00cc0010472 0x1600281151c3e 0x7746fa829b1059 0x84c2ba830d069a)) (q (w 0x474667820f09be 0x21b443380050f7a 0x1d142dc85b71b0e 0x1fe07a8568800b) (w 0x84c5bf8dc31c3d 0x5c3a286011602 0x1bac2f48ce4812b 0x1e7c16d86c31912)))) (q (q (q (w 0x1d8c3a9842311ca 0x16d446b88d11786 0x1b0c70140978e7e 0x108c5a8879f0f42) (w 0x246447e87530ec6 0xfc47385e5012e 0x16ec00c80010b6a 0x1204bc2390126)) (q (w 0x24c2aa845908a6 0x169c04b80170472 0x37fc5a58b46815b 0x186414083c2815f) (w 0x12a4239823d07e6 0x322405780050202 0x2b42b4838d1a5e 0x212c45088ab1ad6))) (q (q (w 0x169c686886d0fd6 0x2542d585e50bce 0x15542dc85b7012e 0x5c01f80930e8a) (w 0x1611c80190002 0x2f0204bc00111cd 0x1e8c3b1898f0ea6 0x235446f88e711ae)) (q (w 0x42da803f015b 0x2be11c8093000a 0xfdc1f982691119 0x297c45a83510b86) (w 0x78c0ee85690e2e 0x38445bb845716fe 0x5c01f87450aaa 0x2bc00280190002)))))))) (q (q (q (q (q (q (q (w 0x611c80930b2a 0x1e6c3a786c31ae1 0x4dc2b440b595f2 0x11cc10785af1c8a) (w 0x17041fc8a450002 0x2bc00c87450aaa 0x611c80930b2a 0x1d3c05a842515a9)) (q (w 0x238c46887a3131e 0x25400088df11aa 0x16d401f80970b2a 0x1411c80170126) (w 0x164698001815e 0x112c22383c71361 0x237c1e084170f56 0x5e4d088d911a2))) (q (q (w 0x7bc1e9871f162d 0x6618a8c3b0c06 0x6201fc76909a1 0xc1c667401986ea) (w 0x1d7c2798b2e8127 0x128a04ac6950b2a 0x32fa04bc4f909e6 0xf4c4bb40af8126)) (q (w 0x308a05ac44b089a 0x2d417282ef146e 0x11341778976816b 0x1ab430f40b7888e) (w 0x129a05ec68503e6 0x1ab4310406180c2 0x2b2a05fc68503e6 0x3932060c75313b6)))) (q (q (q (w 0x26c422540d98ede 0xf6c1e580db92ee 0x26c206fc7a5016e 0x3d622684470816) (w 0x4064fd84251895 0x2b5a08fc62f0315 0x345a09bc72d062e 0x1c7439e8d1d0dea)) (q (w 0x17ec3b187810aee 0x58638e89ae827b 0xe7c1b2819719b5 0x1d4c6c482710636) (w 0x59e5c388e282c7 0xcaa057c555015d 0xdc400241878e26 0x64e20e8a868313))) (q (q (w 0x10d20dfc67b18fd 0x7061958d6504ea 0x20b20f1c6310435 0xdaa105c3a3075a) (w 0x48c10f800f1472 0x108c4ca83650252 0x84e18a8753041b 0x331210dcce91179)) (q (w 0x1d3c68e8af90db6 0x185a11dc7a30ec6 0x332c0d3423d8c02 0x9c43a7841d0f36) (w 0x1094626424195aa 0x233c07e88d4848b 0x1d3c2128d3884c7 0xa6e361879a84ff))))) (q (q (q (q (w 0x1342120c2450481 0x5140a38271011e 0x1b641e8817902e6 0x22f2151c76304fe) (w 0xaae0d481cf15b6 0x1b3421b811f069d 0x20bc374830d07e6 0x1e1416682d70d26)) (q (w 0x233c73883e31606 0x1cfc4c688d911ae 0x16a42aa88e70ec6 0x1d142f385e50b56) (w 0x16e443688ab1a1a 0x262a08fc5a70b2a 0x23ea080c7a10202 0xd92109c90f0426))) (q (q (w 0x7bc4ed800f044a 0xf8c50789d91b02 0x233c39f8753062a 0x16ec0028213055b) (w 0x47c0c485ab0b52 0x1cd451e84d0823f 0x1a1c310861f08ba 0x2384349874103ee)) (q (w 0x71c08980950dd2 0x15ac46f88d111b6 0x13cc27780050b6a 0x16543af809709fe) (w 0x238a109c5670b5a 0x19ec2ff88db0cb6 0x7dc31086250d0e 0x1ba447086930e82)))) (q (q (q (w 0x23440e38113012a 0x84c2b4844f11be 0x1d7c27984ff119e 0x16d43a285550ad6) (w 0x84e2d680050b2a 0xb2c16a83a70fe5 0x22f41fc843b086e 0x6a40e881cf11b2)) (q (w 0xf543d580b6858f 0x1baa165c8d91342 0xa94167c4350eea 0x374418687f316b6) (w 0xb2c1fc88b5148a 0x46c46f82c70226 0x16d4000856b11ae 0x16542d685c1000a))) (q (q (w 0x84e4738213119e 0x84e10985b111cd 0x1e8c4728b290ef9 0x13fc46f88d10202) (w 0x39ac2d7875f09e6 0x1cfc3b185950b6a 0x318a163c11f0426 0x10da165c76f023e)) (q (w 0xfe40d582d18742 0xb2c46f88d91352 0x1cfc4c682c711ae 0x1862109c11f0426) (w 0x7dc0df42c78d2a 0x47c46f42cb8e82 0x1d4c10688d085a7 0x233c18a8189000a)))))) (q (q (q (q (q (w 0x57c0b1420d8b62 0xcdc38f81ef13b6 0x57e3a98315194a 0xf7c51c89db1809) (w 0x57e3a9831502be 0x236216ac8111d3d 0x364a171c2d303a2 0x2bb437587f30d8e)) (q (w 0x1dd41d388e5117a 0x95c16182f30872 0xfc44ed827303de 0xdc112804906ca) (w 0xde18a87530266 0x8941b4810f0aea 0x40c08282e3001e 0x1d142aa81cf02be))) (q (q (w 0x16d400285ad0b2a 0xb4c106817b0b82 0x84c18a81890ea6 0x620afc1a90ad6) (w 0x84c00288d90f56 0x26fa00cc5b505a6 0xb4e21089db1472 0x4cc51c80e702e5)) (q (w 0x37341b28225043e 0x4ce18a875305a6 0xdc171c1af1179 0x15d40f7825705e2) (w 0xd94087804913b6 0x414007822506d2 0x57c00c81330206 0x8340bd85c1119e)))) (q (q (q (w 0x16543a285550ad6 0x16b43a98189062a 0x6610985b1000a 0x84c00c83430159) (w 0x6646a85b5023e 0x2dc1e483d901b5 0xf4409e40378f56 0x11542b440ad8f46)) (q (w 0x36e1b98036816f 0x1aa08fc5a911bd 0x260c56283ff0776 0x9c2035c4c9015e) (w 0x1f72099c2e705e6 0x843de8473027e 0xc1c057832f0ad2 0x20043a285550126))) (q (q (w 0x23943618c44827b 0x101c593890e827f 0x4fc45e415f838a 0x108c0e1879f0f42) (w 0x234446c876316a2 0x17942da815f11ce 0x343409e88d70ea6 0x16ac2d38d870b72)) (q (w 0x4fe00c85950b76 0x1b0c15181671a85 0x1d8c3d0879f11ca 0x23444738b510846) (w 0x17942da80f1197e 0x343409e88d70ea6 0x16ac2d38d870b72 0x4fc00c85950b76))))) (q (q (q (q (w 0xcbc18484da827f 0x1bbc308860b059a 0x23644728d430dd2 0x1e7c3d287a10d86) (w 0x23443b18b510846 0x16d42aa856911ce 0x57e3a985b90b76 0x235c0af813f04c5)) (q (w 0x169c6c38d0d027a 0x16ec2dc85ab0bca 0x237c00c83210b2a 0xe8c669413f823e) (w 0x18043de830b065a 0x1fca0afc56908b2 0x10dc184827507f6 0x3f46c68331087a))) (q (q (w 0x15a20b3c1ab075e 0x170c26c8891197e 0x220a106c5950ebe 0x8346ef8889027a) (w 0x4f62aa80930b2a 0x23644cc81c7006d 0x4fc00088cf11a2 0x71c468420d800a)) (q (w 0x1cc6a880d28427 0x9c400784d1011e 0x50c0a38099013e 0x68c16188bd028a) (w 0x108c6fc82df034e 0x178c2da88d10226 0x20340f542a389de 0x235c10982a285cf)))) (q (q (q (w 0x834659810f119e 0x16542b5875f09f2 0x16b4002813f0bc6 0xa8e72b88e6841b) (w 0x36a106c13f041a 0x233c46b88d903a2 0x22f41fd8d5a81b7 0x73c5cb8437087a)) (q (w 0x32f447143118352 0x23842ba846908f6 0x159c40c8c1b0232 0x142ca87450aaa) (w 0x1ef208cc5ad11ae 0xc2c0108a7b0162 0x15a419683310e26 0xec418881130232))) (q (q (w 0x15542b585ad1d3e 0x178c2ca85b50e8a 0x83406d88cf0b82 0x2c600c813f000a) (w 0x1ac445e8adb11c9 0x2b42bb81a9039e 0x10844ed80f107a2 0x1e8c57c856907e2)) (q (w 0x2c470888e709b2 0x233c46b80db0ea6 0x16d42aa820d0b82 0x1409f85e30b2a) (w 0x16c4151813e8163 0x131446c41198162 0x17040b388d711ce 0x2c42d885af0232))))))) (q (q (q (q (q (q (w 0x2c600c85950b6a 0x359208cce251289 0x9e434a8ac501ee 0x1b0c37486ef0eea) (w 0xa742fd879b0a2e 0x23643d581d11ae6 0x178c000856b119e 0x2c418385550126)) (q (w 0x59e09f85b50032 0x16b42ca85c100d5 0x37e416b8d6480d7 0x44a04ac3b1012a) (w 0x16d42b588cf0426 0x13e42ba8115012a 0x16543af81670e8a 0x24c18385ad00d6))) (q (q (w 0x4fc2f180b10aaa 0x28d2035c0010032 0x78c38d40959722 0x2bc3dd88931036) (w 0x13642b480ff01ee 0xd4c2ba83ff07fa 0x170408d89831c22 0x43a2806b027a)) (q (w 0x24c09f85e30b2a 0x6405883070aaa 0x1c6c30781ea80d7 0x1f1c3db8893101a) (w 0xea40ae83b90fba 0x26cc19685690042 0xc1c03580fd0b62 0x155400c80b10126)))) (q (q (q (w 0x662ca80010e8a 0x1ae3a081f71b01 0x2c620f841904e1 0x235a09ec10f1529) (w 0x235c4738189055a 0x16a42d5800511aa 0xb941778162827f 0x36220aec413088a)) (q (w 0x1e940ae83db027a 0x235c47384130ec6 0x266447380df0ad6 0x1400088d90b52) (w 0x3fc1e2413d8032 0x12e40af899682c7 0x113c24d88db1b26 0x13c46868cbf13c2))) (q (q (w 0x16342f68d570a2e 0x15bc23485e30ad6 0x169c2d085550e8a 0x1aec59588da82bf) (w 0x3c471878512e2 0x89c1f282f1147a 0x1c9439c831d044a 0x1d8c4cf89931b12)) (q (w 0x23920b3c8d70846 0x1a1c34488e11646 0x78e2278079097e 0x8363a2845309ad) (w 0x94c19783051945 0x236c03c84bf03c6 0x113c6638431041a 0x22f40b3816313c2))))) (q (q (q (q (w 0x6cc2f581b913da 0x239c467815f0352 0x15ac2c6800511ae 0x11a42d5810f0bc6) (w 0x15543a2856f0086 0x4fc09e85a9152a 0x16a4596413d8032 0x26c43928a86827f)) (q (w 0x1e941ee84490f02 0x7142d488e70ec6 0x35cc2d588d1119e 0x236409f8a950236) (w 0x1b7c55c413f800a 0x9c426888db0bc2 0x13ac0a2814715e6 0x5e40b982930026))) (q (q (w 0x1e1407885671b0a 0x239c1f187630e7e 0x233c0e188d50b52 0x379443841678b56) (w 0x238c362863308b2 0x1a1c34086e911c2 0x1e425d84bf0a2e 0x2784227845111b6)) (q (w 0x33a434988bd02ce 0x1cfc73883e30f0a 0x169c47388cf0ec6 0x23542d085a90b56) (w 0x178c2b5858d000a 0x46c468811d022a 0x4fc2b78469152a 0x642aa8745027a)))) (q (q (q (w 0x9fc1e8817282cf 0x273426885db028e 0x238c46d868100f2 0x3434277897308d6) (w 0x16342aa80f1015e 0x1d8c23485e30ad6 0x236a0e2c5a911ce 0x2784218820d03c6)) (q (w 0x22f40e289b3158a 0x57c0d485eb0372 0x59c2d588cf0b52 0x474468856f08d2) (w 0x4f409f8a950236 0x15542b580050b1a 0x4f62f180190e8a 0x1e1a09fc9db1b11))) (q (q (w 0xc9438d415f8d62 0xcb468d87c70c1e 0x57a0b3c569065e 0x29402d415f8f42) (w 0x36c46f405b8442 0x1e7400c8a9481b7 0x23546128016838b 0x640008005038a)) (q (w 0x13ec7044017827a 0xd0416988ce838b 0x43c00288d70ea6 0x30c446741e3952a) (w 0xc541b48225041b 0x140f188d70ea6 0x78e2d88a95021e 0x235c09f898f11cd)))))) (q (q (q (q (q (w 0x1454a810f03c6 0x235409e801911be 0x23540c488d683c7 0x13c40e2418983c6) (w 0x71622c87bd1d3e 0x10f40f1c2df1179 0x9041d081a90392 0x1cfc2ea898f1352)) (q (w 0x239c08088e50f46 0x3c03884bc8203 0x5c435f814309c6 0x1a1c3108c7d0526) (w 0x68c2128a388443 0x90618c8143067e 0xcfc63e87370c3d 0x1c402d8a3902f2))) (q (q (w 0x16e0fb87410d0e 0x236c2fb85170951 0x904007805b0b1e 0xb1c470874103ee) (w 0x3614008801d0026 0x43c46a80f10ace 0x233c0e38e5b0ede 0x12f202dc5d50b62)) (q (w 0x83451e80711982 0x4431182210e6a 0xa5c343874103ee 0x399c0e288db11c2) (w 0x396c02d8569089e 0x168c46781c70226 0x15ac3b785b10b5a 0x47408a88d5000a)))) (q (q (q (w 0x2a5408d88d10baa 0x15bc234813d11be 0x642aa87450312 0x175408788d50202) (w 0x5c54a811b11a2 0x4f400c818911be 0x16e16189ca802f 0x1554235845100fd)) (q (w 0x8414b407f8b4a 0x47609e88de8203 0x11443bb8611052d 0x15a4389830b0042) (w 0x168c2aa832d0662 0xcbc0b381008313 0x79419541018ad2 0x149c62241c5875a))) (q (q (w 0x4f42d880da83cb 0xf6c0ae40db800a 0x239c3d5876301be 0x15ac46b813f11b2) (w 0x406d8999021e 0x4740028019152a 0x5144d8844881b7 0x1fc08040df94d2)) (q (w 0x37c46782630b62 0x15bc2ea81a3048a 0x45446883c11ae6 0x2a543d5810f0236) (w 0x36c183809311b2 0x4f400c87450aaa 0x1408e80170642 0x236c03c8c2a80ff))))) (q (q (q (q (w 0xb0c45e8e9f08d6 0x3a9421b8435035e 0x16c4467800504e6 0xec40c480ff0f7a) (w 0x1cdc74b40db82f6 0x238c11386811172 0x3a7c235847711b6 0x58c3de80db13b6)) (q (w 0x62446b80d701fe 0x11a408780050762 0xaac47240db8086 0x9cc0af82931d4a) (w 0x20b206fc7a30f0e 0xca41938ea50722 0x1bac30c82d7059a 0x239447085970b32))) (q (q (w 0x134c35786b50b66 0x1b0c2e985c909a2 0x37c4ed8c0f15f2 0x1e8c3c386930ace) (w 0x1f0c3de88890ea6 0x235c131816311ce 0x35c07e80ff197e 0x43c08e832101e2)) (q (w 0x1d142b780db0086 0x1fc00c8a950aaa 0x238a06bc13d002e 0x1b0c10382270c6e) (w 0x1d4c4ed8c0f06da 0x10d206fc717060a 0xc8c4168ea5059a 0x116430a87c30f7a)))) (q (q (q (w 0x57c35b88e511c2 0x1c5c18480df04e6 0x26a2080c7870d26 0x59c1d088e10e7a) (w 0x10da09fc8e7065a 0xcc401087bd1d4a 0x9cc46783af0356 0x396409f80df0202)) (q (w 0x235c47382a30f46 0x10c0878005023a 0x2a543a2856f01b6 0x35c2b4813d0032) (w 0x1600b807f0aaa 0x44c0f5869d1ce9 0xcac2b38e9f012a 0x4f4000856b0762))) (q (q (w 0x363446781c70baa 0x46c468811d060e 0x3fc3db880d0f7a 0x15543a2856f0086) (w 0x1fc54a8005022a 0x2b2000c019002e 0x447387a3048a 0x71c2ea810f01e2)) (q (w 0x4741838d8d119e 0x1fc54a811b11a2 0x600c8005002e 0x419683b1027d) (w 0x10c0028307022a 0x155403f8a950ade 0x47400b80190e8a 0x1618a8c9e8003))))))))) (q (q (q (q (q (q (q (q (w 0x5e1fb82cd0875 0x1a0464f87371171 0x1fe1138cb08033 0x33e434389b104c1) (w 0x27ec515409583ee 0x35e22a8d8e815b 0x9c206dc5390bf5 0x6206fc0b1144a)) (q (w 0x145c2f6401993aa 0x44e13b84b28203 0x3d453b82e514d1 0x47663e803481eb) (w 0x7cc521413d8c42 0x5163698646827f 0x9c20aec7ad1821 0x1146a6415f8d6e))) (q (q (w 0x59e13a86ea82c7 0x188c30f803119d9 0xcdc18b89ac8313 0x85431b42218676) (w 0x1a6c6cb42418d8e 0x94e3618d42848b 0x1baa14ecd3f1ab1 0xcfa151c6f109ea)) (q (w 0x1b7c3cf42ab87be 0xc4615e83d0855b 0x2b52189c1f908c5 0x74407a432397aa) (w 0x1b643a78d1c81eb 0x1aac22e8620868f 0xd2e20e81328693 0x1e7a1c2c4690add)))) (q (q (q (w 0x18821c3c1a71996 0x47434381f908be 0x2bd208ec1f908be 0x1ca4311438b8042) (w 0x13e40b1438d8e3a 0x15542ba897506a6 0xefe537800e82c7 0xf0628b82c30ddd)) (q (w 0xf162d685a30fe5 0x1a8a1e4c2a1166d 0x1074512440196f2 0x101620f836c8807) (w 0xda07ac37301e9 0x85c4fb403783a2 0x102629486ee880f 0xcbc14b80210ad1))) (q (q (w 0x102e0dc8ada852f 0x7aa208c68718ed 0x1066196832f075a 0x97220fc80f0f99) (w 0xfcc0f6425d8d02 0x10e61e889a883db 0x268a228c3a102f1 0x150c268446b8d6e)) (q (w 0x211a23dc53908ef 0x147c708447f84f6 0x237c21c82628937 0x12ce38b8634893f) (w 0x2be225bc77f12ed 0x12e63b187970a22 0x215a261c2b906c5 0x2b5226bc33119fa))))) (q (q (q (q (w 0x2be421289fb08d6 0x1366358897688d7 0x276a26dca8704e1 0x268a26fcce30d62) (w 0x1c02275cce309b2 0x30543678ce309b2 0x117c100862289b3 0x367436d838289eb)) (q (w 0x198c470877f12ee 0x1dbc47184d911ca 0x1c221c1c0010c9e 0x2f7422e84d10a6a) (w 0x97a27cc61d0eca 0x1cbc27c425f9362 0x1aa439e8a93179e 0x140636d8d9c89f3))) (q (q (w 0x238228fc6db0c8d 0x19c4472452b8cd6 0x7e40df453591a6 0x1e941c1453d88be) (w 0x152e15986e08707 0x236c47284f911c1 0x194c5be80010c9e 0xe0c3b780010cb2)) (q (w 0x2b0c4d889c089f3 0xf2c46988e511c2 0x1964330864f09f2 0x2df41c180010ca6) (w 0xe0c3b780010cb2 0xf2c32f80008797 0x25dc28043838706 0x13421e5cac307b6)))) (q (q (q (w 0x19644b144f98d5e 0xe0c46c450192ca 0x9c4516851e8707 0x1174502451f8e9e) (w 0x1c7c0a5859e8b1b 0x1b44629458f8e46 0x166668182708b2f 0xf441f286d7181d)) (q (w 0x16be32b8b648b4b 0x26422d9c7650f09 0x27cc25245b7883a 0x16e633b8c2e894b) (w 0x291a2dfc5370195 0x1f0c10545c18dc2 0x57e3b3815e8b87 0x1e1435b80b10b31))) (q (q (w 0x179635a877c8b33 0x342271c4e314a9 0x57c2bb45e7839e 0x17020afc3d10f02) (w 0x138c3be45c18972 0x9c435d857689c7 0x8b420245e987a2 0x8e6a88022880b)) (q (w 0x82a305c3071b19 0x1b6c53a460d859a 0x18463628db48c1f 0x11742a0808709d9) (w 0x76c195462d8d6a 0x10163ab84048c5f 0xe7c076859b0ac5 0x9322cdc31b141a)))))) (q (q (q (q (q (w 0x162c6a5463180c6 0x1a2e2eb8d2a8c73 0xc9234fc7551705 0xdc400243258ee6) (w 0xd263418348800b 0x34b2350c7a3174d 0x72470b46a38e9a 0x11ce3a684728d4b)) (q (w 0x2eda27ac74109e9 0x19f42cb46c98eae 0x179639e85e48b2f 0x2dea369c5df1751) (w 0x10fc61e46df84f2 0x1bb63308d98887f 0x369a38dc7531b15 0x1d2c6ca47498cda))) (q (q (w 0x30e3a580c28ebf 0x2d204ac3750129 0x1d2c12040b586ea 0x47603b811c8483) (w 0x169226cc7a909b1 0x1cf40af45a58f42 0x4de18a813682bf 0xb4a298c36f0a61)) (q (w 0x85469142d386e2 0x1dfe20b8baa8ec3 0x16623c3c1e11a31 0x1d2c65645998e7a) (w 0x10fe1b7843e8f3b 0x1dfa3b0c74b0ec1 0xf442cc477f8f52 0x1f3e2298d128b33)))) (q (q (q (w 0x15a20b1c74d02c5 0x272446747d188a6 0x175423547d38b56 0x9c2235c8df11a2) (w 0x16643978767027e 0x1c9c399836c8ecf 0x1f56201851e8e4f 0x1b54647834b0f35)) (q (w 0x2c455280de8697 0x178436c8ab88163 0x197632e82488faf 0x233a3eccdb10d99) (w 0x302c38d47db836e 0x1b6c33c836d0c9a 0x166c138860f045a 0x1f764ed87530c0a))) (q (q (w 0xab62f084250559 0x16fa3efc2b509f9 0x71c2fd40a18142 0x17041c984268b7f) (w 0x1aec26847e19afe 0xb5c166882e8fc7 0x1f9e18d87dc8fcb 0x244a3f4c26f0a3d)) (q (w 0x194c48b47eb9152 0x238a3f6cbc7122a 0x1fde46987f58cc2 0x1f723fcc52b11a5) (w 0x1cfc3b1860f13f6 0x1f763028cdf062a 0x1fee5dc89db19c5 0x22a43f586691229))))) (q (q (q (q (w 0x19a433a89148ffb 0x12ac27084629003 0x1f9e3f382709007 0x1f9c35b85b309a1) (w 0x183c3b1873d07a2 0x16d41c28cb48b67 0x19241038a448fcf 0x43278cb308d2)) (q (w 0x1c8466248078236 0x11a47368cb5056a 0x193c3a285550ade 0x1b3c67188010fd6) (w 0x1d8c3d08c570b6a 0x1fae64e80010fda 0x1fac3f6c5350001 0x4cc50d851e8fd7))) (q (q (w 0x1b3c3f38c569003 0x193c2aa87630f42 0x33123f3c7450002 0x16d42b7846917a2) (w 0x1c843d08ce318ae 0x15543f387290e5e 0x238a3f3c7450fd6 0x238400088098ca6)) (q (w 0x31e23f3c7e71017 0x32743f34325864a 0x202640488e08fcf 0x204e33486531299) (w 0x204c4a5865f12c5 0x140657285009027 0x205639787210f01 0x206600087e713a5)))) (q (q (q (w 0x206e47a866311f1 0x382a40ec31b0a3d 0x143411383430b66 0x16ec40e8cbd1abe) (w 0x18742b786b50b56 0x2784659844f021e 0x1cf43a285550ad6 0x43278605027e)) (q (w 0x20643f58cbd08d2 0x238c32c88e48b67 0x1f9c00085b3103b 0x183c3b345b391be) (w 0x11a42b785bb11a2 0x43278555197a 0x98c3a288190fd6 0x239446f865911c6))) (q (q (w 0x16ce3f380010b66 0x76446a89b311ad 0x1d9e4f0844f037e 0x134400785611479) (w 0x315429e84110b1a 0x19bc4bd88db11a2 0x1d9c472826311ae 0x1cf43f580010c9e)) (q (w 0x18141c187e70b66 0x238a2d9c8df1032 0x207400047678cb2 0x16ce3f385b3103f) (w 0x99613283a31ac9 0x76419883a11351 0x6fe4f0844f037e 0x1d9e3b387e711c9))))))) (q (q (q (q (q (q (w 0x1cf42d981bf0fd5 0x1fa424f41bf9032 0x16cc2f1873d037e 0x20643f58605027e) (w 0x207446a80010c9e 0xb2a0dfc7e70002 0x1fac40c81bf1bae 0x16ce0008767093f)) (q (w 0x23e428f826f1609 0x24d44bd85ab121a 0x329c46b47e992be 0x1fac0df882181e2) (w 0x64c46748239032 0x16ac28f877b0632 0x237c3e9800f11a2 0x1cf430f853d0822))) (q (q (w 0x1d3c403876303ee 0x2064302813f1046 0x432787eb037e 0x19bc46d83830b66) (w 0x329c302813f0fd2 0x1f9c0df881901e2 0x41c1864f0fd6 0x4fe3f3881f0b66)) (q (w 0x1d3c0b2896f08d5 0x1cf43b78c630f46 0xe0c41085e30642 0x20640df849f027e) (w 0x4fe00087670fd6 0x5964a786591299 0x22ba0c9c1e109ad 0x6fe729833103ce)))) (q (q (q (w 0x12e20f3cb511211 0xf2c4c343838826 0x11ae1d18bb48823 0x10ea24fc22d04e1) (w 0x32a26bc4370c1a 0x51e0a3819f1aa2 0x9c20cfc2691775 0x1b7c30a42698562)) (q (w 0x2040e381468563 0x6fe10581be828f 0xe961d283b31059 0xece1d483b91059) (w 0x2c0a29ec3af119d 0xcb22d9c3a10862 0x9d421e460d8612 0x134236fc3ad0662))) (q (q (w 0x16944e847678292 0x1aee35d82708ef7 0xa406547d3950e 0x149c03047e7805a) (w 0x156c2b94061837a 0x15ce04c80ca8ab7 0x1fa6270850709a1 0xecc07980f90f85)) (q (w 0x1fae39e85b88767 0xe0a403c30715e1 0x3e468d43838ea6 0x13ae1e584ea81f3) (w 0x64a40cc50b0925 0x25dc680419381e2 0x1094662481f87b6 0x172462b48218ec6))))) (q (q (q (q (w 0x59666181649047 0x276a1a3c5d3068d 0x2c043654827943a 0x9c2365c8a5021a) (w 0x8c465842ed85da 0x20d6154819e9057 0x10f421b82d703d9 0x1884302868e906f)) (q (w 0x1a4c0ec88398c4a 0x2a8c378824f089e 0x20ee24c82dd00ce 0x21b441b80170749) (w 0x23fc2628900874b 0xd2e344834a907f 0x20de436820b106d 0x15c6654862b0ae1))) (q (q (w 0x2106491865f1239 0x210e471865f11b5 0x1cae3d188210e55 0x3352410c12906d9) (w 0x73c6e243af875e 0x9961848264908b 0x1e12424cda11635 0x8c4410484d89ce)) (q (w 0xdc43ab8d9e9043 0x1434370484f844e 0x162415c864310a3 0x1e643cd87310e4e) (w 0x162c2bf46438ea6 0x286c13848538b9e 0x1da43b586c90c8a 0x1b3c60a8d9b0e5e)))) (q (q (q (w 0x214a42ac4130f52 0x215e3ac8a670e62 0x192242dc1cf0bf5 0x336242ec4890d02) (w 0x31a242fc1e10cda 0x1c8c2bf48658f66 0x21d61048dc690d3 0x359a43bc6931811)) (q (w 0x6e42f646738ce6 0x1a5433386ea90f3 0x191402c82328ccf 0x1e8c5f5487d8c8e) (w 0xe540b4815090ff 0x3a440c19701ce 0x32541c688838402 0x17442c084ab0962))) (q (q (w 0x4fc2a484e311ba 0xf9c0cb814d0bea 0x17e40e581c7029e 0x1d943c0877d0522) (w 0x36cc1608270829b 0x133c64a85810eaa 0x154437e86f511ba 0x65c0cd8199029a)) (q (w 0x4fc26684cf029e 0xa442fa85f90392 0x5363b2877d0f02 0x1d940a6872b0b3d) (w 0x65c2c188dc829b 0x53438e87230b3e 0x5362fc8765027e 0x2faa0a7c13f11b9)))))) (q (q (q (q (q (w 0x1524267814f0c72 0x3424a41978bea 0xe5444081510b02 0x66e63584948333) (w 0x6643c0871d1925 0x125436482708333 0x32542bf8c6b0262 0x15dc38e86b10df6)) (q (w 0x52c0b488150f02 0x17e4267855d13c6 0x1d940a4814d0bea 0x5342fc81d5029e) (w 0x5a62fa854f032e 0x6643aa8c010afd 0x15744f1866908a6 0x133c46d88dd11c2))) (q (q (w 0x4fc0a685f50a2e 0x7443b2815d032e 0x1af20aec5f902d2 0x15dc13681698e7a) (w 0x39c44081510f02 0x278c0cc8755192a 0x15440e7814f0aba 0x1334267819702ba)) (q (w 0x5342fc85f50eca 0x54602c836c829b 0x57635883db0aed 0x180a0cbc71d1b49) (w 0x114c5b941998b92 0x72e28687048393 0x75609f8c9711b9 0xe5623486c3152d)))) (q (q (q (w 0xf9e302849f0c99 0x1d542bf87350c99 0x12ae3a88d1c893f 0x21a2258c5c70299) (w 0x1d4442944e38e3a 0x1b642478cb48aa3 0x4bc093800e8b3f 0x1a7434a8d648bf3)) (q (w 0x3a4440c879a8c07 0x173c70246c98f4e 0x1d8c3c246fd8ea2 0x188c014825a8e57) (w 0x16427e481983f2 0xeec31748539d22 0xc7409380ee8c5f 0x449d40ef8abe))) (q (q (w 0x20ee293883a90d3 0x220641788a30d4d 0x76438988770c41 0x21de1d88331065a) (w 0x1342442c3b10655 0x22262ee88878bae 0x7742d782790491 0x222e1d884348b5f)) (q (w 0x10da3f5c6a90fd5 0x173c255488d8366 0x2ffc23684a28957 0x224635a8624911f) (w 0x224e3b187a11525 0xc1c07b80ff1bd9 0xb8641982e0912b 0x1d44287851319e1))))) (q (q (q (q (w 0x3dc6f84833834e 0x85c23a863a912f 0x12542c448998e96 0x22962828494913f) (w 0x11f2455c1310b11 0x2fdc31a48ad9762 0x4b465148b18c6e 0x1a542298a349167)) (q (w 0x21763aa885c9173 0xe8438a89df0c25 0x11443bb48eb8fa2 0x2c247ec69318fa) (w 0x19c400040b1825a 0x18641948a349227 0x31aa48ac4530fa2 0x200465a49178b8e))) (q (q (w 0x19fc39787690ed6 0x20063d38c570d9e 0xfb619983ed0c49 0x24661b8822504ad) (w 0x21320a6c7a30299 0x7aa426c7210e5e 0xcac48dc32d01fe 0x279248fc3a30612)) (q (w 0x15ca490cd8d01fa 0x6bc21e406f80de 0x33ac110457385b2 0x8441aa42218676) (w 0x34c28480c89247 0xba61748a688a13 0x222a32ec2db0cb9 0x1c4c53d492585b6)))) (q (q (q (w 0xd9e50a8366924f 0x144628685110b01 0x9e614082790879 0x1fa49dc605116d) (w 0xdcc113825f0636 0x252e1d5887480ff 0x5e24b2c3071109 0x3ea0b8c17107d2)) (q (w 0xc4e39e87eb0626 0xe3a1f4c51b0935 0x32121c7c569089e 0x6bc63243d787ae) (w 0x1fae3d38b708937 0x25be35586850e11 0x2aa045c4cd0115 0x29843cb42bf857e))) (q (q (w 0x6760ce85fc92e3 0x2fbc0958125001d 0x25ce3288b72824b 0x152e3cb854b0889) (w 0x21d24baca690891 0x177c3bf497b861a 0x29dc1748a848eff 0x260e29f8c1885d3)) (q (w 0x12524c3c6ab01f5 0x16224c4cc07190e 0xafa4c5c12d0eb2 0x214c24942bf8a26) (w 0x1ea462b45139d22 0x14144bc870c931b 0xfe46e5470d8a0e 0x26465af8bfc931f)))))))) (q (q (q (q (q (q (w 0x12e2458c6c31161 0x1e9425bc751096e 0x1ce41af85888973 0x21fe2e7887e86bf) (w 0x31d24cbc751169d 0x265a4cfc54d0d12 0x2c24d4c6d50bba 0x19ec6c140b18386)) (q (w 0x1ea438449ad8c0a 0x26e63a88bc8935f 0x1d6418e812706d1 0x26fe13d861886d3) (w 0x2fa24e0c2770875 0x1ea45c049c38ed2 0x331415e89f0939b 0x300a4eac7630f32))) (q (q (w 0xe6413445198a32 0x27d633281e493b3 0xb601684e908c5 0x114c34a87c90fa1) (w 0x1e543b5813289d3 0xa1c13447c98e0e 0x157c09842698726 0x1d442e7857f1542)) (q (w 0x2884389862e93ef 0x1be2a0806e93ff 0x189c3258c0b06d9 0x28163ab867f044e) (w 0x234c33a883b11c9 0x1d5c2468ba2941f 0x28664ed859a942b 0x8b453a82bd06d9)))) (q (q (q (w 0xe4c50c4a1b8eae 0xc54302875706da 0x157c398826d0e82 0xd5c19d4a1981d6) (w 0x1342510c3150726 0x139c23186bf0b2e 0xf3c19986230c3e 0x18143ab859b1562)) (q (w 0x1cc4136800b0e82 0x3ae2b080eb0abe 0x3940758a211431 0x287c39d40eb8e82) (w 0x1d5c302831501d6 0x3ae136826f0e82 0x62439d8c55007d 0x139c148833f01ca))) (q (q (w 0x9c40fe86230c3e 0xc543028757045a 0x1cea136c0eb0e82 0x38c072836d0f1e) (w 0x9b43238741062a 0xcfa072c7570c0a 0x1d040fe861f0522 0x9b4307827084db)) (q (w 0xc5430280eb01ca 0x9c42b1839681cb 0x62435684cf067e 0x80427a861f0926) (w 0x9c2075c7410012 0x9b419f86bf079e 0x188c30f818908c2 0x3c10084f501d6))))) (q (q (q (q (w 0x191c3228a750462 0x1d0418a86050eae 0x285423140eb81ca 0x27e430f82010066) (w 0x1cec2b184cd0d7e 0xc543028757143e 0x1b3c3ee80e50e82 0x2854007426f81d6)) (q (w 0x9b431180310312 0x1d0418a860503fa 0x9be137833381ca 0x15c00784f50925) (w 0x8b436e8a1b116e 0x39418a860504de 0x12445d140eb81d6 0x1b4435f426f8eae))) (q (q (w 0xcfc30f84d1079e 0x3c018803308c2 0x188a019c7410c0a 0x9c43b680331106) (w 0x1924322822d0666 0x3943a083150eae 0xce30280eb04de 0x8b40a287790d7d)) (q (w 0x1db42ae82710e76 0x624230833f09a2 0x3c10086230c3e 0x1d0418a87570666) (w 0x1224302826f01ca 0xce0758033091e 0x2392072c6b913b5 0x285a075c0330cee)))) (q (q (q (w 0x118444843338aba 0xe5e3a0820109a2 0x34921e7c5450bcd 0xccc1cb800f0abe) (w 0x1d0418a86050eae 0x129a249c48f0922 0x236c469852713e6 0xd6082803489eb)) (q (w 0x19e432784f51179 0x13d601984690cf6 0x326c4ed81fd0555 0x1d0418a81270206) (w 0x31406382c08207 0x28e44ed8ba102ae 0x41401a833f07be 0x40c007820108c2))) (q (q (w 0xc543ab84f5010e 0xcc320863d0e82 0x239a01ac4cd0922 0x832062c6930eee) (w 0x31447388d9076e 0x1d6c31283ed067e 0x3c39d820108c2 0xdb41b781270af6)) (q (w 0xc54302875706ca 0x124401986410e82 0x3160758493006a 0x31e46d8a0f1179) (w 0x1892072c0e50189 0x40e3a0820108c2 0xb0c0d4843b11b1 0x164419a82950bf6)))))) (q (q (q (q (w 0x328c0aa8bef01de 0x276c1f8831506b2 0x1894016880306d2 0x1e244ed879103fa) (w 0x3c2af873b0736 0x18143ab80e50206 0x190433c8741062a 0xd426684910066)) (q (w 0xa5201ac0c501d6 0x28dc0fe86b9011a 0x370421f8369077e 0x1d0418a836f081e) (w 0x19043ab80c5006a 0x1da439d40358066 0x18143ab84d10aba 0xd42478741062a))) (q (q (w 0x23600088dc806b 0xd601a80330c9e 0x1d040fe83e1067d 0x39655483e6818b) (w 0x2d3414583c7146e 0x1d0418a875706de 0x1dac45f40ef806a 0x5563ab88208207)) (q (w 0x55e3a081fd1991 0x234c47282db0dd5 0x28dc0fe8b168517 0x2aa4155c7411b82) (w 0x193418a836f1056 0xd430287570462 0x2ac455682aa8583 0x392155c36f0eae)))) (q (q (q (w 0xbc1e38a3707a6 0xb0415580e3001e 0xc543ab836f01de 0x1642072c0350e82) (w 0x23742af8a651a76 0x49c46e40ef8002 0x19e4327800101de 0x232077c0350066)) (q (w 0xc54553800f025e 0xb0609788dc8557 0x4b415f87e7018d 0xe8458381a9011a) (w 0x3c100833f0c4a 0x1bac28b86930582 0xd6c32686c31912 0xc5430287570556))) (w 0xb6c00080350cf2 0x3ac33b864f0e82 0x31e07780330cf6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(2,1040432131384615062),(3,220453289377796),(11,508942495712141344),(12,69822882502625414171771012),(13,846777896022474804),(17,68010120926460533521105029),(21,564557484216872355952596328596),(22,13423386765),(23,9002857885867424759941),(25,1044962122512392373),(26,1040457421360128181),(27,1013416031379857565),(31,16846012620),(41,1035941177416278159),(45,105015239254048),(48,47854500018062729147864713368164335623),(53,1031427681043259561),(55,61964864567030737729060999),(63,70126220802709739915255944),(69,61963351925008394980835461),(70,1753192),(73,391858251249393671),(74,8449514115399096279176),(75,468426593351049284),(80,62569327476838052316414088),(84,113260906021007),(86,76473560930496214459596964),(87,1842020080041762837),(88,67103315912816914783772817),(89,3837138962656239214599),(90,1153027619627016352),(91,45084875849733),(92,279796211351214582156813713412),(93,9445746397715602473160),(94,9003096601389706879145),(95,1085493417432424617),(96,1153054010657661100),(97,4058752127206894788649),(98,9335083925129450070164),(99,571997515905342190056957812777),(107,3320765254175459262470),(108,16980123700),(109,9445818456959444705440),(111,549700692219197856098387468438),(114,1040457420957474997),(117,1040457420286369904),(119,1040457420286369939),(122,9445746381770603176093),(124,454892702778236933),(125,9003096605238333579460),(128,114905475432480),(129,9261305980774220398758),(132,12080873621),(134,495452590638030889),(137,29140413980717),(140,7084108223439115304990),(142,76171182104311845520310405),(143,1835133),(146,8523395679932774604932),(153,132503634845865),(154,4612217497064990793783),(155,77380587507742246755000478),(156,117658348609669),(157,10773389486384832880644),(158,5111761501465224958596606862622853),(159,2072663),(162,74357830281905344559308966),(163,557121078272726585324201902213),(164,1126021967331434643),(166,1139534415682822360),(167,2072790),(168,74356280566225577106915463),(170,8523251546600273862791),(171,8449626711987857039533),(173,1126026915536707743),(174,1153060609002578093),(175,1153060608197116061),(176,1112492474403037332),(177,252566064807373066346919247876),(178,131956832010345),(179,4169459615997977010213),(180,9335156015163040694444),(184,623979814880775734392358338700),(190,36874451373274902995132439),(191,1085489568939425844),(195,67623992074276),(196,73753035317191153793925269),(197,4353872999243007352887),(199,1085489560282382388),(201,77380587178931090075590697),(203,1103486374659940518),(204,9445858989355889598647),(205,4990042282019735149658621567631559),(206,633893310382795284248010154135),(207,2324550991755692310558),(218,711654512695975969),(221,1153058959735447742),(223,122105234316143551899140102),(224,2028401911310838193864330094723078),(226,454899300049502253),(228,486445941273698377),(229,77380144848943670346965168),(234,139103321989303),(241,79172421034033),(242,4169459613796873543697),(243,77380587534780337327210526),(246,1819489987813892140),(253,828761848849604741),(258,69823878703367138647023751),(261,1819489987679658030),(262,99515802632220),(265,123705863938078),(268,17531416839961858464342022),(269,626473226744788021868365619265),(270,1139537714419056815),(272,40546159962453105763689113651246317716),(285,1139544861647315166),(286,468430992873914404),(288,4169432591651031146543),(290,37783101318059662709833774),(297,4847802938558483782921619941998668),(302,69822882502625414171885704),(303,70124818818631641123307656),(305,12080873493),(306,30225543832836829366861830),(308,12819341489),(310,70126147164347284642439316),(311,8560329705974398378119),(316,59927746158624),(319,1126026915335233695),(321,292187097019033137788999819302),(325,8855193820598371156033),(326,113260906135695),(329,1067448230181314708),(331,247612793492948019761465409542),(333,140752388079727),(334,2292169807571370176393482675994628),(337,508966138500735024),(339,562992835582803972),(342,1126035160665809055),(344,20605305822063862181305002000046735396),(351,131402243891334),(355,4612194982366663966756),(357,1040457421158785193),(359,37783101322570958046216240),(360,103908211408928),(361,7047480494406002516116),(362,19663921230),(368,119687788433222472697184272),(369,79169199546399),(371,14315123785353289572356),(372,77378373727311666556936337),(374,1085469776657350801),(392,1139542110183596189),(393,626470506366937860719337078953),(399,76473634987712128386293907),(401,9445840983753674293407),(402,123314787473691418827350069),(409,76473634987712128990503090),(411,846777897163456660),(414,8449437548707872800916),(416,9076653869361651949718),(418,2064481),(419,139103724904655),(420,1085493418036633764),(421,77380144785892725405065375),(422,34088551759894),(426,531454996156563478),(431,74357129229051205103542439),(432,105014636109975),(433,855785096552431766),(435,74356059178275094559817878),(437,6936804533563372576901),(449,1153060606720876727),(450,896281203341713490),(451,5071211539956281692137301686345878),(452,30829748429675369062522886),(453,270245117183557637),(454,1112516666678870180),(455,77380587593330973995343892),(458,4990067044145435728508737131765831),(459,76473007717344430653874309),(462,1153056759436763291),(466,279801652587471656091822325789),(471,292768064196567069),(473,2250741493063529701382),(480,941349636483694696),(482,562992838267486252),(484,2361467001749404704798),(485,139103724642493),(487,68009641311112967805321352),(488,139100905914525),(491,8855504620655411175605),(500,37480869804609210461790236),(501,1135012671898681500),(503,1153045214564843553),(512,33853944789819433645621292),(513,8191196629828961018006),(514,8523220018653901873302),(515,255033179546521786635035754500),(516,4169459613798484017169),(517,508960088569397265),(520,139104597369025),(524,722987208486467894123423760388),(527,2400521),(537,30240126869509),(540,1139544861244244125),(545,1139516820946346144),(552,720662261975318589),(562,125357748953253),(565,14905261979071758606377),(568,4169450606598088564777),(569,47832917008403),(571,1085491219885859022),(573,132506252427473),(575,37479061866046405432614940),(589,292768063391260689),(591,71939609662750368669941926),(594,60451604111439185205297193),(597,139104194666711),(598,8707894637619850805385),(600,9445872500154771898583),(601,4353927054535982366771),(603,9445872502353526644929),(604,1139536614236217537),(609,8818399452329718177942),(610,139103120662711),(612,224306412503116),(619,14905478154053499658272),(620,1139543212447031489),(621,619027450555899340452879655069),(623,1139543212782575799),(625,1103503968993730758),(628,4612194982366664007700),(629,9445872510601608880321),(635,436900846203305999),(636,1139543212782469326),(638,132506655170726),(640,131956832239721),(644,7637744768020833730696),(648,1076479072627450006),(649,8892371100950370828488),(652,436892599463444511),(655,8560329705972452130985),(656,1837530776884428881),(661,15301681193),(663,9335079444064575684662),(664,77379738826905519119466656),(666,16107503721),(670,85766269542453),(677,42540367076657264214541907287900389560),(680,1013428127752855750),(683,373841655125557252),(685,531476438915145747),(694,106115288703030),(696,3874280177923510427670),(697,292766963879632913),(699,140754468831420),(704,999917878962077846),(707,1035932930072174726),(710,76473561146694288360972489),(711,1103503969194827933),(715,9076883578784056991945),(716,76473782494087081736003741),(719,1044962122311327951),(722,1139543209560957085),(727,3837386693621563334694),(729,5132068673492159736467488227434529),(731,12819202207),(732,9003096605238333579428),(735,9445746397715199418525),(736,77380587615855029379383470),(737,19647295310230786880356356),(738,3505286745255513260062),(744,1013428127148531847),(748,1139531116677685405),(754,1153060609606852813),(756,9445872489157440684189),(764,118209782145156),(769,2535581007850779731441294495596550),(773,35737819324445),(774,32989308690452),(775,1044962122512392367),(776,34156250045217882449068076),(784,1062977070777794724),(787,1071984270166614182),(790,9335083938325132976273),(791,562979093835259945),(792,3837251556495415623687),(796,1040455223679312073),(801,77380107892408975294390422),(805,1071984270166769830),(813,4353940564784773193801),(814,4169428067156857503780),(819,4612194985665198686249),(825,4169459609948582707241),(837,120410953269398),(838,1049465172316979241),(847,1071983720276877513),(848,1139545961830031567),(849,47832447107091),(850,132506251944081),(861,1139541011611467950),(868,4888650043762668118140310682845318),(869,118478862856832460708495401),(873,1139543211305771167),(879,292763115857379348),(886,463901001410486280),(894,139103322169534),(902,9445732883618252595407),(903,1126030763625996447),(909,1126030763625996460),(915,1130507972356915350),(917,139104597409980),(932,463926291855745065),(943,463904850171043881),(944,468430989786751023),(947,9224371949235441213587),(957,9445872508949925126301),(959,9076883569985748983965),(961,35667149065308140458000406),(963,463926290647785513),(973,140753462083774),(974,2089249138005804045390101610545156),(987,213856219611140),(988,927853684095951003),(989,216055242866692),(990,218254266122244),(991,9445602263833211363488),(992,213858904293420),(993,222652312633348),(994,3318039),(995,224851335888900),(996,633899657944423628240162783401),(999,9445872431975251746857),(1000,55530840727572),(1001,42041906555944420478323907749364359325),(1002,38552297673997003336499990401490591894),(1003,8523328117690885988497),(1004,4095636594410358423596),(1005,85768417058849),(1007,1085494519158792367),(1008,348491185552474727788463116577266635882652),(1009,1139541012484047021),(1010,1842034374364053553),(1012,131406270963909),(1013,8892375605650248040624),(1014,16107503703),(1015,3252503),(1017,3320765255823988736044),(1018,15435898921),(1019,15436415081),(1020,15302197353),(1021,1139543212379529397),(1022,125357748715625),(1023,3318043),(1024,1085494518890610857),(1025,114912321380484),(1027,454896551404675113),(1028,15436906601),(1029,15436906583),(1031,3219749),(1032,3252517),(1033,126459139653737),(1034,140754468757692),(1035,3350821),(1036,604184865318429918686031954053),(1037,1080989265364328476),(1038,16108011625),(1039,1139545961829769405),(1041,9445858998152788189403),(1042,216057927548972),(1043,77380144857964063808282807),(1044,217707194990636),(1046,222105241501740),(1047,224854020571180),(1048,33852284393686771224117264),(1049,67103316020913201512439958),(1050,4095460943029506244638),(1051,2292135137996567806704209902288928),(1052,604187283428337088971148689572),(1053,4949502223727066353885304951480337),(1054,216060075294796),(1055,9335052387280023371806),(1056,1035937877538447412),(1057,15436677225),(1058,8302034751047320445073),(1059,37479061866046405432672284),(1060,2515276312909971273525938507595804),(1061,3350845),(1062,1139535514053419196),(1063,1040435979809628329),(1064,1080995317645107374),(1065,132506655170695),(1066,9076883579334148235447),(1067,8302003217603390611639),(1069,9445746397715199402129),(1070,8523413693780588830886),(1071,454917443333562409),(1072,3318085),(1074,8892344075503913148573),(1075,3252551),(1076,117660629925952),(1078,222657145061452),(1079,218259904036963),(1080,217709342736460),(1081,224307217989731),(1082,17531453724441157293981700),(1083,70126147029208501911461908),(1084,436900846270685201),(1086,609138438975003871658447847592),(1087,9335133491666540486862),(1088,37480722248663321169739820),(1090,562985691106394148),(1091,122609976590540),(1092,14967038156),(1093,562985691710398512),(1094,436884902144081951),(1095,35667149065323535231688772),(1097,139104396026044),(1098,292179843464115451662010851334),(1099,218256615055366),(1100,4058752127207096115207),(1102,3837377668281373466665),(1103,4990042282019698233650276585357446),(1106,1035942826683719814),(1107,1134992872366907445),(1108,125357748199465),(1109,4990022472863264961743147561533574),(1110,27204004132632391682940934),(1111,18135842856281024290144260),(1112,6612657301796372035301741402112072),(1113,968374537145335967),(1114,391848905400533023),(1116,4612194982366664007740),(1117,77380144857964065217847501),(1119,8523413684433733386406),(1120,901257829432703996034072281156),(1141,633901768509582997074341240852),(1150,623994324093485889499943641210),(1161,7584014377),(1162,37782916828106975059976245),(1163,74357239927539943622721671),(1164,55315034761450421757214855),(1165,722987208302000453386596843557),(1167,88255274473449086593105960),(1168,37387757854749),(1169,4353895502397200211990),(1170,4612194960923569856553),(1171,563012082606768179),(1181,8560329707622524969126),(1189,2535452245765937192140834678652932),(1202,562985691240636452),(1207,77380144817418472820965545),(1208,42540367076657262849410783290076692624),(1209,508966138433806404),(1210,77378373754329416970010781),(1211,12953575596),(1212,140753462083795),(1213,16624611785777595736539140),(1214,123710025089228),(1215,15101321420),(1216,531458844581601302),(1217,77380144830940816575373488),(1218,4353927054535982620742),(1219,9003096602489420095684),(1220,609136020754375712235035672776),(1221,8191322758108935544991),(1222,1126032413497737409),(1223,3800322043399268196374),(1224,35667149065323533620887559),(1225,828762947891486870),(1226,828762948696793238),(1227,1139543212849610967),(1228,101709120978984),(1229,8338387735762541396008),(1230,74357498236005668642955430),(1231,9445818464104860688529),(1232,101716972797992),(1233,1153060609204256956),(1234,8302034751047589240992),(1235,1013428127148458119),(1236,139104395911375),(1237,9334908288592877338778),(1238,1040457422433755271),(1239,8892393620597372362928),(1240,106115355779241),(1241,30240126828564),(1242,1139548161054310509),(1243,972895730300870806),(1244,1085489570416959660),(1245,7932928714643804070023),(1246,968384434159108228),(1247,3984965149812410785837),(1248,292768064733552672),(1249,77380329334410901586665678),(1250,855785096552530070),(1251,123710025187532),(1252,1153060609606459549),(1253,105007722922016),(1254,1085494518689046718),(1255,105015844151461),(1256,1153060609002676412),(1257,16107995241),(1258,1153060609338540254),(1259,8781695141206178586793),(1260,105015240130715),(1261,12819292332),(1262,125352715100269),(1263,140754468438125),(1264,5839028244),(1265,1139534415481462938),(1266,4563820564),(1267,8523301086745796616327),(1268,7932928714643804045462),(1269,1108016365116743870),(1270,86867928686625),(1271,201766424133708),(1272,1153060609338491102),(1273,109960826789897),(1274,4169459612147606102033),(1275,68010047315145517354434694),(1277,139100905971886),(1278,32989040255012),(1279,4612194960922965811241),(1280,37783101313563761207377956),(1281,9224371956382669463709),(1282,596759038545220537671904321705),(1283,9335097462319832735908),(1284,531458844581601318),(1285,62871706505693199774892168),(1286,75566866777478066511241399),(1288,3837377660034230853670),(1289,4169419059958408093734),(1290,8560329705973458854023),(1294,9445818464106941382829),(1295,16845750444),(1297,508960090515300369),(1300,1026930678417629238),(1301,9002857885867559002276),(1302,1040433780048076967),(1303,8449437548707872874653),(1304,35667370430758767011749926),(1305,1126035162746568767),(1306,4612172464368527114300),(1307,106115557138606),(1308,103915996954781),(1309,508962288599375942),(1310,120410617405597),(1311,73753035317191154129543332),(1312,37386952409108),(1314,391848905400434719),(1315,1153060609338491070),(1316,62870636653085369849487502),(1317,7084252354570109820981),(1318,32988906012701),(1319,4353724365611360108575),(1320,563017031214342189),(1321,8302003221451882365087),(1323,9445818464106941358256),(1325,9445602261634590703761),(1326,6936754982421794029713),(1329,9076811514592278274246),(1330,972895730301067411),(1331,1126023616330735799),(1332,106115557081245),(1334,77379554359465331444269213),(1336,846777897162416149),(1343,4169432575156343152648),(1345,8523251547150365376687),(1348,869295895434641574),(1349,12953575478),(1350,75566940564452161588019367),(1352,126457259827241),(1357,1022418282630906004),(1358,9445859000898815402159),(1359,77380144857962415681773744),(1360,1013428677844189334),(1364,9076874545743393079471),(1365,9445872480361213518005),(1370,56631627399206),(1371,131951059410985),(1373,1108018015457779889),(1374,6494006103054195196039),(1375,10470203527),(1376,1013428126611865759),(1378,32989040254996),(1379,1153056760510529715),(1380,9297978754048064987190),(1381,9445840983753674440876),(1382,9298194926832661831741),(1383,828762948696899734),(1384,9261364533069014925476),(1387,633901773749003314991627419806),(1389,508942496181780497),(1390,1026930676807311390),(1391,131956697792617),(1392,1026930678417924150),(1393,1135039062794535017),(1395,7379517371482253041727),(1396,391848905400557599),(1397,562985691240456221),(1398,508966136420106257),(1399,1085494519158726825),(1400,454896551270432809),(1401,4169432588350818648072),(1402,37387422310420),(1405,752158315597078564),(1406,106115355779217),(1409,626473226744986180251969781808),(1410,815247201609703581),(1411,508942496047636512),(1412,968373436358566035),(1416,1139543211305844895),(1417,1153060607257723039),(1418,1153060607727689918),(1421,37478951172067865758367772),(1422,139102650900639),(1423,3837386691973973729321),(1424,972895731106570441),(1427,1139545960554700990),(1430,8322023476),(1432,7932964725840985636894),(1433,7932996253789706584092),(1434,563012082741321801),(1436,9445602263833278414911),(1437,1126030763626258622),(1438,9445872498505235833004),(1439,73751559392992931148497044),(1440,37480832969667857997201452),(1448,1153060607727427743),(1450,1139543211775811774),(1452,1085489568940482741),(1454,4353679326866038972454),(1457,1135039613288546406),(1459,35667149065323536439697440),(1461,1153060607257665695),(1462,1135029716073283614),(1463,860252403705200678),(1464,9445818460808339390640),(1470,141295566585920),(1474,1085494518957662409),(1476,1135012121739755550),(1477,1004420926617862174),(1480,37783285785506447387672613),(1481,4612154448318535540772),(1483,562985691508899871),(1485,468396903785209861),(1486,76171551048213166906933438),(1487,60480052568102),(1494,33853944789827131569438764),(1495,626470504595802700874704461969),(1497,619041958920279965994392551591),(1502,8892371097102147199126),(1503,1108016365452378302),(1505,1139543211775549621),(1506,9335151509360161947805),(1507,126459138875433),(1508,1108018014384038060),(1509,9445818460256838688944),(1510,1085494517548261569),(1515,1004420927825969182),(1516,1026943325016195102),(1517,968375087236792479),(1518,132504104681649),(1519,9261364504478491115668),(1520,138550679707702),(1521,981902929958609095),(1522,72845455265533976401526924),(1523,8560262142083443769477),(1524,77380476935390587122335950),(1526,8191327264457543311495),(1528,968375087236817055),(1529,53198639737299335484866695),(1530,3837359659931050475552),(1532,4706088535477877643381044008779910),(1533,463906499438460975),(1536,896273505820680260),(1537,436893149621911583),(1540,563017030878896181),(1544,1153060609606951141),(1545,4612194982366663966780),(1546,132506654875825),(1547,468429891483254792),(1550,1139545961628442814),(1551,508960090515644448),(1552,711647912471830561),(1553,9445602263833815384224),(1554,51682885427231),(1555,126457260343401),(1560,99516339626118),(1562,37480832969667857997201445),(1563,633901773675085733208218075309),(1564,4612194982366798454852),(1567,1035925232349929606),(1568,77380144848956865694474416),(1569,8449437547608159789189),(1571,4612194981816908029993),(1572,77380144799411771564171424),(1575,9445818456959444771017),(1576,1085491220153893009),(1578,1044962122311262409),(1579,1153058959735447774),(1580,8781695141208057897161),(1581,1153052361591742654),(1582,1153054010859184318),(1583,1139540463197888669),(1584,1153052361591603359),(1585,68176163799068),(1587,8818075149170713051206),(1588,9445746397715199697053),(1590,436884902143983647),(1591,436884901674221599),(1592,74357129229057803179778183),(1593,604184865318429934081275101316),(1596,4501537032622733451317),(1597,77380144857966262831538351),(1598,138554573168781),(1600,123709756686490),(1601,8781695141207319584934),(1603,9076798003793396162695),(1604,4169459613797343305769),(1605,72845344589573134576918664),(1606,1139543212245295261),(1607,9445818460806728720560),(1608,9445818460806795878576),(1610,9076798003793396162710),(1613,7932955736241568268438),(1614,16980517093),(1617,824256599485046934),(1621,8301958157414907936913),(1623,8449455565305607004329),(1624,8523251547150365376678),(1625,5839044630),(1628,1085495069048881318),(1630,1040457421293019305),(1631,224853684822022),(1632,123709689569481),(1637,131957436235919),(1638,633901169285962898889598427296),(1639,391858251249369095),(1643,562985691710218269),(1646,1085494519158989001),(1648,1153060607257468991),(1649,139104396042430),(1652,626473226744648405331644784657),(1655,9261373532570748764310),(1656,74357719556396108056346774),(1659,1085494518890610878),(1660,1031430430090764457),(1661,9076653871010986516646),(1662,140754467790909),(1663,131957302001805),(1666,139104194404535),(1668,1139543210634780829),(1669,454893802491289620),(1670,27381211214),(1674,72544293960492768682025108),(1675,633901773527669405504108732564),(1677,454892702778163205),(1678,1139545961628704990),(1680,531458295094239270),(1683,139104060186781),(1684,4169432590551519699012),(1688,1918587496001439842308),(1691,14315123789751604518916),(1693,1013428127752831126),(1694,9445818456959444689056),(1695,508963937866604583),(1698,688330328327469298499432202258),(1699,999917878961823879),(1700,999917878961578119),(1703,1013429776953213073),(1704,123709689569425),(1705,139103321907359),(1708,30829305680793252013326340),(1711,1071983720276615337),(1712,8892402627796626940069),(1714,247606143699950350403966746630),(1715,4169459613798484222000),(1718,99517815898244),(1722,999917878961954963),(1724,454892702778335252),(1725,72241029379841192283472006),(1734,35737685082141),(1741,1153058959534121150),(1742,1139541563112169662),(1745,1842007985816510510),(1749,8892402629997261234384),(1750,161082346160172),(1756,851242456342577193),(1757,68723436593188),(1758,14942326625993236824068),(1760,106115691372716),(1764,508942496182009897),(1766,9076653868811761819798),(1767,508942496182009901),(1768,563012080190865453),(1769,4169459613797343174701),(1770,508967238012370989),(1771,13221158932),(1777,222852783929048802568687697964),(1779,4353900032388126728239),(1781,292173496603584993958035865641),(1783,4169432579004164341805),(1788,508963938873499696),(1790,3837377657284981751813),(1795,569519520464782982939780833430),(1804,8892402623949275848863),(1806,563017030409134125),(1822,9445602264933595349041),(1829,4169450606598088564753),(1830,12953026612),(1831,3726535066004918345748),(1839,139104396026081),(1840,468400752277233669),(1841,68726725025851),(1850,508966138500735047),(1864,132506655170758),(1867,855784546461073558),(1870,1639378441399468076),(1871,26576134222),(1874,1783461190794838047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239c155c5b1119d 0x326c1168a390583 0xcfc1d0843507e2 0xcd616d8741062a) (w 0x92410389db06d9 0xc543ab81d903fa 0x2321b4c0330c9e 0x193c0638369066a)) (q (w 0x234c07582db0066 0x10d2063c0330cf6 0xfc416743358eea 0x8c4326836d0d86) (w 0x1d5c47385b1041a 0x181446982db062a 0x19ec07580350c9e 0x832075c0c70066))) (q (q (w 0x2374473812f0b62 0x193c06380eb0002 0x31e07288d90066 0x2b6116835b0159) (w 0x189435b89ab04e1 0x30c4018835902a6 0x1b744fd833f0672 0x8041cb80ad0c9a)) (q (w 0xccc097812d001e 0x1d0418a86050eae 0x31c0a780c7006a 0xc4093814e8063) (w 0x1e4c1b64031818e 0xe5c00782310c9a 0xc40a783330bba 0xc543a080c7006a)))) (q (q (q (w 0x2b607787570c0a 0x276c1cb81070189 0x1bf41a387a31392 0x1d8c05685810b22) (w 0xc40a7833301de 0xcc33c8035018e 0x18143ab83150e82 0x229c52589448063)) (q (w 0x6bc48340338656 0x1dac28f40359192 0x35b419d40ad8e5e 0x31619b87410402) (w 0x3142063c54f10b5 0x1e8c4ea40e5839e 0x319c3cf40eb8e7a 0xe0a077c75b0e22))) (q (q (w 0x17240a641538f4a 0xb3e39e858c829b 0x66219bc74d0ab5 0x157448b41998ed2) (w 0xdbe341898286d3 0x13aa1c1c5dd0e19 0x19a460b43978f4a 0xefe3a988548737)) (q (w 0x22a1f3c5e11065 0x1cbc081408b8016 0xfb632b85ae8207 0x1b22189c6a90625) (w 0x1d2c4c8440f90a6 0xfae3f083ea887f 0x236a249c2391075 0x207432f87b3153e))))) (q (q (q (q (w 0x28dc51682b911c6 0x96467c89b107a6 0x15243f542599362 0x24ac32f893289d7) (w 0x41e01b810689eb 0x8840b087210c91 0x279c12f83c7020e 0x254280848d0452)) (q (w 0x4327800f00e2 0x274c000410786ea 0x33e412c833882c3 0xc640b0874103ee) (w 0xdd4000864f020e 0x1dc04a89d2820f 0x42204ac001020e 0xf22083c095006e))) (q (q (w 0x11cc19b83bb031a 0x2b1408a80e10d46 0x18241838ccf052e 0x239c4e988d51332) (w 0x41c0008555027e 0x8e4214849901e2 0x4fc47340e1812a 0x1dcc47e8620820f)) (q (w 0x7444d98ac503b2 0x274c46788d511ae 0x15a422781070b62 0x384000864f027e) (w 0x56a084c555012a 0x46c63c88d10eb6 0x2bc183816310e6 0x207446a80f701fe)))) (q (q (q (w 0x196433185550e8a 0x42446b800111ca 0x2a22057c0950932 0x89c50a800f01d2) (w 0x20741b986050032 0x42600080af0c9e 0x74407a844102e5 0x3c07380e91962)) (q (w 0x81400c82271036 0x42457185010b62 0x25407080af06e6 0x370200cc001027e) (w 0x140412e807f03e2 0xdcc00c8077023a 0x4327813f015e 0x66000853501c2))) (q (q (w 0x43278dd710ed 0x31f4149817080ff 0x1fe03f88d8812b 0x328c21b818511a1) (w 0xc74087836d07e2 0x11a400785750ade 0x32f41138757142a 0x17543ea40af8c0a)) (q (w 0x35940e3810f04e6 0x24c18388d102c6 0xec405788d715d2 0x3dc07f811d11b2) (w 0x181403f80f104c6 0x432785550c52 0x1fb408382390932 0x1d1409f80190642)))))) (q (q (q (q (q (w 0x274c000881d0c12 0x22d4109407f8002 0x9b446783050526 0x278435f80f10b62) (w 0x187c227845d11ae 0x1d040fb82cb0062 0x236440e88d50c0a 0x41c09f80010c9e)) (q (w 0x58403f80190fda 0x200462a897c8033 0x193c00c86050692 0x94427e407f8002) (w 0x1524327807f0fd6 0x98a03fc0010032 0x11744c340938426 0x193c62a84d0815f))) (q (q (w 0x21f2070c6050002 0x3a63818647055e 0x1aac057871d0d9e 0x1524000864f01c2) (w 0x1fe03f86050032 0x134435586cf1b55 0x193c03f87570b2e 0x181400c85490002)) (q (w 0x1e9c3b4882280ff 0x3862e585be815f 0x1fe00c80af00fd 0x17242a488650555) (w 0x234407088ce81eb 0x29143158cb281c3 0x42d880e10236 0x238c00c87a70a92)))) (q (q (q (w 0x6403f80f511b2 0x38646b813f11ce 0x244207ac3ef0875 0xbcc07a89410cc2) (w 0x276c3568c410586 0x1da42e4879907e2 0x3843d387530332 0x642a480010c9e)) (q (w 0x276c67d40e180fe 0x23544b288d881eb 0x7dc0ec82fd11ae 0x1e9c00c41098692) (w 0xdbc64784d0822b 0x38400c80010c9e 0x6bc21d411d822a 0x1e6c1a583f111a2))) (q (q (w 0x236445e86d50ba6 0xbf417f810909a2 0x38400c811d0586 0x1fd44698115020e) (w 0x238a084c07f0002 0xd24268407f80fe 0x287462086d5050a 0x30408ac5490d5a)) (q (w 0x33ec099411d8c9e 0xd241b7825104aa 0x234c08e8753138e 0x64327811513b6) (w 0x1fc330810901c2 0x1fe00c87a70002 0x272c6cd40e19016 0x2b446c88d1035e))))) (q (q (q (q (w 0xb0c60a85d5117a 0x1fac400899f143a 0x193c2a486cf0f4e 0x1fe407080190002) (w 0x191a00cc07f0002 0x1d3c3978a1f055e 0x2bc23d8a1c80ff 0x2b63d3864f0d9e)) (q (w 0x8dc2c3835d0f31 0x1da42e4825b04c2 0x118c00484d10052 0x7cc38485390a86) (w 0x204c17986ad017e 0x193c13580ad184e 0x1ac42040ad8f4e 0x6bc21e83a10762))) (q (q (w 0xbf417f8941119a 0x242c2a1896f0586 0x309c409896b09a2 0x281420787fc81c3) (w 0x1ac48e41098d9e 0x6bc21e83a10762 0xbf417f8939118a 0x13442a1896f0586)) (q (w 0x38432f89511206 0x17240848c271026 0x3044ed85d50ba6 0x2b43d3813f0ad6) (w 0x15c2035c0010032 0x432f89030236 0x309448540e18032 0x6400084f501c2)))) (q (q (q (w 0x2b746128ae081c3 0x17542e980e10a26 0x400c856b0b6a 0x1f7c50f40e180d6) (w 0x200462b879b0ffa 0x1452084c7a70d9e 0x94463941158a72 0x46e37f87070d56)) (q (w 0x46c2a18c8109a1 0x1e5438e8729022a 0x2402c80510732 0xad411b8271143e) (w 0x1663d3879b12f2 0xc1c473888511b1 0x4560ec81f71082 0x118c3b48795071a))) (q (q (w 0x4fc29c854309a2 0x13d44098c270c9e 0x1e6c4bb806b0212 0x6405680e10f4e) (w 0x188a08dc0090002 0x1c743948463022a 0x46c37f87c90d56 0x309c327813f0012)) (q (w 0x1ac08484f51026 0x3843d3879b12ee 0x4560008019015a 0x1c1c15d82ff014d) (w 0xca053c5390a2a 0x3c3b38307027e 0x7640fb81f91082 0x6427a8813184e))))))) (q (q (q (q (q (q (w 0x276464040338002 0xcc31184631032 0x1da43ca871d0e52 0x125c45d80a709a2) (w 0x25dc2db8059022a 0x193c2b5879b12f2 0x4244098c270f4e 0x6403580ad01c2)) (q (w 0x197c47b40598002 0x2ba448740a791e2 0x251208ac13f0b62 0x405381150b62) (w 0xb40bb4115827e 0x320439a81890c46 0x46e1c983990b1e 0x26844738aeb11a1))) (q (q (w 0x29c08a8841195e 0x309c327813f0236 0x1ac27a88131522 0x38408486d509a2) (w 0x9c41c985b712ee 0x6405680590dae 0x42c0bb40a78002 0x3408a80e50122)) (q (w 0x7dc0fc80331082 0x16dc1cc8393014e 0x13d44098c2712ee 0x1b5c50f827100d6) (w 0x38408480590daa 0xce0008019015a 0x64048c56b0175 0x7e4231861d0dea)))) (q (q (q (w 0x1644098c270c9e 0x2b2c394871d0212 0x6407080ad0066 0x2fe2053c7a70002) (w 0x118c01486f70012 0x1ca4053838d0c3e 0x193c0198acb0e3a 0x204c613806b0f4e)) (q (w 0x405680e10212 0xce02c86d70032 0xcc3d385430121 0xce472801901c2) (w 0xcc02cc66f11b5 0x31a2019c0010032 0x14e4268406b8f56 0x23c35984ec8123))) (q (q (w 0x34093889e814f 0x2d74124400d8eb2 0x19e422f86228177 0xe041bf835081c3) (w 0x181433c899c8213 0x21c037410b8eaa 0x7dc40180e880df 0x18143aa86450402)) (q (w 0x1d0433b80fb0b72 0x3ee2a78be481d3 0x9c208ac13f12ad 0x6bc21b40bd817a) (w 0xec421e411b8762 0x1cdc18d80bc823b 0xa84154863a817b 0x5860cd84e282b7))))) (q (q (q (q (w 0x2f8a0b1c6db143d 0x2e41244173934a 0x333418140b98496 0x112c223828712e2) (w 0xecc4d941778826 0x1ea45b8418d93fa 0x7c66608be68337 0x2f7a102c3f91119)) (q (w 0xc544f442138e3e 0x84427e896a8443 0x121c2604251840e 0x9661ed8c3684ab) (w 0x9763e884dd0aad 0xbb212fc49514c5 0x1c7c3ca426d85f2 0x5863918160850b))) (q (q (w 0x66205ec7250179 0x287c50641998f56 0x2a342c4428784e2 0xa5e3b187b48527) (w 0x212215dc02d0529 0x16442c042cb8c02 0x21c06742ed892a 0x5da18cc5410607)) (q (w 0xde3d5803705d2 0x25ba0bbc3f70f81 0x6bc56d42e98a86 0x133c4e1433787f2) (w 0x5ce0b98aa08693 0x2ea029c50f00a5 0x174c06d40bb8412 0x3f41de8ac481b7)))) (q (q (q (w 0xd7667189568697 0xbd61e982f50891 0xdbe3a787690f31 0x2eb21c0c6cf1c31) (w 0x25ea1c6c7f3059a 0x175c1a4430f861e 0x8de15a82368727 0x280a1d9c5d1001d)) (q (w 0xa8423f43bd8b96 0xf1e1a983510212 0x26041a982a1080d 0x32521e4c3070e8e) (w 0x3021edc7510bae 0x173c2fa44078b9e 0x103e2a487b30b16 0x103c00cc01911b9))) (q (q (w 0x1a0c620440f91ca 0x111e01989568883 0x236a225cb5911a9 0x44a9440f881e) (w 0x11fe2bd8c9a88e7 0x3022243c46109a1 0x17241b7448d8e26 0x137653688ec892f)) (q (w 0xda246c48d0659 0x4fc479403783a2 0x13d62108a8289c7 0x15a212cc41304b1) (w 0x2802287c85f0e2a 0x114c28745138d2a 0x145616d86668a1f 0xd1228fc5ad0fe5)))))) (q (q (q (q (q (w 0x1fa4260455b827e 0x49225fc4bf0c96 0x10444a41258bbe 0x13061838351069e) (w 0x1a5427485651229 0xc3c1a645618cca 0x1b6462d430f86a2 0x15be1838dea8ac7)) (q (w 0x3dc07f83bb1295 0x121624287d68ae3 0x15d604f84250349 0x15d40b780851609) (w 0x12402a84be82df 0xb1c1d08a70897f 0x199422988b909d2 0x161e1d183888af7))) (q (q (w 0x17ea1c4c3ab0711 0x674288458d8a8a 0x173c43f84ab0706 0x28d42b3832c833b) (w 0x1bc426a86108707 0x249c1c145118dd6 0x330412a43838d2a 0x84432e425589a2)) (q (w 0x5de1f981768b2f 0x1e021a4c7510691 0x23520b4c57702d2 0x173c5f443d587aa) (w 0x166e391871f1642 0x140a2d7c6511871 0xbc46a450388da 0x16e633e8c82805f)))) (q (q (q (w 0x59e34c81670c29 0x2924064804d1149 0x13aa2dfc053010a 0x33042fa44eb8cfa) (w 0x1b5c63d87968b97 0xc8e2ef83228bc3 0x179e26785d71311 0x38f22fac71f15a1)) (q (w 0x1ebc0ae46158352 0x302413a818682bb 0x61e1d68279087a 0x235213cc3df11a9) (w 0xce446a41ef83de 0x7ee0fd88d48673 0x23521a0c34111a9 0xf4c46a433b8676))) (q (q (w 0xcfe19f88d487a7 0x23521b5c36b11a9 0x1cfc46a4105820a 0x18963a088d487bf) (w 0x23521bac37511a9 0xdc446a41f583ea 0xc5618a88d486e3 0x235218bc31711a9)) (q (w 0x7dc46a43cd879a 0x7f60fe88d483ef 0xdea100c20111a9 0xc841bb437b8642) (w 0xf8e1f188d486ef 0x23521f0c3e111a9 0x28e446a462b9456 0x18f64fd88d48c77))))) (q (q (q (q (w 0x2352320caab11a9 0x2c2446a46519536 0x19765e188d48caf 0x2352331c6d311a9) (w 0xac46a4667967e 0x1a8e5f888d48057 0x2352364cc3111a9 0x310c46a46d1945e)) (q (w 0x1b7664688d48da7 0x235219ec33d11a9 0x15b446a46f59b9a 0x4de09b88d48adb) (w 0x98a298c53111a9 0x83446a42638642 0x1600288d4841b 0x235237bcb0511a9))) (q (q (w 0xb4c46a40b5816a 0xfae19083ea85a7 0x235237fc7fb11a9 0xc840b84703909e) (w 0xf5e1eb88d482e3 0x2352383c91911a9 0xc84049415782ae 0x31606288d48127)) (q (w 0x252018c03111a9 0x3a446a40958642 0x88611088d481d3 0x2352109c21311a9) (w 0x296c46a42f585ea 0x5be0b788d48643 0x346a2bdc57b11a9 0x2932386c45913ca)))) (q (q (q (w 0xb741274711860e 0x181407047138ce2 0xff41ff882c81c3 0x1c3e187f10242) (w 0x3fc1c58330800f 0x81c1ca86208717 0x1a4c37784a70e42 0x124c126844f03b2)) (q (w 0x29fc3898aed0a4e 0x126437182dd00ce 0x1882033c2390cde 0xe56355870909c2) (w 0x1d3c3cf82970f35 0x1cd45d9864a852f 0x167c36c89d70e5e 0x304a270c48f0bba))) (q (q (w 0x1c4e47088e513a6 0x12dc4d183eb0c79 0x95425d84670c36 0x173c4fb80091a92) (w 0x14cc265819d0962 0x166c21c887f0a1a 0xaf43d187510b16 0x1cea0cec6fd0956)) (q (w 0x1bda12ac76b062e 0x1c0a15ec63b14ba 0x2aa437043eb85a6 0xc5c1e6833e8873) (w 0xece32b83b2879b 0x73c15782b701a1 0x18e41a442af8c76 0x173c2fe8c491982)))))))) (q (q (q (q (q (q (q (w 0x12c632886228693 0x1a0424f83610f3d 0x1cc42c08c550db2 0x12243aa857f0e6a) (w 0x1e7c31f8be6893f 0x16046a38361001e 0x1d542bf855f0e62 0x15d431d43618912)) (q (w 0x36b409d416f82de 0x39209dc6950d3a 0x71c69e44bb8b92 0xd3c38b8b1e8997) (w 0x1da42eb87948a67 0x1d2c29945758ea2 0xa6c06145338422 0x96214dc53307e2))) (q (q (w 0x17bc2c442598f4a 0x45c1a945858b0a 0xbf4174420f841e 0x19b40328dfc85d3) (w 0x166e2298b9280cb 0x117435586830c39 0x17be42588a288bb 0xbae3d482eb0889)) (q (w 0x1c02173c17705cd 0x2822134ca4704d2 0x17f63a382a50552 0x186e33882c90dde) (w 0x1cbc3b4845d09a1 0x15e02b815088bb 0x54635681fd0c41 0x58230ec729177d)))) (q (q (q (w 0x1e9c62e41618e3a 0x194601e87c68c7f 0x332292c52510f1 0x9f437540cd8586) (w 0x1a0e1d682d70656 0x5e210cc0450431 0xd82380c081020a 0x18e42e7858b1982)) (q (w 0x1ca628d86e886c3 0xe3a39ac9c1086d 0xe3e07e8d8d0e32 0x13ce2798dd31bf1) (w 0x10650480411301 0x1abc4e885e107a1 0x148c1f4453f8a7e 0x25c292806887d3))) (q (q (w 0x225c3dd88710f9a 0x10c4377409781ee 0x97457a84fb17ea 0x25c33285230946) (w 0x25e34b86650b42 0x12ac37e83110aed 0xf404b43118f46 0x25e33285230946)) (q (w 0x26fa292c0ff0e19 0x12041cd45e18502 0x12a4278839a8903 0x1d441ef89d489e3) (w 0x5342e546978b9e 0x5362c585cf0f46 0x53a2e5c6750c61 0x317c1314631829a))))) (q (q (q (q (w 0x1494020869304ba 0x23841f8845312e6 0x12dc58a88e311ca 0x13bc3d883471352) (w 0x173431888db0e8e 0x23ac388425d829e 0x12de22988cf04c6 0xc4a2e6c63111b5)) (q (w 0x238c47088e505d2 0x19a432f86310f62 0x173433a88d30cde 0x1ec42e78b3c85d3) (w 0x17361318ac48627 0x1abc68485770742 0x514471470d8f62 0x9c40e4871d0f7e))) (q (q (w 0x1a4c40a87810df6 0x317c1ee88650296 0x304447084b703a2 0x171c4f1876502ba) (w 0x18c43d888db09a2 0x1c340a782e904ba 0xe841ee85cc828b 0x345407887d08b8f)) (q (w 0x12dc309871503a2 0x1ad42e6c8e108a6 0x5143d885770d26 0xba431885c711b6) (w 0x1a4c35b85cc8df7 0x13443b2857702d2 0x1ec446d85c70df6 0xba4318814504ba)))) (q (q (q (w 0x1141cd40d981b2 0xe8c43a403b8076 0x51618381c0808b 0x5a625684b514c9) (w 0xc543a982d306c9 0x97673183c48383 0x1b22174c3b10705 0xe6e1698005025e)) (q (w 0x1a442ff83570c8d 0x128424c86130af6 0xa9443d824d0a5a 0x13544f687d9107a) (w 0x11c4361843b0546 0x234c14582db0936 0x398c2d182e90736 0x1b8c4ed82730ea6))) (q (q (w 0x1a5466b88cf0c52 0x236421188d111c2 0x446e83f10826 0x16c452488ce8517) (w 0x11a402e84a70a2e 0x7cc4d6825b057e 0x89c33d8d5f197a 0x249416188d31336)) (q (w 0x6a40d788bd1116 0xd0c00088dd086e 0xec4302862911a2 0x23641f8828b0062) (w 0xa2e4ed84230826 0x18dc31a82cd0431 0x115c30885150dd6 0x1a542d78e630b46)))))) (q (q (q (q (q (w 0x1d0c1a188e10c02 0x162c422421991b2 0x237c46d85cf054b 0x20bc3f985210a36) (w 0x1ba416f82cd117a 0x16b41cdc6110dd6 0xcaa256ce630b46 0x196c22a871703d6)) (q (w 0x1a1c1d0827911b6 0x2144088621052a 0x234c45e882903e6 0xb0c16f82cd071a) (w 0x113c30486ef1912 0xe3613986110d26 0x237c36489a70d1d 0xcfc310837106b2))) (q (q (w 0x7f4368863b13da 0x222c21d83150c4a 0x446e88d90dc6 0x9cc14588e30432) (w 0x104c211842113b6 0x159c306435987e2 0x131c1e244b5874e 0xa5413c84b5071a)) (q (w 0x234c45e81f3010a 0xb6c16f82cd0dce 0x1a4c34d83590586 0x23643a1844f095a) (w 0x238c10c800111ba 0x104c4ed82730516 0x11e4259832a86b3 0x204407f889703d6)))) (q (q (q (w 0x11d423682a6871b 0x3dc15288db0946 0x237c2e7838b15ea 0x10dc16f89ed117a) (w 0x372223cc3b11116 0x1b441b888d30eea 0x1b9c19a44b388f2 0x446e88d90966)) (q (w 0x9cc14588e30432 0xfc4209842313b6 0x237446c84ad06b2 0x9cc14588e30002) (w 0x233a10cc41313b6 0x23641f8821919ae 0x86621188d10826 0x2174145c019023d))) (q (q (w 0x19bc302822711b6 0x8644e9881d0a6a 0x2e1414542198dc6 0x2bbc469867511b6) (w 0x13ac08f43358c0a 0x1fe4334813311b6 0x3a19ac33511c2 0x26ec130816982d2)) (q (w 0x1c40b4426188be 0x117c130835704b6 0x2fc35688db0516 0x197c05e813303e6) (w 0xcd447187f71012 0x276c20d84210c9e 0x2aa038c21911ca 0x2924069804701b6))))) (q (q (q (q (w 0x22f42a787a7010a 0x27b40d782c311be 0x233c21b84350352 0x5e2055c8d119ae) (w 0x29240698047041a 0x233c042854f039e 0x8344dd808c817b 0xc54467837105a6)) (q (w 0x19f42a68d60817f 0x9b405e811e8267 0xe84469849b117a 0xfc466b80ab017e) (w 0x106c210841311b2 0x1c44ed842311a2 0x2aa038c21911ca 0x86447280710762))) (q (q (w 0xfc4211842113b6 0x722038c41311b2 0x4c32840bd8caa 0x102205fc4a90946) (w 0x5a647288bd156e 0x7340e4c5ab119d 0x1d1c3a2899a84c3 0x27f417388d884db)) (q (w 0x9cc1d083d90716 0xcd63618d668517 0xd5e49780331259 0x392a1acc4890aa1) (w 0x7dc469449b8a4e 0xc5e18b839e83ef 0xe7e38f87330675 0x25dc1388a9d0889)))) (q (q (q (w 0x1eac05a8530895b 0x12ce32c8000816b 0x17742cf872f1319 0x15945c844c789a2) (w 0x149e082833e89ab 0x16e3cb805b14ad 0x1d8c3a885df0f29 0x14c61d884368a5b)) (q (w 0x14d647385b10419 0xc541b2821f0c75 0x1b4c405454d86e2 0x23740948123001e) (w 0x48e18a86a3132a 0x69c13580990469 0x23421185df0162 0x108c3a9831506da))) (q (q (w 0x4b404640b18fee 0x48c1b887f70162 0x6e44f688bd0fb6 0xcc46e40b18352) (w 0x237c094c12d0247 0x381c1b645af8162 0x175421185af0dea 0x237c3a981a9062a)) (q (w 0x353c15745af8162 0x76402e8667079e 0x239416d8249049a 0x1e6c38f87690f4e) (w 0x81c46984290e36 0x13442a28302855f 0x1fdc15785c90ba6 0x8d413582b9056e))))))) (q (q (q (q (q (q (w 0x1d4c18a836d187e 0xabe467820d00e2 0x25fc0ba859d0f3d 0x14ec2a286e109a2) (w 0x21455e80cb05f2 0x13420bac0510096 0xade31f854f1416 0xc041e78d4f01a1)) (q (w 0x9c418b814b056e 0x8ac31d8175143e 0x1c41b6804b00a2 0x10a43a98315055e) (w 0x4bc091404b919e 0x318c0d788bd0096 0x237c2d788d10356 0x2972028c1a90162))) (q (q (w 0x172438d414b84f2 0x14ec2a284d10ed2 0x5d606480cb0566 0x32c0ba854f0601) (w 0x49c09140c98192 0x3260648081001e 0x3c03e81270031 0x20e4470407d91be)) (q (w 0x3ec47286bf166a 0x236c3b7833f0c76 0x1e9c59a88e481f7 0x1c7c312879911c2) (w 0xa42e788db01f6 0x2040458075004e 0xc54064807d0272 0x276c46f88e30ea6)))) (q (q (q (w 0x28c26840278296 0x1c6c03ac769143e 0x1f609c808b0b9e 0x32ac03a897f0e35) (w 0xafc03e800f01ce 0x144106814b004e 0x237c21481a90096 0x6ac46780b118c6)) (q (w 0x16bc46881af117a 0x3c0738316804f 0x52c1b5839f04e2 0x7041a0854d043e) (w 0x233c3a9820d05a6 0x7bc383404b86e2 0x1b41b289db05e2 0x9c1b8804b044a))) (q (q (w 0x23440d581af117a 0x1d4c0d483150b5e 0x398c41a8514804f 0xb6c28981dd086a) (w 0x23944678695076e 0xd0c47089d311ce 0x17541c0817b0062 0x108c38188d31aa6)) (q (w 0x6ac468404b804e 0xaa03ac8cf00a3 0xc418a84f50c76 0x123c268402b87d6) (w 0x1b6c3cf87690206 0xac1ad87010c76 0x22f404580710296 0x6bc0078c63041a))))) (q (q (q (q (w 0x178c01387530352 0x14409781270b9e 0x2344094812300ea 0x27b446f402b8252) (w 0x203ec12d00a3 0x108c38188dd0ff2 0x1f4013803100a2 0x6cc474402b8056)) (q (w 0x1f6c46f407d836e 0x12e03a804b0147 0x50c007808902f1 0x68c06f863b0d92) (w 0x108c0aa84050baa 0x1c040074089862a 0x1942e58d308163 0x2c416d84e901aa))) (q (q (w 0x81c47087f911ca 0xcc46e836111b6 0xdb4118822d0c76 0xc418a875300e2) (w 0x178c0ac8c6311a6 0x23742e78cf7000a 0x6bc03888bd0066 0x178c04488d118c6)) (q (w 0x564013802b0352 0xaf445e40058096 0x56446f820d0372 0x55420280510352) (w 0x12c00280510846 0x16013802b062a 0x237a013cc210069 0x1eb44e8402b8372)))) (q (q (q (w 0x12e1fc88d6806b 0x368c3f985211805 0x247a032c1b3075a 0x1fcc40b8cbf037e) (w 0xf473a8d0d10da 0x16842d38af30946 0x1bc416b86e9053e 0x1a2446940b18a46)) (q (w 0x10dc19485688193 0x22840f686191182 0x169c5fa886d1682 0xc1c0e284530b42) (w 0xae01588bc81ab 0x260206fc72d06bd 0x70c03740fb8e8e 0x49e3a8839280df))) (q (q (w 0x179a06dc7a701b5 0x177424f41298ea2 0x50e2c583488273 0xbaa0aac74706a9) (w 0x157c0064175882a 0x68e1f28bae801b 0xc8a0d5c7a7080d 0x1d1c02041bf8ea2)) (q (w 0x70631284b08083 0x28220eec74b0f05 0x199445c422b8e8e 0x8c61d8848c845b) (w 0xa4a077c70b01dd 0x70c0b742938e9e 0xa7e0e182bc82df 0x13c2134c7a104d1)))))) (q (q (q (q (q (w 0x1e8c34b42af8cd2 0xaf617788d2856f 0x234a169c2f111a5 0x7bc46942eb85e6) (w 0xb9617288d283df 0x234a177c2fb11a5 0x1a1446942f185fa 0xbe633d88d285e7)) (q (w 0x234a17dc68711a5 0x1a0446942fd8cfe 0xc0e1b988d28603 0x234a18bc37511a5) (w 0x1e446942ff85fe 0x1ce03988d280f3 0x234a036c06d11a5 0xdc446941f583ea))) (q (q (w 0x87e10f88d28647 0x234a111c22311a5 0x89c46942298452 0x7ce0f988d2844f) (w 0x234a0fcc1f911a5 0x894469407780ee 0x95e12b88d2844b 0x8ca12dc25b11a5)) (q (w 0x8e411a42338472 0x80e11c8202846b 0x1a3a194c23906f1 0x8e41bd43418472) (w 0x8e611c83768693 0x188a1aac6e30925 0x19221adc62503ee 0x2b1c1b2435f844e)))) (q (q (q (w 0xad411943618ea6 0xd7e3ab835e86d7 0xdc617581f304b5 0x20c169807301a5) (w 0x193411982fc8107 0x315c367872f0c8a 0x109436d82968467 0x84c15686f686e7)) (q (w 0x1112082c10503f6 0x114444e4375862e 0x7aa1bbc66d08a6 0x1f04090880d0006) (w 0x82c1d183ad0f8a 0xd4410b832d065e 0xc1c3a5834f0982 0x7ae1d88ac48243))) (q (q (w 0x4f60fc845f0279 0x2a22197c7a10ef5 0x8d21bcc2270606 0x1b1439440998132) (w 0x34c02380ce86f7 0x1e6c0b18798808f 0xc2448d8dba819f 0x34e40788250756)) (q (w 0x2f120b1c3ad1b9d 0x1cf435a8a0703e6 0x7560ea88d68703 0x345a1c9c3f901f5) (w 0x291c22482b302be 0x2dbc59d415f87ba 0x30c58f86c30e2e 0x9a1cfc2110e96))))) (q (q (q (q (w 0x3f4727402785fe 0xeb608885c281fb 0xc6c1b1821f04e1 0x21c21e7cacf13b6) (w 0x7dc19e43e586f6 0xb961728270867b 0x7e010801f1365 0x3d2010c3ab0c19)) (q (w 0x13f44ae40f58ea6 0x2fca1f5c2070422 0x72a202c08500da 0x17c41841cb8a0a) (w 0x3cc43a8a110496 0x2ec1dc83a9031a 0x3e440381e11af2 0x1d4440f405f860e))) (q (q (w 0x3ce3a8877e8177 0x1c0ef8b9b1365 0xc1c108875f0c5e 0x8d207cc111022e) (w 0xbdc07a836700aa 0x11140ba82f117ba 0x1abc3be40f58826 0x27520bac3df0ec6)) (q (w 0x175c2ec8ad70b1e 0x2ec46c418d8ea2 0x9a42bb41df9126 0xbf42ba84d10d5e) (w 0x8d64d487510d9e 0x1a2a07ac30301e9 0x30d2125c3db095e 0x180405e823d111e)))) (q (q (q (w 0xcbc2d588ee86cf 0x8d41d08af08753 0xea4494830713a2 0x14ba11ac175127e) (w 0x25da1d4c9630ebe 0x15d426843b983de 0x8bc2488102880f 0x1b5c10f83608207)) (q (w 0xdd41dc801a845f 0x8445184361862e 0x11a44c288e086eb 0x235c07d810f0b12) (w 0x11ec27643b98e86 0x235a228c44f09a2 0x574189447b81b2 0x1c22246c8d90627))) (q (q (w 0x124e17986ad05d6 0x127e17981f70c41 0x1fa142c71d0509 0x1b3c3f5807f943a) (w 0x96012807a895f 0x28fa03dc1d30641 0x134436d827103e6 0xdbc3cd871f0ed6)) (q (w 0xbd2190c6050f32 0x11842fa42f583a6 0x13420ffc6b903fe 0x34f21b7c563092e) (w 0xdc4470446183a2 0x1b0c234804d130a 0x15d43458d7b0df2 0x1362e784bb10ca))))))))) (q (q (q (q (q (q (q (q (w 0xdc647086930179 0x125e31f803f0f31 0x34ea258c7510b9e 0x1b0c08784bb92f2) (w 0xa6c1ba834d08d2 0x25d2276c5cf0422 0x295c04844f183a2 0x2bc17e82f10336)) (q (w 0x15469d40918d9e 0x25e43a782330c9a 0x173c62b872f0d9e 0x150c35987048337) (w 0x66c24784d10467 0x4bc02b8d3a89eb 0x26bc34681ff001e 0x1cc439981ab0d66))) (q (q (w 0x1d4c2e78a67001a 0x104c31f84d10a86 0xda412f400d8332 0x26604f80988333) (w 0x1e6c24487330871 0x104c42b830314ce 0x135a04fc7510b9e 0x168460f886d0322)) (q (w 0x6460d985190b4e 0x21b42da8a3309ad 0x169c2d08519183e 0xb4c14a425f8366) (w 0x187a1b4c1f3010a 0x7ce39e86b703e6 0xe1a21cc1ef0c55 0x14163a985df0846)))) (q (q (q (w 0x94a289c74311c5 0x169c12f85190b42 0x236c47288d10a46 0x97e0b2825393da) (w 0x114c05e809715e5 0x59446d88e511c6 0x4446c825f0a2b 0x97e2fc812d11be)) (q (w 0x18243b1876f04a5 0x2384292851484a7 0x94e46c816504a6 0x15c176451591be) (w 0x1c3c2c087390a1a 0x1d4c2ef84230b06 0x1d4c2c887630a2a 0x1ed43b1876f04be))) (q (q (w 0x1ed40a788d70ea6 0x894097822080af 0xf8421c412f8646 0x3a110c3df0646) (w 0x894017833b01c6 0x276c1b2821f0c7a 0xc541ef8221079e 0x235c3a980570646)) (q (w 0x1c5c20c40578f6a 0x20a432d838d1022 0x1e02071c6110fe6 0x449642258c82) (w 0x1d4c5b5825284bf 0x108c096864284a7 0x94c1a242ed8bbe 0x94e46b805711be))))) (q (q (q (q (w 0x11cc1c6c14f0689 0x892129c16504a6 0x896191876307be 0xd121e7c7e50991) (w 0x235c12988df044a 0xe8c562405780ae 0x13cc30085671102 0x2d9c5fa86c506f6)) (q (w 0x1d1c60f8595106e 0x8961838bfb0b4e 0x168428c8da30991 0x2fec112890d040a) (w 0xe4a129c5a7060e 0x94c4b4890b0322 0x16841d180648323 0x240c21b8bfb0b4e))) (q (q (w 0x644573894d129e 0x6460b283070686 0x8ac09086331475 0x6cc218842d1ace) (w 0x94e1838bfb0a46 0x2fe07b8567017d 0x1f1c06b801515e5 0xf1c08b81110727)) (q (w 0x343405f8ac51366 0x1d1c2d085190b56 0x13221e3c523060e 0x169c05f8dd50d8a) (w 0x60c1fe83c90b42 0x2b1407b838b0a46 0x10e6362850287c3 0x6040c28cbf1a1a)))) (q (q (q (w 0x2b141f080fb0082 0x9dc6f743e18a46 0xff41ff884688e7 0x16841c98d0c8a07) (w 0xe4c05f8a408727 0x168421c8d0d01ae 0x1040c081850222 0xf84239850301f6)) (q (w 0x2fe29183c7035a 0x5ec10283b10321 0x6161f884c08303 0x220439583f305a1) (w 0x13cc22986e90d26 0x16542e28bf509fe 0x42d38c1f002e 0xf8c47441918a46))) (q (q (w 0x1a4c3cf872b0bbe 0x10bc6b386f10d86 0xf7c3b1875107e2 0x16da0d6c1b70a46) (w 0x6cc0c042d185a6 0x239411288e28303 0x10bc19a879e844b 0x94c56284c107e2)) (q (w 0x239c47288e30ec6 0x60411280510bbe 0x1d442b581650e8e 0xe3446c88db0b52) (w 0x30020c0c8df00ae 0x43c088858101ae 0x2c6c6908109042e 0x81428c88e305ae)))))) (q (q (q (q (q (w 0x16d400b874718de 0x148c2d58c1f0b2a 0x5840c888e6802f 0x164400b85c509de) (w 0x16d42d380010302 0x59402b8c1f0b2a 0x5e0b2800111ba 0x16041c385bf0b6d)) (q (w 0xcfa06bc5df0ea2 0x1b24007830503ea 0x195c087812b06a2 0xe1c16880d682c3) (w 0xf8c3a885df02c2 0x23743b183df035a 0x28c01581b311ce 0x1d1c00b81a900a2))) (q (q (w 0x402b81810b22 0x236c2d488e502ca 0x1cc065401791b2 0x1bbc00785170102) (w 0xe1c3618ccb0256 0x1d441f8842f0f3e 0x237a02bc5df0352 0x16841b34017802e)) (q (w 0x24cc64e89311452 0x1342040c76f0dc6 0x338409040d79916 0xc1c4b1890917f6) (w 0xfc4589807c8303 0x2b1436b84c107a2 0x1aa444983a104d2 0x1e840d9874705e6)))) (q (q (q (w 0xbfc06b407d8ea2 0x23dc466805d031a 0x169c2f583670952 0x1e843b781a90dc6) (w 0x6042d084531352 0x6cc0db81b90686 0x1d1c000807d0f42 0x20419788ce80bb)) (q (w 0xcbc478407d89a6 0x144c03e40819256 0x26a409484d10102 0x238203ec00111ba) (w 0x1dbc3718c9d01aa 0x1f446e88db00ba 0x42c880170b56 0x4a40ba84d080bb))) (q (q (w 0x17446e87a11352 0xd140008591002e 0x17600288d6802f 0x6fc2db86f31675) (w 0xd6c24f81510e5e 0x5a03ec2f30bbe 0xf2200bc8d91086 0xfcc0f682e71b7a)) (q (w 0x25941d88187086e 0xfe410b814481ab 0x237a06bc743149e 0x17944bf4017802e) (w 0x3ae3b187a301d6 0x12a4251803d00d1 0x1f3473184b50dce 0xb3416f80d301c6))))) (q (q (q (q (w 0x168c1c5811d030e 0x5162d683b10706 0x1d440a8c0eb11cd 0x12ac28385fa8303) (w 0x61e2e787a310fe 0x60447383710621 0x14f421b4181802e 0x1bf46a983f100ea)) (q (w 0x5c46b818111ce 0x1c8c4ea418191c6 0x12ac1f886c30772 0x54447387a30dfa) (w 0x5941a187510b9e 0x237400b818111c6 0x38a0a8c0170066 0xcb434e87171bce))) (q (q (w 0xec42d180210462 0xdec23a82a68303 0x3be528869d01de 0x994402847500c1) (w 0xec407180d307ea 0x1c5c23a860280c3 0x99c6f3815b0736 0x60407b80ef00c2)) (q (w 0x1d441d885a30b62 0x5ec0de40618b5a 0x12d440286e708f2 0xb3407180d31cc6) (w 0x184445816305be 0x235c0a285ad0432 0x168c1c585b111ca 0x1c4a069c7430762)))) (q (q (q (w 0xec4069860908a6 0x4841f8806081a7 0x23940a28b3501ae 0xc1c0f58bfb01ee) (w 0x1d0c1d8838b01a6 0x38c166888a80c3 0xcc42d6827d0302 0x23e4010823109d2)) (q (w 0xec42d185b104c6 0x178c2e780608043 0xe2c3a180210066 0x54447188dd0762) (w 0x860b280170066 0x2362030c77506f5 0x239a010c8db0042 0x53c47340d3856e))) (q (q (w 0x8400b80d301c7 0xc8c29a833c81df 0x4ac0d04145825e 0x18ec364816d014a) (w 0x17c40b58046814b 0x546093855d1902 0x344043809d09a1 0x66204ecd51008e)) (q (w 0x1b404e84cf02a2 0x10d445e81a90586 0x1d441fc8337086e 0x14c69d415191ca) (w 0x173c1c381a70e62 0x101445e40538ea2 0x16dc21a82c305be 0x71c095805307e2))))))) (q (q (q (q (q (q (w 0x2394364815111a2 0x21404d827082a3 0x6642f8804701a2 0x1b404e84cf024e) (w 0x1d9c45540478ea2 0x13343b4855d092a 0x17ea036c751099e 0x3c07380ed0b0a)) (q (w 0x12540458cab0a8a 0x5f41a8408b89a2 0x13bc1e2875d061a 0x1d84023806d0116) (w 0x10d445e81a90586 0xfe419b8dd1086e 0x1d442e7816502f6 0x235c471874311ca))) (q (q (w 0x10d414f81e2808f 0x51a036c3f1084a 0x378a045c16f00e6 0x10d434e82a90d8a) (w 0x26e16f849b03ca 0x173c095808b001d 0x1b4029408b8cae 0xf3402388d10116)) (q (w 0x18940fb81cf02a2 0x235c2d1809b117a 0x1dbc59a88e1028a 0x59447288e30b5a) (w 0x168c1cd40478556 0xe9c467877500db 0x16b402383b5076e 0x11e0b288e511c6)))) (q (q (q (w 0x5a045c12b00a5 0x23740778021008e 0x15a2010c0170066 0x8446c40478942) (w 0xebc467402191b6 0x1ac41f888d10622 0x6ac47386fd1aa6 0xc440c684f88137)) (q (w 0x182c47388cf0d42 0x843d3809b11ae 0x2760718751002e 0x1e9c073c6b10aed) (w 0x9c41cc89e281db 0xd407686d709a2 0xd637e84ab1352 0x2e42076c3a111ce))) (q (q (w 0x8f457a8565064e 0x124c2288c0911c2 0x150c359808f0eb6 0x18fc2588799099a) (w 0xec43d38071119e 0x6ac2d887510b9e 0x27401088e30e86 0x46c17040ef802e)) (q (w 0x1042608275112e 0x34f425883f1086a 0x238c5fd80d50352 0xc1c56289fd01ee) (w 0xe2c07788d70e8e 0xcc01087a70dc6 0x27400b85cf0762 0x27432f88e2813b))))) (q (q (q (q (w 0x5c01988dd11b6 0x35615b8936813b 0x354077c65d11cd 0x27406980168237) (w 0x1acc047829481a7 0x1e640f7876909a2 0x173c3d3863f1596 0xe74213408f8ea2)) (q (w 0x15742ba8c810dae 0x51e3a885cf0f4e 0xe5426885391921 0x5463d382f303ee) (w 0xbac35682bb00f9 0x834109407d83de 0x1d4403887990b62 0x173c3d38323025e))) (q (q (w 0x5c46b81ab03de 0x4be069809d0042 0x153c36086d50e09 0x34f445e815109a2) (w 0x6a40d782c3028e 0x23441f88437086a 0x173c3d381bf1596 0x2aa0adc3430ea2)) (q (w 0x2ae13588d107f2 0xe441a880dd1a89 0x3a7c1e287ef061a 0x2f43b0888f0ee2) (w 0x238421a84530c02 0x9e4047807d07e2 0xbac13987470066 0x56c15580ab02f6)))) (q (q (q (w 0xb8c21d40ab8ede 0x2f206ec2c305fe 0x5420adc8e10eea 0xfe406e808f028e) (w 0x6fa047c34311a2 0x233c0ad808f00fa 0x238c05583a1076e 0x27400b80210f4e)) (q (w 0xef2010c0d3025e 0x134203ec7690aba 0x8446d408f81b6 0x5c01988dd1086) (w 0x173c3d389d4802f 0x5c46c40218ea2 0x27615e8c22802f 0x11d408b821703b9))) (q (q (w 0x225c30183e48157 0xc1c2d18ac501ee 0x54c1ee854a81a7 0x36e20987a50ec6) (w 0x110c06d826103ad 0x234206ec17b11ce 0x374097c8e7163a 0x235c46f83030ea2)) (q (w 0x2fc47240dd802e 0x236c2148e4d11be 0x3744718165025e 0x23d206ec11f002e) (w 0x3d20a8c8fb03be 0x1d4447388d70176 0x342425b40bb8f52 0x26a40ef84d111c2)))))) (q (q (q (q (q (w 0x197c3d4842911ce 0x243c0ef890882a7 0x4a40a98e4c82b7 0x4a646d80bb11c6) (w 0x104c07a822f14d1 0x10a44cc88d7119e 0x238207ac5b10f52 0x4a20a2c8d7028a)) (q (w 0x5c06e85910b52 0x75447340dd91be 0x235c01b88ce8253 0x4a42d884291332) (w 0x27422641538ea2 0xc5c3d581d107aa 0x58e06c88e6813b 0x11243b582bd05c9))) (q (q (w 0x1841e2416b8f32 0x5ac1f88a09042a 0x34c1d083bb0756 0x23942d688e30156) (w 0x226406940618e8e 0x31840b586c30742 0x74403088d1082e 0x239447188cf0b5a)) (q (w 0xaaa030c34b0f56 0x54c0b18061013a 0x3743a885cf02ca 0x2ea030c8db002e) (w 0x5c030875101ea 0x81c026808e8157 0xfc407d8a09021e 0x233c0e8846109e2)))) (q (q (q (w 0x1eac47188e70696 0x173c4dc826b05e2 0x2b405587470626 0x37403085cf1372) (w 0x9412b404d802e 0x11141b08abf046e 0x2741e981ef00f6 0xbc43d583170896)) (q (w 0x1844dc804d002e 0x5e00b80dd0b9e 0x26ca012c6c31675 0x7c57980150026) (w 0x237442180008027 0x14fc2684017802e 0x1d8c3d089a9031a 0x1474601401f8ea2))) (q (q (w 0x1941e7843c809b 0x21b426b83fb07ea 0x1862d085a7009a 0x144468806591ca) (w 0x27616f840880f7 0x4b428281c3117a 0xfc459d86c311ae 0x70c28240ab8bbe)) (q (w 0x2b646b88bd025a 0x1d8c47280ab0816 0x1ed417688d68157 0x2ec05588ce8177) (w 0x237c46c85ab00f6 0x175c35880c080f7 0x1e844d484d10aee 0x239c055c32f0b4a))))) (q (q (q (q (w 0x233c2d480c191ae 0x1ee03d88df0b56 0x239c46787a1071d 0x207440485a90182) (w 0x1ee03d88df11b2 0x3432032c1b300c9 0xc1c20c860116ce 0x1684440839a81a7)) (q (w 0x20a440880d30a4a 0x2b1436f83a31b46 0x16a430588cf0e8e 0x34e2d3830717f6) (w 0x22f408781c3070d 0x1b0c341809d0792 0x13041f883f31676 0x1d442b580f701fe))) (q (q (w 0x238c47283070e8e 0x23442ef860b119e 0x18042ac8324813b 0x10b43e281211a8a) (w 0x2b14069820b1b46 0x2fec3b18065013a 0x15ac47288e3068a 0xd1204ec3070e8e)) (q (w 0xd0c069c8cf003e 0x207204ec09d0c16 0x274305834301a6 0x1ec46f801711b2) (w 0x117c078887680f7 0x3c17d8077027a 0xba45f68d7511c2 0x173c47288d711ce)))) (q (q (q (w 0x294a04ec14d0b16 0x2344049807d1982 0xec40f580f701ae 0x239446788e705d2) (w 0x274305814d11c6 0x14c41fc8092813b 0x313a049c1a903d6 0x173c04e80d38f4e)) (q (w 0x35e2e780d2813b 0x173c04e80d31039 0x1ee46c801700f6 0x2562030c1b300c1) (w 0x25aa04ec95f0ab6 0x3764ae81150b52 0x41c473889312a9 0x237a07ac3a10762))) (q (q (w 0x48603d80ff871a 0x4820a6c55918f1 0xda203dc07b0246 0x12c21b41218d6e) (w 0xae44448b3a8097 0x18b40908271056a 0x1d8c17d81f704b6 0x87c31e415380f2)) (q (w 0x276c2fc8365005e 0xc541918221159e 0x13420b1c3df0ea2 0x4842ec86f7055a) (w 0x1d8c3a883e30c5a 0x14dc2a087b88243 0x2cec66580d1034a 0x10dc21e83f10586)))))))) (q (q (q (q (q (q (w 0x58c46b40d18386 0x59608f88e700f6 0x175c09bc1370665 0x32740ba860709a2) (w 0x198c1ef89a90f42 0x122c638416b8ea2 0xce400d87390d92 0x18d4372861282db)) (q (w 0x1f1c23e860108b2 0x54c088811711c2 0x233c433837d0212 0xe9426488710fe6) (w 0x9dc16685a70742 0x168402688bd0586 0x126463781b30096 0x1d1c67483430002))) (q (q (w 0x2382025c3df0ec6 0x33a446888bd0242 0x4260e483df0ec6 0x155c2c480111379) (w 0x62c0b0843f0aa6 0x34442483f3061a 0x1b8c3a885a716ce 0x180412083df0ec6)) (q (w 0xf8c0ac85df0e8e 0x1f8a008c0790cae 0xb4c04282950142 0x5841c385b703de) (w 0x1e40e1801100ae 0x1d8c37187470ea2 0x195c1f185df07be 0x234445e81c90bb2)))) (q (q (q (w 0x33a400b804b0212 0x59403d83df0ec6 0x47c47188df11ce 0x239c0b588e48023) (w 0x1ec00888df0b52 0x12e22b8d288023 0x46046801111b1 0x15e00b81630339)) (q (w 0x11a436189eb0aa1 0xd941038ab5173e 0x238c18a832300e2 0x173c3a8814511ae) (w 0x1dc09e40a191ce 0x23442e883b30d92 0x1b8c15288bd066e 0x1d6c012407785f6))) (q (q (w 0x374470e816707e2 0x1a543008e6300da 0x233c03b88e10b5a 0x173c05088e30b62) (w 0x1b8c02b801711ce 0x1442012c07b0022 0x147a02bc5a30eea 0x2362036c5a30546)) (q (w 0x34c4724025804a 0x4401280170b9e 0x2074008c00111ba 0x1de08f88e6804b) (w 0x1ee03d802502d6 0x5c00880d71039 0x194c4aa407b80f6 0x1dc09f8115193a))))) (q (q (q (q (w 0x6403d8011004a 0x1342008c01700f6 0x1d8c25c81270bca 0x441a280198f4a) (w 0x219c458402591be 0x16842da887113e2 0x1ee0d88a23009a 0x17a426880790a11)) (q (w 0x25dc2068415010a 0x1e9417781cd0892 0x12c03d40a187ba 0x238446888bd0c02) (w 0x1e9458e81270142 0x1d442b5849911ca 0x238c1a287470a02 0x72446f404b91be))) (q (q (w 0x9446b804b00f7 0x207404680170022 0x25742598952804b 0x50c0e882c08097) (w 0xcc46e819d0143 0x4400b80250f56 0xc0c06d8344804b 0x4403d88df0ea6)) (q (w 0x120c04f40d1804a 0x5c06887ab10ae 0x207404680250022 0x5742eb8bc8804b) (w 0x27e3a88d0909a2 0x323c46f81c9068a 0x1ea400b80c905e2 0x103c07f8011004a)))) (q (q (q (w 0x9437180170932 0x25c05840118022 0x28a42928af3002f 0x24a449a892f1262) (w 0x146c24040259256 0x21ac3e58d3f00d2 0x4443e387b71ab2 0xfe419b803b01f6)) (q (w 0x12a201dc747149e 0x4c2918453002e 0x236447288df11c2 0xbe4012801791b6) (w 0x124415f40258c9e 0x25e14686470c92 0x161a058c38109a1 0x81414c80410e6a))) (q (q (w 0x293c0d983f918de 0x9fc05840c98e8e 0x2434058c5df0bb2 0x23e44b687630192) (w 0x18a44a1860b0b52 0x2c2064c6050b3e 0x239c46788d10ec6 0x23642d4860b00c2)) (q (w 0x18142cf88d70192 0x5a012c011004a 0x237c46b802515be 0x21a200bc8df071a) (w 0x9649c89430cde 0x1843b1859911a1 0x16a42d588cf11ce 0x2c617c860f11ca)))))) (q (q (q (q (q (w 0x2344234812d136d 0x238429180611476 0x2c446d859111ca 0x5c46c88df0022) (w 0xa1c39c847e8193 0x181439e81f313b6 0x89c17c893b0c1e 0x2c456f808c81a3)) (q (w 0x5c064802511be 0x1046b240178022 0x5c40bc82730516 0x76404a8621005a) (w 0x25941d880f101ee 0x3ac473809303d6 0x235c183860b119e 0xbe430480170e9e))) (q (q (w 0x17a426840258022 0xd1c10e807d083a 0x239c46887a30dfa 0xba4292803b119e) (w 0x236c46b88e10c16 0x2b7c2e780330c52 0x5c008802511ca 0x48c00b402591b2)) (q (w 0x17c40414025804a 0xc741438583001e 0x1d3c1b687250e72 0x9bc30785cf044e) (w 0x96a016c60505f2 0x7e403985f70782 0x73c01685f90af2 0x233c19081e5117a)))) (q (q (q (w 0x23942d880710cde 0x3442e788e711b6 0x191c36184e11276 0x1d3c302822705f2) (w 0xb600b80250022 0x1a4c2c983e90dd1 0x233c2f4831109a2 0x874490841b0d86)) (q (w 0x1e8c37e84ab068e 0x173c47088e708a6 0xec41c188e08077 0x2b7c46d88e50076) (w 0x5c0128011005a 0x5c01988dd11b2 0x235c1368352802f 0xccc3458305021e))) (q (q (w 0x1264167873d09a2 0x9646f85a911ce 0xc7c00781f901c1 0x7cc26882710aba) (w 0x181418082cf0e7a 0xb608582230452 0x42c62a82070049 0xc043a786290c0a)) (q (w 0x1e343e940258912 0x1c8439b88150f0a 0x1d8c3a786490c96 0x1f4c3c2403b87a2) (w 0x43c14987230e72 0x81c115815507e2 0x177c3b184d10076 0x86a01dc5d907a2))))) (q (q (q (w 0xec2cf84850e42 0x177c1b9860b119e 0x1941a288d10ec6 0x235c46f88e513a6) (w 0x9601284890602 0x22cc46f806511a1 0x94113835f0e6e 0x5c46c84890602)) (q (w 0xf4426d40258022 0x176c1b985b70e72 0x1842688905147a 0x23cc3b181f3059e) (w 0x27462a810711ce 0x4418086050b52 0x9400b88df0b56 0x9446e800113a6))) (q (w 0x12fc007402591b2 0xd6455081f10abe 0x1ce2c586390912 0x4400b830111ba) (w 0xbc0250066 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,852055),(2,100609676443681),(3,212944729368084356829397696516),(6,4888630234908134201198367970033705),(8,1884200),(9,34155991763769905492959237),(11,131954280669224),(12,9335133491666808922305),(13,846777896022474804),(15,76473450389653256993685661),(16,1139544862318403799),(17,68010120926460533521105029),(19,72846045570350429480747041),(21,123154966519841),(22,626472017339735923373008035880),(23,9002857885867223064628),(24,127008962437172),(25,1843287),(26,1139543211977138364),(27,74357793356871106209177757),(29,344404307621636482512663299096067583696949),(31,16846012620),(32,34088551882759),(34,1318507669546836966703999601491972),(35,369339704564416521),(37,1035951073959747680),(38,508960089508675615),(40,123155906043937),(41,4868347825304482530772769907662998),(43,309519165813135853631169757228),(44,13422698601),(45,5192915902912300627595436560490528),(46,35737752207393),(47,2393601663235494875751217205944349),(48,508960088569323551),(50,1080917241245376543),(51,9076829470707073490961),(53,1013431975909269661),(54,309519165960714308170534993964),(55,7564070381167729320071),(56,12819292285),(57,1044962122244219081),(58,86871888109601),(59,2064608),(60,110510650499112),(61,1835164),(62,1013430327111311517),(63,633901169101698146527235145905),(64,76473450344616702910054428),(68,571996306979428004234259513396),(69,4868347825304482530772769907662983),(70,1753192),(71,1085491219885818016),(72,9445818460258180800552),(75,609136625549358437523426361487),(76,8486254462465070981161),(77,72846082634989110594904117),(79,9335137987018555400349),(80,9445867996554875969729),(81,123155771826209),(82,549710364179103051597653123124),(83,8892267504963593543837),(84,113260906021007),(85,1139543211305787549),(86,619042563678337650448033824784),(87,132506655138011),(89,3837138962656239214599),(90,8486515689937706418228),(91,45084875849733),(92,2292169798502987674237165998489604),(93,76171182081801545508446262),(94,59380540940361),(95,20605326104474070258978237614521753631),(96,1085485718233382966),(97,4058752127206894788649),(98,8449455563653923258420),(99,9445818456959444295825),(102,7674498634683864121393),(103,9445840978256116301996),(106,8302003207153062953012),(107,132506252402889),(108,139103321989175),(110,126458871332966),(111,8191322751510859112615),(113,1753212),(114,1085491220153868433),(115,1153060609002537133),(116,596759038729724023150615117876),(118,1085491219683835965),(119,1085489568268910644),(121,1085485720649588893),(122,8892294468828205129781),(124,2535558723117643104875084035383319),(125,34088551882774),(126,454899300049428509),(127,1835222),(128,114905475432480),(129,9261305974725362942087),(130,609129068028712649195875508276),(131,1015895),(134,495452590638030889),(137,29140413980717),(140,7084108223439115304990),(141,72846082666531900172451892),(142,562985691106377760),(143,1835133),(145,1843414),(146,1040450275608092804),(147,1153053461439013079),(148,123708011151414),(151,118210453012510),(153,72846562322402519974977681),(154,4612217497064990793783),(155,348491185552484630100958519775390795546676),(156,1040450275608486089),(157,309519165997400627436425879556),(159,2072663),(161,1153045214095024288),(163,596755109093548899163058913438),(164,1126021967331434643),(165,6383294111765480218676),(166,4501537032620921495571),(167,2072790),(168,72845713434362821185372188),(170,30240126844950),(171,8449626711987856973876),(173,72845713443370020440113182),(174,139104395731117),(175,5192923330552499243703862541131924),(177,1139528915506069544),(180,8855085734207045771305),(182,334878395007302194965106967622027761131572),(185,557140121105163047491668803734),(186,1153060609002676276),(187,1751935993403334700),(191,1085489568939425844),(194,57730561705539746627043349),(195,9335133491666540486816),(196,73753035317191153793925269),(199,1085489560282382388),(200,344406299293159761696394604477043154616350),(201,77380587178931090075590697),(203,1103486374659940518),(205,633898146418155672336887890094),(207,2324550991755692310558),(209,76473450213997476484194449),(218,711654512695975969),(221,1153058959735447742),(224,70126147029240944149037108),(226,454899300049502253),(228,1278049),(229,9445818463005751959728),(239,1139543212245573696),(243,77380587534780337327210526),(245,562985691240636436),(246,1819489987813892140),(247,95118829191208),(249,9335097462319832473640),(251,125905154768936),(253,828757449729155124),(254,125905692565556),(255,1130529414310109317),(256,125905155432500),(257,1026915284114505769),(258,436884902009823263),(261,1819489987679658030),(263,4353679326865501970439),(265,1130504672546816052),(275,127005875298344),(276,127004801294376),(277,34088551882790),(278,563012082606874684),(281,77380144857960215316136109),(282,42540427911503954619858806164031283264),(284,101717039816745),(285,1139544861647315166),(290,37783101318059662709833774),(293,986406529921523862),(296,76171218997757654090457127),(298,9076897086833086128180),(300,9335151485721333129389),(301,8560081975006121230376),(302,4612172450072459853868),(303,117659958837302),(308,76473634974207928319148221),(316,103915459944500),(319,1126026915335233695),(321,292187097019033137788999819302),(322,140753931976926),(329,619039843300095640392799936662),(331,72544330867511510353576126),(333,77379443278135985015545897),(334,2292169807571370176393482675994628),(335,6420183096313271951412),(338,8302034750497564631185),(341,1278077),(343,454906997973221384),(344,20605305822063862181305002000046735396),(352,2064540),(355,4612194982366663966756),(357,2515276313514544863797695352258588),(362,19663921230),(374,1153053460432085151),(378,77379554359468629777588276),(380,128108608659496),(382,132506789404712),(384,128108608430120),(385,106115288719400),(391,35665599322618872151064580),(392,1139540463198068893),(394,12282388532),(395,106115287646248),(396,61964864639088882328150158),(400,5192905995160377000482666928652328),(401,101717106917416),(404,105565532897321),(412,9002857885867223318580),(413,9002857885867223187508),(415,9002857882567748780084),(416,1080992019110232105),(418,2064481),(420,105565531840553),(422,34088551759894),(426,73752924114242076028510225),(427,117659958771766),(428,1040455223410835657),(430,9335137986467725099094),(431,8560329705973257527336),(433,855785096552431766),(437,860287595594170409),(439,1153048513301020862),(441,72544072581568179503227039),(442,35667370430758767011749929),(443,396188268370608367458922700841),(444,1040437629077045288),(450,896281203341713490),(452,2535553758662547331754168758362118),(453,4026966021),(454,1753185),(459,1139544862318452929),(463,619037122958247132054658932777),(468,5132019151058906414982849441996841),(470,1318507669546836975705700224253956),(471,292768064196567069),(473,68010010358585532997468212),(479,1085495069048840375),(485,139103724642493),(488,139100905914525),(490,106115556941876),(491,8855504620655411175476),(493,120411020517526),(495,16980549684),(497,139100905775156),(499,7933032301282316247190),(501,72846230249426263531135015),(502,463926289976598566),(503,1153045214564843553),(512,33853944789819433645621292),(513,8191196629828961018006),(515,1153052360920645836),(519,123708011053128),(520,139104597369025),(527,2400521),(537,30240126869509),(544,77380144848955216427032752),(547,126458938441830),(558,9261364535817794076873),(560,77380144799411770893017245),(562,125357748953253),(565,14905261979071758606377),(568,4169450606598088564777),(571,1085491219885859022),(573,139103321989302),(578,1040445326866243729),(579,1031444175261311109),(582,1139543211977138240),(587,77380329338911752434843838),(594,60451604111439185205297193),(597,139104194666711),(598,633900867054507997431529406636),(599,77380513806356338425209040),(605,77380034118947329306837142),(609,8818399452329718177942),(610,139103120662711),(611,72846340961482984128086209),(613,77380144799411770892738717),(618,37783285785506445240082453),(620,1139543212447031489),(622,5192853989889966067631084611747868),(623,1139543212782575799),(625,139102583488540),(628,4612194982366664007700),(629,1085494518890438832),(630,5192853996536622753972904786321449),(634,348489191548199489154535333897286492471469),(635,436900846203305999),(638,132506655170726),(641,307028474880452645345974018076),(642,619042563678337663642375544982),(647,454903698095939604),(648,279807093713012224690040995884),(652,436892599463444511),(658,6778429445),(659,73751411773994998611091508),(661,15301681193),(662,1153060608801431711),(665,3837386676580274069545),(688,563012082606874677),(694,106115287662644),(695,35665710034617308832768041),(696,37781182613461273590161429),(697,292766963879632913),(698,140753462059223),(701,6788964831207721869364),(704,999917878962077846),(706,77682560721752317327098006),(710,9445746397714998100113),(715,4169428067157797052452),(717,4612154448318871085092),(719,1044962122311327951),(729,5132068673492159736467488227434529),(731,12819202207),(732,8892402627247341117606),(736,77380587615855029379383470),(748,1139531116677685405),(752,468429891147636781),(759,2990397),(764,118209782145156),(766,61026586763311),(773,35737819324445),(776,34156250045217882449068076),(778,9445602264933594439713),(781,4169324478868675223593),(782,130857119236286),(786,16443547700),(787,1071984270166614182),(791,562979093835259945),(796,1040455223679312073),(797,103915527053364),(798,139100905914420),(799,132506252337342),(801,77380107892408975294390422),(811,968361341596360756),(817,1139543211305590836),(825,4169459609948582707241),(837,120410953269398),(847,1071983720276877513),(850,132506251944081),(861,1139541011611467950),(868,86321663098932),(869,118478862856832460708495401),(878,1139543212245098548),(886,463901001410486280),(891,783720903834050612),(894,139103322169534),(895,1139543212379529268),(896,6936696433976565342260),(903,1126030763625996447),(904,32989040255005),(909,1126030763625996460),(915,1130507972356915350),(917,139104597409980),(932,463926291855745065),(943,463904850171043881),(947,9224371949235441213587),(963,463926290647785513),(973,140753462083774),(974,2089249138005804045390101610545156),(990,218254266122244),(993,222652312633348),(999,9445872431975251746857),(1000,55530840727572),(1005,85768417058849),(1018,15435898921),(1023,3318043),(1027,454896551404675113),(1034,140754468757692),(1042,216057927548972),(1043,77380144857964063808282807),(1044,217707194990636),(1047,224854020571180),(1055,9335052387280023371806),(1062,1139535514053419196),(1064,1080995317645107374),(1065,132506655170695),(1072,3318085),(1078,222657145061452),(1079,218259904036963),(1081,224307217989731),(1082,17531453724441157293981700),(1088,37480722248663321169739820),(1091,122609976590540),(1092,14967038156),(1093,562985691710398512),(1097,139104396026044),(1099,218256615055366),(1102,3837377668281373466665),(1108,125357748199465),(1110,27204004132632391682940934),(1111,18135842856281024290144260),(1119,8523413684433733386406),(1161,7584014377),(1169,4353895502397200211990),(1170,4612194960923569856553),(1202,562985691240636452),(1211,12953575596),(1221,8191322758108935544991),(1223,3800322043399268196374),(1225,828762947891486870),(1226,828762948696793238),(1227,1139543212849610967),(1233,1153060609204256956),(1234,8302034751047589240992),(1236,139104395911375),(1241,30240126828564),(1242,1139548161054310509),(1244,1085489570416959660),(1250,855785096552530070),(1254,1085494518689046718),(1255,105015844151461),(1256,1153060609002676412),(1257,16107995241),(1261,12819292332),(1262,125352715100269),(1263,140754468438125),(1266,4563820564),(1271,201766424133708),(1272,1153060609338491102),(1273,109960826789897),(1274,4169459612147606102033),(1278,32989040255012),(1279,4612194960922965811241),(1283,9335097462319832735908),(1284,531458844581601318),(1288,3837377660034230853670),(1289,4169419059958408093734),(1295,16845750444),(1297,508960090515300369),(1306,4612172464368527114300),(1309,508962288599375942),(1319,4353724365611360108575),(1323,9445818464106941358256),(1331,1126023616330735799),(1349,12953575478),(1352,126457259827241),(1373,1108018015457779889),(1376,1013428126611865759),(1378,32989040254996),(1380,9297978754048064987190),(1381,9445840983753674440876),(1382,9298194926832661831741),(1391,131956697792617),(1398,508966136420106257),(1400,454896551270432809),(1405,752158315597078564),(1406,106115355779217),(1409,626473226744986180251969781808),(1411,508942496047636512),(1416,1139543211305844895),(1417,1153060607257723039),(1421,37478951172067865758367772),(1422,139102650900639),(1427,1139545960554700990),(1430,8322023476),(1432,7932964725840985636894),(1433,7932996253789706584092),(1434,563012082741321801),(1436,9445602263833278414911),(1437,1126030763626258622),(1448,1153060607727427743),(1450,1139543211775811774),(1457,1135039613288546406),(1462,1135029716073283614),(1470,141295566585920),(1474,1085494518957662409),(1476,1135012121739755550),(1477,1004420926617862174),(1483,562985691508899871),(1486,76171551048213166906933438),(1502,8892371097102147199126),(1507,126459138875433),(1509,9445818460256838688944),(1510,1085494517548261569),(1515,1004420927825969182),(1516,1026943325016195102),(1517,968375087236792479),(1520,138550679707702),(1540,563017030878896181),(1546,132506654875825),(1550,1139545961628442814),(1551,508960090515644448),(1552,711647912471830561),(1571,4612194981816908029993),(1575,9445818456959444771017),(1578,1044962122311262409),(1579,1153058959735447774),(1580,8781695141208057897161),(1584,1153052361591603359),(1585,68176163799068),(1590,436884902143983647),(1591,436884901674221599),(1603,9076798003793396162695),(1604,4169459613797343305769),(1610,9076798003793396162710),(1613,7932955736241568268438),(1614,16980517093),(1624,8523251547150365376678),(1628,1085495069048881318),(1631,224853684822022),(1632,123709689569481),(1637,131957436235919),(1646,1085494519158989001),(1649,139104396042430),(1652,626473226744648405331644784657),(1655,9261373532570748764310),(1656,74357719556396108056346774),(1662,140754467790909),(1663,131957302001805),(1666,139104194404535),(1668,1139543210634780829),(1669,454893802491289620),(1670,27381211214),(1675,633901773527669405504108732564),(1678,1139545961628704990),(1683,139104060186781),(1691,14315123789751604518916),(1694,9445818456959444689056),(1695,508963937866604583),(1714,247606143699950350403966746630),(1715,4169459613798484222000),(1724,454892702778335252),(1742,1139541563112169662),(1745,1842007985816510510),(1756,851242456342577193),(1764,508942496182009897),(1768,563012080190865453),(1830,12953026612),(1839,139104396026081),(1840,468400752277233669),(1850,508966138500735047),(1864,132506655170758),(1867,855784546461073558),(1870,1639378441399468076),(1874,1783461190794838047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9600b8c9d00ed 0x134452b802700b5 0x26a43d085750a5a 0x1d3c47380278ec6) (w 0x16e00882fd0d9e 0x1dbc03bcbe1125d 0x19a426a8a348107 0x16a44a4895b08a6)) (q (w 0x1d1c183896503d6 0x15f464d40938762 0x32e432386270c3a 0x24c041822700e2) (w 0x1b3c3a7802500b6 0x96008801705fa 0x1e8426f82691345 0x251202dc6cf0e9e))) (q (q (w 0x20e00b8c9d0b52 0x2df44d48235080d 0x24e36786e3128a 0x9449e80830b52) (w 0x24da012c011002e 0x43c5de4083804e 0x9c527815516da 0xbf43a780830e8e)) (q (w 0x942dc8227040e 0x47c00880170d9e 0x11da012c0ff11b2 0x315c39784af0b3e) (w 0x9e05787a70b9e 0x5c17e80250246 0x96425640178022 0x239c3a787a50796)))) (q (q (q (w 0xde40cb87330636 0x235c2098303044e 0x237c2d480170022 0x4443e88908804b) (w 0xa72041c0f70ab2 0x3ec04180130a46 0x4e1f8822b0082 0x307a041c73d0821)) (q (w 0x1b0c2da8d670c2a 0x19bc3a78d9d164e 0xf2c04180130f4a 0x5c0088629163a) (w 0x239401288e70cde 0x4e46f85a911b6 0x235c1bc873706bd 0x5c00983010912))) (q (q (w 0x20c47340258022 0x22f204ac011002e 0xb0c1f88449039a 0x1ba4375834f0a52) (w 0x316432486c3040e 0x1d3c69388150d26 0x1e9418388e50912 0x274c3a383cb0392)) (q (w 0xc04012809511ce 0x4e0088013002e 0x237c009876f0689 0x131a009c11f01c6) (w 0x9636787a90aea 0xbf446f84d90689 0x4e00b80110026 0x235c1bc873314cd))))) (q (q (q (q (w 0x4400b80130246 0x1ce1808072812b 0x239446d856111c1 0x36447382f9013b) (w 0x1cc3d58091012a 0x4400b80130246 0x34fc1c48d648163 0x9cc46885170222)) (q (w 0x1ac115804101f6 0xc841f88977082e 0x2742b086050b3e 0xc1c47282c111b6) (w 0x2442e780d911ce 0x254314874f0f56 0x5c009812300e6 0x2392020c0b10022))) (q (q (w 0x244039804100b2 0x5c00987ab0246 0x58c47340138022 0xb200bc01311ae) (w 0xc043a7860518aa 0x25c28b80cc805b 0x33fc14f86e90dd6 0x8a439586c90d26)) (q (w 0x315432486c30db6 0x1224180874f18b2 0xb403c83e307be 0x89c0388cb08083) (w 0x4446b83150646 0x101a00bc0170026 0x1664d487a102ea 0x27d40f4841f00d1)))) (q (q (q (w 0x39d423784fb0d32 0xabc28d80151476 0x27bc366406988a6 0x1ba473a82cd00d7) (w 0x169c39586930de2 0x8143ed8190812b 0x168404a83a107c6 0x236c1ef85231476)) (q (w 0xbe447080958c52 0x237c59688e50c9e 0xdcc138409791ce 0x325400582550262) (w 0x118c2eb855d190e 0x188c2cf8a0709a2 0x1d3c30281f703e6 0x254472400b87be))) (q (q (w 0x237c5968adf11c2 0x164404b83430016 0x239c0088013002e 0x7bc114825a8017) (w 0x52435e82890262 0x1cac2eb824b0bb2 0xc0429b854109a2 0x1e41f183df0ec6)) (q (w 0x119c0ec8526812b 0x12f4227884d0c2e 0x10439b85ff012a 0xc0400b834300f2) (w 0x2c01683df0912 0x22f400983e30022 0xf7c3b18ce911c2 0x4c0058011005a)))))) (q (q (q (q (q (w 0x2c01689d30392 0x4c59688e50022 0x237c2d488e711be 0xb602c88e68017) (w 0x4c2d480418d9e 0x38c46f80110016 0x4c72688df0b52 0x139c1eb801a8017)) (q (w 0x189430f86230312 0xc5c30282f903ee 0x237c2d4800a8037 0x173c1ef823a8017) (w 0x4c00588e700f3 0x43c14940958022 0x81c1a7835307e2 0x96c18287330e72))) (q (q (w 0xa442318029067e 0x62427386bf0512 0x7dc312861f0c46 0x1d1c008860505f2) (w 0x23942bd88e08053 0x7416a81e8812f 0x13a416383b500d2 0x2b7c4708453045a)) (q (w 0x236c46c88e500e6 0x25400b802900e6 0x442e7807300f2 0xcc46e800b0026) (w 0x9c46e40178016 0xcc008801705fa 0x15ec46d40178016 0x6c72688e511c2)))) (q (q (q (w 0x1eac091809100e6 0x4c0058017062e 0x130c38d400b8022 0x10da008c26b0842) (w 0x37a009c43b08d6 0xd8c4e28b3b10a2 0x4b42ef80118022 0xd2446b88d10846)) (q (w 0x1943b184290016 0x461a48010802f 0x5e0a7801711bd 0xbb4028401b868a) (w 0x258416d804b023a 0x1ed400d892f12be 0x5e214800b002e 0x226c2d08e9d0a21))) (q (q (w 0x165c1f981db02ee 0xb6c3b787870ebe 0x2c00b88e30ce2 0x1e6200bc8df11ca) (w 0xfc4087846919de 0x1d443af89230536 0x237c00b83448037 0x1d2400c88e0802f)) (q (w 0x2c00b88d911b6 0xa626288d6803b 0x233c45e81cd0631 0x34142e08ccb0566) (w 0x288c26888d70826 0xa42da85dd0b56 0x7446c87a5024e 0x240200ec751002e))))) (q (q (q (q (w 0x1dbc00b801d025e 0x24a42118010803b 0x5ec58e85df1662 0x2c3b18017003a) (w 0x5c46c401191c6 0x2c7400c8908803b 0x1342d088ac8033 0x10c00c80bf0306)) (q (w 0x134436184d30186 0x6c1f885dd183a 0x1dbc3af89230f0e 0x49c3a386710ea2) (w 0x238c09f88dd0f4a 0x4fc46e8011003a 0xd14472800b002e 0x1c9c04c80a88023))) (q (q (w 0x4b428283e7034e 0x662ef88d0802f 0x2c00ec91311b9 0x1cc4234839e8053) (w 0x10e3a885830b02 0x5a008c01111bd 0xc4403a404b8846 0xfc4375843b0d26)) (q (w 0x1d4468e86fd0d86 0xb6c473804d8b9e 0x23640bd800b0cc2 0x2d4402640658022) (w 0xb6c47385cf0f46 0x19408c800b0cc2 0x13600885e311ae 0x322428d82a511b5)))) (q (q (q (w 0x22f434d82450c22 0xfd41fd807500da 0x2c1c16d817b0ae6 0x5c46840658b46) (w 0xfc40d4806511ae 0xec44ff8925160e 0x198402688d90b9e 0x4200bc0110016)) (q (w 0x19c45e404d8252 0x8a032c8e111b6 0x192011c1d315fa 0x17e466580230142) (w 0x104c3b586430f36 0x49c2e7875114ce 0x311c3b780110f56 0x235c0058017009a))) (q (q (w 0x198401980f8802f 0x239c46887431246 0x10c2c585f300a6 0x6c1f8810f0f46) (w 0x173c00b875f1246 0x2c33087430022 0x4200bc8e311ca 0x3a5a008c0170246)) (q (w 0x1cac39187250526 0xa5c36186eb0d26 0x242200bc4c50ec6 0x5e439e80f10a1e) (w 0x108c00b40238e56 0xf444ef40179206 0x1b0c36d878b0dd6 0x21c34980228087))))))) (q (q (q (q (q (q (w 0x148c0d48c2108e2 0x241c2d588e9183e 0x225c45740238ce2 0x18c23784a6809b) (w 0x76c44040538a36 0x3724578832b07e6 0x8c30d84710742 0x18426983070a46)) (q (w 0x3dc02240238ce2 0x201c2928a13038a 0x2f5a022c3071a16 0x242402180230d3e) (w 0x440308b6d11d2 0x177c2da860b05b6 0x1142eb85dd09a2 0x1e12011c00b0ce2))) (q (q (w 0x1cf435a83f91b72 0x25844ad89070ec6 0x177426885df0046 0x8e00580450bae) (w 0x1d9c3458491001d 0x10e268876909a2 0x159441488730269 0x1d1c562804d197e)) (q (w 0x21bc0a687bc80c7 0x18c1d587731052 0xffc14140638e8e 0x1d1c10485fd0592) (w 0x159c1634065860e 0x1940318d0b03c2 0x18bc2198747041e 0x57a031c3070ce2)))) (q (q (q (w 0x5a446781cd0326 0x104c36185ab11c2 0x20c3d288d71a0a 0x1d3c03088e711b2) (w 0x19600586710022 0x307a034c70f11a1 0x1a42da85df00a2 0xb6c33988d70d86)) (q (w 0x4b400b40698016 0x4b446b40179256 0x100c35d878480e7 0x230c24281c309a2) (w 0x1c8c39c8ce9132a 0xf4400b84890b12 0xdcc3b1874f0bb2 0x1ce44c540178852))) (q (q (w 0x5c4768b3317b6 0x16ac31488d100e6 0x443b180690032 0x10a41a4867105b6) (w 0x2ec48740178016 0x5e0328429002e 0x1a64c987390525 0xd24598842317b6)) (q (w 0x1d8c41f8b1d1252 0x19400b88e70032 0x237c2d4800b0022 0x19343618168802f) (w 0x345c1038489039a 0x3dc05c88db102a 0x342c0f087cf01e2 0xf2c04187a511c2))))) (q (q (q (q (w 0x239c467806111b2 0x1d3c10785ab0b52 0xc1c3a386710022 0x6600580170866) (w 0x236c29189b508e1 0xf4400587630ce2 0x19e4242803a80c3 0x33a445e80610912)) (q (w 0x2344470827f0e7a 0x182c0228023119e 0x5c00586710022 0x236200bc7630032) (w 0x6400b88d1163a 0x5e46f85a911ce 0x661bb80f10a1d 0x82407d83ad0add))) (q (q (w 0xc1c1078a4f07f2 0x5c47240238e8e 0x372467e86ea802f 0x299c23d403b85b6) (w 0x1b0c1f8803b11b2 0x1e8c3b184ab0dfa 0x239c0058671002e 0xa9402988da8077)) (q (w 0x22f4036804d048a 0xfec1fa8ea500ea 0x222c58385730b46 0x5ec33889ff0716) (w 0x5c2e783b105b6 0x272022c03b0016 0x17e436d8a1f03fe 0x190c3cd836f06b2)))) (q (q (q (w 0x1eac53384130e62 0x173c00888d711b2 0x18c022803b002e 0x2c00886290076) (w 0x4b43998068808b 0xfc446b88d117b6 0x173c2148349124a 0x2b0449440538016)) (q (w 0x2342030c23911fe 0x18446c87ab05da 0x5c008803b00a6 0x552008c0450016) (w 0x7b443a87c30166 0x24941c580f707e6 0x18bc16d83b103d6 0x19c400883070076))) (q (q (w 0x2b04468403b8016 0xd0c11c803b11b2 0x5c00580450022 0x46472802911ca) (w 0xf7c3b185230b65 0xfec46840178ce2 0x1b0c37582811636 0x10ec1f8837f1676)) (q (w 0x19c416d8051160e 0x64400b8dc88053 0x1c3c59d88d707e2 0x19c416d8d670d86) (w 0x5ec00883df0ec6 0x1d8c01488db0016 0xf0a00bc00b0022 0x1bac14086a70bde)))))) (q (q (q (q (q (w 0xfc41bf8b3b0d86 0xb6c58385a70876 0x5b40ec85968077 0xca447188d707c6) (w 0xf7c21480050146 0x233c08680ac808b 0xfc459d86c311c6 0x5c022843b0076)) (q (w 0x33a416d87510052 0x441ef800b0ce2 0x5e46f85ab0ec6 0x238415482cb11c5) (w 0x1cac34986b50dd6 0x10ec1bf83a107be 0x16ac3388b0705b6 0x177c444805111be))) (q (q (w 0x239c0058011002e 0x1baa00bc011165a 0xfc414b86c3136a 0x5c583843b0742) (w 0x2c33882db0852 0xa63b1801107be 0x1644037848509a1 0x1bdc0fd8125001e)) (q (w 0xca41b986570bb2 0x1402880a30056 0x4400584290052 0xa60088b2d002e) (w 0x1a4c37582a900d5 0x10ec28e85a10e56 0x14458383a11606 0x134c1ef867105b6)))) (q (q (q (w 0xa42ef8889165a 0x5c31480110016 0x5e47388df0ec6 0x1b1c00a813b00d9) (w 0xb6c1ba85970dda 0x142014c6711ba2 0x16a400b402b8bbe 0x37241d38028802f)) (q (w 0x5c46f40298e86 0xfe46e8830e802f 0xed402b403b8e8e 0x235c002843d172e) (w 0x239c16d867111c6 0x61c00588d9008b 0x235a028c011002e 0x4400b8051016a))) (q (q (w 0x173c1ed817280a3 0xed41fd806c80a7 0x2c1c21d8b970d2a 0x235c018800511c2) (w 0x15b401b403185b6 0x123c25d403791ae 0x33a02bc5cf0db2 0xdc46c406192ee)) (q (w 0x19c43a888e70062 0x5c02880790016 0x4e426840378022 0x18e2c589a50c72) (w 0x14403c80370581 0x121a01bc011002e 0x1b2400781c1020a 0x2c02588d080a3))))) (q (q (q (q (w 0xdc46b80170b9e 0x234409680888097 0x5c025803711ae 0x1e416040378022) (w 0x4400b804b00cb 0xa44714037806e 0x22f2025c3f911ce 0x18941aa876b15fa)) (q (w 0xfc447087990892 0x239c46d84ed166a 0x1d1c2e7875111c6 0xf543d5800b0ce2) (w 0x4402588d900d3 0x5c0c3800b006e 0xfc404580508097 0xa403e865703b2))) (q (q (w 0x236c46c80970b2e 0x4447188d111ce 0xd0400b81870ea2 0xdc1a183290096) (w 0xdc00880690016 0x2362014c017030e 0x1342025c8e3131e 0x1f41d981d9020a)) (q (w 0x238c46888d90b2e 0x43c194804b0ea2 0x50c4d280530f56 0x173c00880290b16) (w 0x2c00b80370686 0x1bf41f884ec8053 0x233c2d888e70f46 0x12e338874711c6)))) (q (q (q (w 0x10a446785b11659 0xdc025800a80a3 0x93a014c029002e 0x7640788c89008e) (w 0x2cec19c833b0d86 0xb6c39887390aa6 0x12e36480c4808f 0x1e340ec8afb0c99)) (q (w 0x1d4439c80470672 0x214065404785b6 0x15402485f1117e 0x9542c2857f009e) (w 0x12442e78751008e 0x15c2c68042808f 0x398405b40438b9e 0x43c1a8803b0e32))) (q (q (w 0x12c00480470086 0x1d1c1fc8dc90742 0xb6c00b8671006e 0x189401486050016) (w 0x11c025403b8022 0x3a023c6250c0a 0x9fc10981030402 0x195c13c863b014a)) (q (w 0x240958042801f 0x2344007804b008e 0x18941aa88bd0076 0x236c63188d9012e) (w 0x19c42e785e30022 0xca40ac8029002e 0x2600580370686 0xb74576806713b9)))))))) (q (q (q (q (q (q (q (w 0x3c422a89e4801f 0x43c0a5830f06a2 0xfc413987010086 0x318c00788bd05ea) (w 0x1d1c2f1875111b6 0x1841ea87ab02b2 0x173c3a880090f56 0x5c014800b006e)) (q (w 0x5c2e780630022 0x19401440098052 0x260048011002e 0x23441fc80310089) (w 0x239c1db88cf038e 0x2c1c21d83f10dfa 0x19c40d488d905b6 0x2c00b80090022))) (q (q (w 0x3c0e88050801f 0x239400480170022 0x26472800b003a 0x16842d3851910d9) (w 0x35e42d3845a801f 0x3dc2ac830b0ad2 0xd7447340038006 0x2a4467189508023)) (q (w 0x5e00586750012 0x245e38ce312cd 0x1ea00ec00b0cd6 0x41c00488dd0182) (w 0x2e2c05588e88053 0x239c3d08b551626 0x3424467403191ba 0x175c2d584d111b2)))) (q (q (q (w 0x2446e8b551352 0xde46f88e7020e 0x7466e81df12d5 0x240058661002e) (w 0x252466e895a8077 0x11666e89308087 0xa646f85a90051 0x11649580451265)) (q (w 0xefc49f8cdd1271 0x13fc061404791c6 0x3434250849d0bda 0x156421680030ad2) (w 0x1e74003804d10b2 0x76c0bb8829105e 0x248c10880390492 0xfdc1f987470dda))) (q (q (w 0x242a003c3070866 0x239a01cc96b1622 0x1c01c804999c6 0xfe41f880090016) (w 0x21d2025c56b0052 0x337401c404f81ee 0x2c3308017003a 0x5d444340518012)) (q (w 0x14e3d08b551352 0x144025805591ce 0xa41fc83f10012 0x1460bb8d368097) (w 0x1a025c5a90095 0x1b2c02840078cc2 0x15e1fb83f3104a 0x25540db86dd11e5))))) (q (q (q (q (w 0x15c13d83ed087a 0x8441248015000e 0x4447386610dda 0xfc400486e3020e) (w 0x16a402580290016 0x83c0268828800f 0x12e18383ff07fa 0x2df40798b131289)) (q (w 0x12c0a8815b0dc6 0x2c21987470e22 0x2408388dd07e2 0x1362d585028097) (w 0x56c589812f1289 0x23745be804b009a 0xfc400486e3020e 0x28441bf804e8097))) (q (q (w 0xec02588071a16 0xfc4003810711ba 0x13600580290866 0x2c4e8825112cd) (w 0x13e00486e316fa 0x134402785670bc1 0x9242ee85d70742 0x76c56589b313fa)) (q (w 0xa4005804d04e6 0x237401d875116fa 0x1c00486e3020e 0x41c46e805507e2) (w 0x1e2d483f10012 0xa63bb85ad0801 0x239a003c00711bd 0x237400383f10dfa)))) (q (q (q (w 0x129201dc0070066 0x55c23680c7089e 0x238447188db119e 0x30241db8c4f04ba) (w 0xfd41fd84010052 0x10f2014c4d30dc6 0x1a94474404d87de 0x93462789f301ca)) (q (w 0xedc1d3819f0542 0xec0058029009a 0x1b3c3ad872f1596 0x1da426885430f36) (w 0x1e9c2e787510f32 0x2400383f10c7e 0x238c05e88da8053 0x13e0268775189e))) (q (q (w 0x15e56684cb1215 0x13440148543009d 0x1e643cd87690d9e 0x18fc3d387510b9e) (w 0xec1f88009000e 0xa409180068053 0x13ac33e807e8053 0x15243d386cf0376)) (q (w 0xbdc24c800c8077 0x2c49b8945081e 0x233a006c0090dc6 0x13e2d888d908c2) (w 0x1e9c46c84610581 0x1e643b484d10012 0x1e9c3a885cf0c7e 0x23741f880618dfa)))))) (q (q (q (q (q (w 0x1c01480330012 0x119405388f48053 0x313c194833903fa 0x43402b40638a86) (w 0xe841d883b700c6 0x150c2148343009a 0x1ccc3b484d111ce 0x1e6436186cf0e3e)) (q (w 0x1bf42e78acb0f36 0x2431f87a70ea2 0x7ac473404d8016 0x543ce8e5f00a2) (w 0x92401e871712aa 0x84414d8637021a 0x1b0c36784470dda 0x13448285d518c2))) (q (q (w 0x243d383f107f2 0x134200ac00b0e8e 0x18fc3cc8769009e 0xcc46e85cf0ea2) (w 0x239c01ec0090f4e 0x5446e804d8dfa 0xfc400380330052 0x2a4438f845c802b)) (q (w 0x173c0138799178e 0x18fc3d3800b0ea2 0x251a014c64f0012 0x19d401484470076) (w 0xa6004800b0cc2 0x1e9c3a885cf1595 0x5413988dd0077 0xfc400380330052)))) (q (q (q (w 0x6cc01840078012 0x237c21d81b7002b 0xec402e404f8012 0x10ec21a804f00a3) (w 0xda027c001000e 0xe2027c04f023e 0x239c67180530ebe 0x1c00488df18de)) (q (w 0x13c2d480578016 0x11a40878cf080bb 0xdd4299834d0d86 0x256a031c7510422) (w 0x196124859b07d6 0x1940ec83290671 0x1c7c3998b851292 0x25743678b9d0c3a))) (q (q (w 0xd0c004805d00c6 0xec43b783a10852 0x1c005843500ae 0x10ec015804f0e8e) (w 0x2d8c3cd402b800e 0x23da02bcb5500c6 0x25ac4a08d090b56 0x2c3af804900bb)) (q (w 0x175c2ee84d10012 0x237c5be805700aa 0x1d1c00580090dc6 0x13c015811f00c7) (w 0x16dc47f402b800e 0x79c498404f93b6 0x243d080e680cb 0x19e00384350742))))) (q (q (q (q (w 0x19c034cb89126d 0x1c21d81b3009e 0x26e2027c02b11be 0x19e00488d902ba) (w 0x1ae49b84131289 0x104c68485ab11d9 0x19c2eb84d111b2 0x237c004806b1352)) (q (w 0x13e015804f00cf 0x14621d80510869 0x14454580711251 0x13e0158007009e) (w 0x315c361837511c5 0x1d8c0058747132e 0x1342028c0090f42 0x26a402885d713a2))) (q (q (w 0xdaa028c0090f42 0xd12036c4fd10a6 0x1c21a83a100a2 0x23da028c8df009e) (w 0x77c1d4805f013e 0x1b8c4b589411352 0x1d1c005875f0012 0x1b3c4f888e680bf)) (q (w 0x1b8c5be875100be 0x1b0c1ba405f8012 0x39344738941132e 0x10400487470016) (w 0x2542020c00900be 0x5740d489670032 0x151c27285ed036a 0x2aec35987050a2e)))) (q (q (q (w 0x1b42dc809312ee 0x1d7c115820700ba 0x2df400583430ea2 0x134401680090dc6) (w 0x177c2ee85d70f26 0x6600480410b6a 0x13c01580070b52 0x446e88df00a2)) (q (w 0x237400c80628057 0x26c49b40198002 0x2421a83a1006a 0x173c08d802b000e) (w 0x446e802b0012 0x1d443d384968083 0x1f40a3404f8b9e 0x2b2469e804f011e))) (q (q (w 0x10ec21a81a9000a 0x1dbc21480090f4e 0xac020888b0b9e 0x1421d4051800e) (w 0x222c0288357000b 0xac2f180070082 0x1c07684348083 0x13a028c02b0012)) (q (w 0x13e2e787a71a7a 0xa3c0cd81cb09a1 0x273c101826b0466 0x1dac194802f0672) (w 0x1b462b82850e66 0x173c3d386cf015e 0x144445804f11c6 0x10a400487a709da))))))) (q (q (q (q (q (q (w 0xe8421d81a90686 0xac0208747086a 0xbe04680070016 0xec3cd86cf0019) (w 0x173c00487a716aa 0x36004848d00d6 0x24000806111b9 0x137201dc02b005e)) (q (w 0x25dc20a82f70472 0x243d388d90826 0x10600685b10016 0x5fc027c02f11b1) (w 0x237401d80410b9e 0xac01780010012 0x1462e7818e8077 0x23742e7803d00ad))) (q (q (w 0x1e9c00587470002 0x105427a403d8012 0x2bc0278977182a 0x13b401e88e30d9e) (w 0x237401d83430e8e 0x401587a7005e 0xae00380090016 0x72017c00b0fea)) (q (w 0x5e004801719ba 0xbc00b85a90085 0x2c01586750cd6 0x31b4485401d8012) (w 0xac330800712ba 0x32744a8403b8016 0x1c8402d403d99ba 0xf44548967170a)))) (q (q (q (w 0x19ac33a864f0012 0x10c2d4804f8016 0x11400e84230076 0x19ac33a86610012) (w 0x37200ec00b0056 0x3d421a403b8cc2 0xac33580070012 0x1bfc49640438016)) (q (w 0x1da02bc10711ce 0x10c02b876f000a 0x1c004801d0076 0x112002c00b0056) (w 0x19843278009008e 0x76005866b0cea 0xfa01dc7f50015 0x2f3474881bb0a16))) (q (q (w 0x24ac49887a9139a 0x16a449e403f9252 0x41c327803f077e 0x10e0368930807f) (w 0x240474885bb0709 0xefc211893d127e 0x19d4327803f0086 0x15543a2800b0cd6)) (q (w 0xec004801d11ba 0x2a002c02b000a 0x224c1a2401d8a56 0x2421a83a1003a) (w 0x7601588df000e 0x1c842b8839711cd 0x191c4fe89b3127e 0x2824103823f09fa))))) (q (q (q (q (w 0xac335864f000e 0x7400287470016 0x2401786cf0e9e 0x24e43558024800f) (w 0x23843678cdd01d2 0x19ac33a864f0012 0x1c1c680258016 0xd0c46f801d005e)) (q (w 0x209a002c02b000a 0x2bc02189471982 0x193c01786cf004e 0x1e9c005866b0cea) (w 0xac01980290012 0x1b44aa4007800a 0xd0c0178027003b 0x140198029000e))) (q (q (w 0x2c015864f0cd6 0x30447d40058012 0xc2003c5ab193a 0x40048013001e) (w 0x239a014c00b0b56 0x4a015c009193a 0x1a2007c1b3001e 0x4e21188e90156)) (q (w 0x652017c11f0055 0xda01fc5bd09ee 0x7c495403780ce 0x24c449b88ed0e92) (w 0x2ac47a401f9266 0x115c158404392ce 0x2bc444e87170612 0xfc686404783c2)))) (q (q (q (w 0xfe3ff85a10282 0x5401480030062 0x82c1d1842b0b56 0x1b8c0238da310c6) (w 0x1400582c50012 0xc01f40158002 0x10c4009800f801e 0x368c1058863002a)) (q (w 0x10c023842b0746 0x2437185ab003e 0x2c00282c50852 0x13443c981368027) (w 0xf7c331817500b2 0x239c3d089a900a6 0x2446f8013002b 0x10a401786070ea2))) (q (q (w 0x47c01b4013823e 0xec00088dd0026 0x2464e83448027 0x16436b863c805f) (w 0x2f6400d40319126 0x614685401b8f0e 0x8c00d89630072 0x10cc00087470012)) (q (w 0x1e1c4b3401b8016 0x2400d87a112d6 0x181c00a801b8016 0x10a40048751005e) (w 0x5600988df011a 0x8e00281130095 0x16ac01c82770a05 0xc1c0118787100e)))))) (q (q (q (q (q (w 0x2c00980050012 0x641f8805507e2 0x2400a88dd0026 0x4e08f88df0002) (w 0x224c01883a113f9 0x56083896b12ae 0x22009c03b0025 0x1cf402d4007800e)) (q (w 0x1c12f88e70047 0x1e00980090cee 0x2042a387cf1195 0x13443578bcb0e0a) (w 0x2c3d089a90aea 0x2436780050586 0xfc5b6861c805f 0xa44a88003170a))) (q (q (w 0xe8c218842b0d9e 0x11c10588611b46 0xb642d5802f12ce 0x2437180070026) (w 0xe002800b058a 0x2184001800f00d1 0x10c41d1820b1b46 0xbc4b380470856)) (q (w 0x4c00486e30b56 0x2c00282c505b2 0x4c367802d000e 0x4cc4a340038012) (w 0x16ac27187cf0346 0x231c4aa89db0f42 0x97c00888e700ae 0x2c16c80070006)))) (q (q (q (w 0x1b3c31480050586 0xe00080090026 0x1e000803711b9 0xe003800311bd) (w 0x1abc21881010e09 0xfc42da84d10ade 0x338c02c89970aea 0x1b3c16187a11352)) (q (w 0x1400488e7000f 0x2c00187470026 0x122000c00111ba 0x4c000801907e2) (w 0x16a446f80030012 0x13c022400191be 0x19ac33a86290012 0x8c4aa40038016))) (q (q (w 0x24001892d11ce 0xe005866b0c9e 0x1e01e800712cd 0x3e314801d0021) (w 0x1c1f88a090049 0xd0c3a3800f002e 0x4c00481070006 0x4121866b0cea)) (q (w 0x237c2d4800b000a 0x24dc64e89308003 0x1941f883ae800f 0xac4b380430dfa) (w 0x400385cf0f4e 0x3bc004400f8012 0x173c0048007001e 0x397c47340078002))))) (q (q (q (q (w 0xcc004800712aa 0x3f400f40078002 0x3e304842901aa 0x25ac06b874912a1) (w 0x1b8c02383a1006a 0x2400780ef058a 0x173c00380050016 0x12ac47340078002)) (q (w 0x4003800f8d9e 0x2372003c0e30012 0x360008033001a 0xc4b58c9d12c5) (w 0x3400386610cd6 0x401980090016 0x327400d83de8007 0xc00080090042))) (q (q (w 0x24000800f11ce 0x9c00a8962800f 0x193c330866b048e 0xc0008009000e) (w 0xe07180050016 0xc46e848d11cd 0xe00080330012 0x1e9c36780af09e9)) (q (w 0x1ab4220400784d6 0x22f407288ce801b 0x1416c80090b62 0x173c00580010006) (w 0x3e00081230002 0x237402880410099 0x40198009001e 0xf6459c84ec8023)))) (q (q (w 0x236447189b903a2 0x1416185cf0f4e 0x237400580110e8e 0x40198009001e) (w 0x4415580028023 0x104c00389b88007 0x1e9c2e786cf0f36 0x237400282c311b2)) (q (w 0x40198009001e 0x250400689b8800f 0xc3308bc71522 0x3c46e85cf000e) (w 0xb0c00080330f4e 0x4800b000a 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h28 h44 h46 h63 h64 h76 h106 h124 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u42 := (R (R (R Z3929 u12 12) u76 76) u106 106)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u60 := (R (R (R Z3937 u12 12) u76 76) u124 124)
  have u127 := (R (R (R Z3939 u12 12) u63 63) u76 76)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R Z1575 u63 63),(R u57 Z2490 57)⟩,⟨⟨Z284,Z3742,Z284,Z284⟩,(R u21 Z1085 21),(R Z1791 u33 33),Z2683⟩,⟨⟨(R Z480 u12 12),Z3966,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1230,(R u37 Z1973 37),Z2907⟩,⟨Z729,(R u21 Z1452 21),Z2218,(R Z3207 u110 110)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,(R u127 Z1597 127),Z2590⟩,⟨⟨Z335,Z3816,Z335,Z335⟩,(R u21 Z1140 21),Z1831,(R Z2774 u53 53)⟩,⟨⟨(R Z534 u12 12),Z4042,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1288,Z2025,(R u121 Z2932 121)⟩,⟨Z772,Z1500,(R u46 (R u42 Z2330 42) 46),(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3598,(R u1 Z102 1),(R u1 Z102 1)⟩,Z995,Z1636,Z2630⟩,⟨⟨(R Z377 u136 136),Z3897,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1180,Z1869,(R Z2804 u117 117)⟩,⟨⟨(R Z643 u5 5),Z4072,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1340,Z2050,(R u121 Z2981 121)⟩,⟨(R Z803 u12 12),Z1524,Z2400,Z3323⟩⟩,⟨⟨⟨Z148,Z3639,Z148,Z148⟩,Z1041,Z1757,(R u60 Z2656 60)⟩,⟨⟨(R Z429 u137 137),(R (R Z3932 u12 12) u76 76),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1205,(R u101 Z1932 101),(R Z2855 u117 117)⟩,⟨⟨(R u46 Z684 46),Z4139,(R u46 Z684 46),(R u46 Z684 46)⟩,Z1384,(R u121 Z2109 121),(R (R Z3129 u53 53) u63 63)⟩,⟨Z898,Z1544,(R u127 Z2428 127),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3473,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,(R Z1579 u63 63),Z2541⟩,⟨⟨Z290,Z3749,Z290,Z290⟩,(R u85 Z1106 85),Z1799,Z2692⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3973,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u57 Z1242 57),(R u101 Z1988 101),Z2911⟩,⟨Z734,(R u21 Z1461 21),Z2222,(R u127 Z3241 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,Z972,Z1606,Z2594⟩,⟨⟨(R Z349 u69 69),Z3823,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R (R Z1844 u44 44) u164 164),Z2790⟩,⟨⟨Z555,Z4050,Z555,Z555⟩,Z1305,Z2031,(R u121 Z2936 121)⟩,⟨Z777,Z1506,(R u46 (R u42 Z2341 42) 46),(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1011 u28 28) u148 148),Z1656,Z2644⟩,⟨⟨Z400,Z3909,Z400,Z400⟩,Z1189,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2827 u53 53) u63 63)⟩,⟨⟨Z651,Z4105,Z651,Z651⟩,Z1355,Z2054,(R u57 Z3013 57)⟩,⟨Z812,Z1529,(R u127 Z2411 127),Z3328⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3649,(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1765,(R u60 Z2661 60)⟩,⟨⟨(R u65 Z446 65),Z3940,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,(R u101 Z1938 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z700,Z4150,Z700,Z700⟩,Z1391,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z904 u17 17),Z1548,Z2444,Z3418⟩⟩⟩,⟨⟨⟨⟨Z35,Z3491,Z35,Z35⟩,Z945,Z1585,Z2560⟩,⟨⟨(R Z296 u69 69),Z3757,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),Z1811,(R Z2699 u124 124)⟩,⟨⟨Z524,Z4019,Z524,Z524⟩,(R u57 Z1254 57),(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨Z743,(R Z1470 u157 157),(R (R (R Z2275 u76 76) u106 106) u124 124),(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z1620,Z2610⟩,⟨⟨Z360,Z3865,Z360,Z360⟩,(R u85 Z1157 85),Z1850,Z2794⟩,⟨⟨(R Z559 u76 76),Z4057,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2035,(R u121 Z2940 121)⟩,⟨Z786,Z1513,(R u46 (R u42 Z2348 42) 46),Z3306⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3610,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1016,(R u42 Z1723 42),Z2648⟩,⟨⟨Z404,(R (R Z3919 u12 12) u76 76),Z404,Z404⟩,Z1194,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2838⟩,⟨⟨(R Z665 u69 69),Z4112,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1364 u28 28) u155 155),Z2060,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z819,Z1536,Z2415,Z3357⟩⟩,⟨⟨⟨Z177,Z3665,Z177,Z177⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1773,(R u60 Z2665 60)⟩,⟨⟨Z459,Z3949,Z459,Z459⟩,Z1220,(R u37 Z1959 37),(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z719 u110 110),Z1422,(R (R Z2192 u44 44) u171 171),(R u46 Z3166 46)⟩,⟨Z921,Z1553,Z2478,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3498,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z957 u17 17),Z1591,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z331,Z3774,Z331,Z331⟩,(R u21 Z1130 21),Z1818,Z2766⟩,⟨⟨Z530,Z4034,Z530,Z530⟩,(R u121 Z1271 121),Z2016,(R u57 Z2928 57)⟩,⟨Z752,(R u85 Z1487 85),(R u46 (R u37 Z2285 37) 46),(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3551,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,(R (R Z1630 u64 64) u160 160),(R Z2618 u179 179)⟩,⟨⟨Z371,Z3871,Z371,Z371⟩,(R u85 Z1168 85),Z1865,Z2798⟩,⟨⟨Z622,Z4067,Z622,Z622⟩,Z1336,Z2045,(R u121 Z2944 121)⟩,⟨Z797,Z1517,Z2387,Z3318⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R u42 Z1732 42),(R u60 Z2652 60)⟩,⟨⟨(R u1 Z411 1),(R (R Z3925 u12 12) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1199,(R u46 (R u37 Z1910 37) 46),(R u127 Z2849 127)⟩,⟨⟨Z671,Z4129,Z671,Z671⟩,Z1373,(R u57 (R u42 Z2074 42) 57),(R u121 Z3041 121)⟩,⟨Z883,Z1540,Z2421,Z3380⟩⟩,⟨⟨⟨Z186,Z3689,Z186,Z186⟩,(R u21 Z1080 21),Z1784,Z2676⟩,⟨⟨Z476,Z3957,Z476,Z476⟩,Z1224,(R u37 Z1969 37),Z2891⟩,⟨(R Z723 u110 110),(R (R Z1445 u76 76) u124 124),Z2205,Z3193⟩,⟨Z925,Z1559,(R Z2484 u110 110),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z932 u81 81),(R Z1576 u63 63),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z285,Z3745,Z285,Z285⟩,(R Z1102 u150 150),Z1796,Z2685⟩,⟨⟨Z491,Z3969,Z491,Z491⟩,Z1231,(R Z1983 u167 167),Z2908⟩,⟨Z730,(R u21 Z1455 21),Z2219,(R Z3208 u110 110)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R u127 Z1598 127),Z2591⟩,⟨⟨Z336,Z3817,Z336,Z336⟩,(R u21 Z1141 21),(R (R Z1839 u44 44) u164 164),(R Z2776 u53 53)⟩,⟨⟨Z550,Z4043,Z550,Z550⟩,Z1293,Z2028,(R u121 Z2933 121)⟩,⟨Z773,Z1501,(R u46 (R u42 Z2335 42) 46),(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3599,(R u1 Z103 1),(R u1 Z103 1)⟩,Z996,Z1647,Z2639⟩,⟨⟨(R Z379 u136 136),Z3902,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1182,(R u37 Z1873 37),Z2806⟩,⟨⟨Z645,Z4075,Z645,Z645⟩,Z1341,Z2051,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z805,Z1525,(R Z2406 u63 63),Z3325⟩⟩,⟨⟨⟨Z151,Z3641,Z151,Z151⟩,(R u21 Z1044 21),(R (R Z1760 u97 97) u106 106),(R u60 Z2658 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z3933 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1206,(R u101 Z1934 101),Z2859⟩,⟨⟨(R u46 Z689 46),Z4141,(R u46 Z689 46),(R u46 Z689 46)⟩,Z1388,(R (R Z2112 u97 97) u106 106),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z899,Z1545,Z2435,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R u65 Z21 65),(R u65 Z21 65)⟩,Z942,Z1580,Z2547⟩,⟨⟨Z291,Z3752,Z291,Z291⟩,(R u85 Z1107 85),Z1800,(R Z2695 u124 124)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3974,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u57 Z1245 57),(R u101 Z1995 101),(R u57 Z2919 57)⟩,⟨Z735,(R u21 Z1462 21),Z2254,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3522,(R u65 Z67 65),(R u65 Z67 65)⟩,Z979,Z1608,Z2604⟩,⟨⟨(R Z352 u69 69),Z3824,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1145 21),Z1845,Z2791⟩,⟨⟨Z556,Z4053,Z556,Z556⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2032,(R u121 Z2937 121)⟩,⟨Z780,Z1507,(R u46 (R u42 Z2342 42) 46),(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3604,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1013 u28 28) u148 148),Z1657,Z2645⟩,⟨⟨Z401,Z3910,Z401,Z401⟩,Z1190,(R u101 Z1889 101),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z654,Z4106,Z654,Z654⟩,Z1358,Z2055,(R u57 Z3014 57)⟩,⟨Z813,Z1530,Z2412,Z3351⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3651,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1060 85),Z1770,(R u60 Z2662 60)⟩,⟨⟨(R u65 Z447 65),Z3944,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1217,(R u101 Z1941 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z702,Z4152,Z702,Z702⟩,Z1392,Z2170,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z906 u17 17),Z1549,(R u46 Z2450 46),Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3493,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,(R u127 Z1586 127),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z308,Z3765,Z308,Z308⟩,(R u85 Z1112 85),(R Z1813 u97 97),Z2753⟩,⟨⟨Z525,Z4022,Z525,Z525⟩,(R Z1256 u17 17),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨(R Z745 u143 143),(R u85 Z1475 85),Z2276,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z983 u81 81),(R (R Z1627 u28 28) u160 160),Z2613⟩,⟨⟨Z363,Z3866,Z363,Z363⟩,(R u85 Z1159 85),Z1854,Z2795⟩,⟨⟨(R Z560 u76 76),Z4058,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1325,Z2042,(R u121 Z2941 121)⟩,⟨Z787,Z1514,(R u46 Z2353 46),Z3310⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3611,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1024,(R u42 Z1726 42),(R u60 Z2649 60)⟩,⟨⟨Z405,(R (R Z3922 u12 12) u76 76),Z405,Z405⟩,Z1195,Z1905,Z2839⟩,⟨⟨(R Z666 u69 69),Z4124,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1365 u28 28) u155 155),Z2064,(R u127 (R u121 Z3038 121) 127)⟩,⟨Z823,Z1537,(R u127 Z2416 127),Z3372⟩⟩,⟨⟨⟨Z179,Z3666,Z179,Z179⟩,Z1076,Z1774,Z2666⟩,⟨⟨Z465,Z3951,Z465,Z465⟩,Z1221,(R u37 Z1960 37),Z2887⟩,⟨(R Z720 u110 110),Z1425,(R (R Z2193 u44 44) u171 171),(R u46 Z3168 46)⟩,⟨Z922,Z1554,Z2480,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z959 u17 17),(R u127 Z1592 127),Z2579⟩,⟨⟨Z332,Z3810,Z332,Z332⟩,(R u21 Z1131 21),Z1819,Z2767⟩,⟨⟨Z531,Z4035,Z531,Z531⟩,(R u121 Z1274 121),Z2017,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z753,(R u85 Z1488 85),(R u101 Z2320 101),(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,(R u1 Z91 1),(R u1 Z91 1)⟩,Z990,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2619 u179 179)⟩,⟨⟨Z373,Z3872,Z373,Z373⟩,(R u85 Z1169 85),Z1866,Z2799⟩,⟨⟨Z634,Z4069,Z634,Z634⟩,Z1337,Z2046,(R u121 Z2945 121)⟩,⟨(R Z798 u12 12),Z1518,Z2389,Z3319⟩⟩,⟨⟨⟨Z139,Z3633,Z139,Z139⟩,Z1038,(R Z1735 u33 33),Z2653⟩,⟨⟨(R u1 Z414 1),(R (R Z3928 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1200,(R u37 Z1911 37),(R u127 Z2850 127)⟩,⟨⟨(R u46 Z678 46),Z4133,(R u46 Z678 46),(R u46 Z678 46)⟩,Z1375,(R u57 Z2080 57),Z3105⟩,⟨Z894,Z1541,(R u127 Z2424 127),Z3384⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3690,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u21 Z1081 21),Z1785,Z2677⟩,⟨⟨(R u42 Z477 42),Z3959,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1225,(R u37 Z1970 37),Z2897⟩,⟨Z724,(R (R Z1446 u76 76) u124 124),Z2211,Z3199⟩,⟨Z926,Z1561,(R Z2485 u110 110),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z934 u81 81),(R Z1577 u63 63),(R u121 Z2516 121)⟩,⟨⟨Z287,Z3746,Z287,Z287⟩,(R u85 Z1103 85),Z1797,Z2686⟩,⟨⟨Z502,Z3971,Z502,Z502⟩,Z1235,(R u101 Z1985 101),Z2909⟩,⟨Z731,(R u21 Z1456 21),Z2220,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R u127 Z1599 127),Z2592⟩,⟨⟨Z343,Z3820,Z343,Z343⟩,(R u21 Z1142 21),(R (R Z1842 u44 44) u164 164),(R Z2777 u53 53)⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,Z1294,Z2029,(R u121 Z2934 121)⟩,⟨Z774,Z1503,(R u46 (R u42 Z2336 42) 46),(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3601,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1001,Z1654,Z2641⟩,⟨⟨Z384,Z3906,Z384,Z384⟩,Z1187,(R u37 Z1875 37),Z2812⟩,⟨⟨Z647,Z4077,Z647,Z647⟩,Z1352,Z2052,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z806,Z1526,(R Z2408 u63 63),Z3326⟩⟩,⟨⟨⟨Z157,Z3644,Z157,Z157⟩,(R u21 Z1046 21),(R (R Z1762 u97 97) u106 106),Z2659⟩,⟨⟨(R u65 Z441 65),(R (R Z3936 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,(R u101 Z1935 101),Z2863⟩,⟨⟨(R u46 Z690 46),Z4144,(R u46 Z690 46),(R u46 Z690 46)⟩,Z1389,(R u46 (R u42 Z2124 42) 46),(R u121 Z3137 121)⟩,⟨Z901,Z1546,(R u46 Z2437 46),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,(R u127 Z1583 127),Z2548⟩,⟨⟨Z292,Z3754,Z292,Z292⟩,(R u85 Z1108 85),Z1801,(R Z2697 u124 124)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3977,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u57 Z1248 57),(R u101 Z1996 101),(R u57 Z2921 57)⟩,⟨Z740,(R u21 Z1464 21),(R (R (R Z2272 u76 76) u106 106) u124 124),(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R u65 Z68 65),(R u65 Z68 65)⟩,Z980,Z1609,Z2606⟩,⟨⟨Z354,Z3825,Z354,Z354⟩,(R Z1154 u151 151),Z1848,Z2792⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2033,(R u121 Z2938 121)⟩,⟨Z781,Z1511,(R u46 (R u42 Z2346 42) 46),Z3304⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3608,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1014 u28 28) u148 148),Z1658,Z2646⟩,⟨⟨Z402,Z3911,Z402,Z402⟩,Z1191,(R u101 Z1891 101),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z657,Z4107,Z657,Z657⟩,(R (R Z1362 u28 28) u155 155),Z2056,(R u57 Z3015 57)⟩,⟨Z817,Z1532,Z2413,Z3352⟩⟩,⟨⟨⟨Z173,Z3661,Z173,Z173⟩,(R u85 Z1062 85),Z1771,Z2663⟩,⟨⟨(R u65 Z450 65),Z3945,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,(R Z1957 u110 110),(R Z2882 u184 184)⟩,⟨⟨Z703,Z4163,Z703,Z703⟩,Z1393,Z2188,(R u121 Z3150 121)⟩,⟨(R Z908 u17 17),Z1550,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,(R u127 Z1588 127),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z323 u5 5),Z3769,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1128,(R Z1814 u97 97),Z2764⟩,⟨⟨Z528,Z4026,Z528,Z528⟩,(R u121 Z1265 121),Z2009,(R u57 Z2926 57)⟩,⟨(R Z748 u143 143),(R u85 Z1481 85),(R u46 (R u37 Z2278 37) 46),(R u127 Z3258 127)⟩⟩,⟨⟨⟨Z87,Z3548,Z87,Z87⟩,(R Z985 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2615 u179 179)⟩,⟨⟨Z364,Z3868,Z364,Z364⟩,(R u85 Z1166 85),Z1859,Z2796⟩,⟨⟨Z619,Z4061,Z619,Z619⟩,Z1326,Z2043,(R u121 Z2942 121)⟩,⟨Z792,Z1515,Z2382,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3612,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1026,(R u42 Z1727 42),Z2650⟩,⟨⟨Z406,(R (R Z3923 u12 12) u76 76),Z406,Z406⟩,Z1196,(R u46 (R u37 Z1907 37) 46),(R u127 Z2840 127)⟩,⟨⟨(R Z668 u69 69),Z4125,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1366 u28 28) u155 155),(R u57 (R u42 Z2067 42) 57),(R u121 Z3039 121)⟩,⟨(R Z824 u76 76),Z1538,(R u127 Z2418 127),Z3375⟩⟩,⟨⟨⟨Z180,Z3668,Z180,Z180⟩,(R u21 Z1077 21),Z1775,(R u60 Z2667 60)⟩,⟨⟨(R u42 Z466 42),Z3953,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1222,(R u37 Z1961 37),Z2888⟩,⟨(R Z721 u110 110),Z1431,(R (R Z2194 u44 44) u171 171),(R u46 Z3178 46)⟩,⟨Z923,Z1556,(R Z2482 u110 110),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z962 u17 17),(R u127 Z1595 127),Z2588⟩,⟨⟨Z333,Z3811,Z333,Z333⟩,(R u21 Z1132 21),Z1822,Z2768⟩,⟨⟨Z532,Z4038,Z532,Z532⟩,(R u121 Z1277 121),Z2019,(R u121 Z2930 121)⟩,⟨Z756,(R u85 Z1493 85),(R u101 Z2322 101),(R u127 Z3262 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,(R u1 Z92 1),(R u1 Z92 1)⟩,Z992,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2626⟩,⟨⟨(R Z375 u136 136),(R (R Z3895 u12 12) u76 76),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1170 85),Z1867,(R Z2802 u117 117)⟩,⟨⟨(R Z640 u5 5),Z4070,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1338,Z2048,(R u121 Z2977 121)⟩,⟨(R Z799 u12 12),Z1519,Z2391,Z3321⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,Z1039,Z1750,Z2654⟩,⟨⟨(R u1 Z417 1),(R (R Z3930 u12 12) u76 76),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1201,(R u46 (R u37 Z1913 37) 46),Z2851⟩,⟨⟨(R u46 Z681 46),Z4134,(R u46 Z681 46),(R u46 Z681 46)⟩,Z1376,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨Z896,Z1542,(R u127 Z2425 127),Z3385⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3694,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u21 Z1083 21),(R Z1787 u33 33),Z2679⟩,⟨⟨(R u42 Z478 42),Z3964,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1226,(R u37 Z1971 37),Z2901⟩,⟨Z725,Z1447,Z2214,(R Z3205 u110 110)⟩,⟨Z927,Z1565,Z2486,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3471,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z936,(R Z1578 u63 63),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z288,Z3747,Z288,Z288⟩,(R u85 Z1104 85),Z1798,Z2689⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3972,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u57 Z1239 57),(R u101 Z1987 101),Z2910⟩,⟨Z733,(R u21 Z1458 21),Z2221,(R Z3210 u110 110)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,Z1600,Z2593⟩,⟨⟨(R Z347 u69 69),Z3822,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1143 21),(R (R Z1843 u44 44) u164 164),(R Z2778 u53 53)⟩,⟨⟨Z554,Z4048,Z554,Z554⟩,Z1296,Z2030,(R u121 Z2935 121)⟩,⟨Z775,Z1504,(R u46 (R u42 Z2340 42) 46),(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1002,Z1655,Z2642⟩,⟨⟨Z396,Z3908,Z396,Z396⟩,Z1188,(R u37 Z1879 37),Z2813⟩,⟨⟨Z648,Z4104,Z648,Z648⟩,Z1353,Z2053,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z807,Z1527,Z2409,Z3327⟩⟩,⟨⟨⟨Z160,Z3645,Z160,Z160⟩,(R u21 Z1050 21),(R (R Z1763 u97 97) u106 106),Z2660⟩,⟨⟨(R u65 Z443 65),(R (R Z3938 u12 12) u76 76),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,(R u101 Z1937 101),Z2875⟩,⟨⟨(R Z692 u142 142),Z4146,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1390,(R u46 (R u42 Z2135 42) 46),(R u121 Z3138 121)⟩,⟨Z903,Z1547,(R u46 Z2439 46),Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3489,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z944,Z1584,Z2551⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,(R u85 Z1109 85),Z1808,(R Z2698 u124 124)⟩,⟨⟨Z512,Z3979,Z512,Z512⟩,(R u57 Z1251 57),(R u101 Z1997 101),(R u57 Z2922 57)⟩,⟨Z741,(R u21 Z1467 21),(R (R (R Z2273 u76 76) u106 106) u124 124),(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,Z1614,Z2607⟩,⟨⟨Z359,Z3854,Z359,Z359⟩,(R u85 Z1156 85),Z1849,Z2793⟩,⟨⟨Z558,Z4056,Z558,Z558⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2034,(R u121 Z2939 121)⟩,⟨Z785,Z1512,(R u46 (R u42 Z2347 42) 46),Z3305⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3609,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1015 u28 28) u148 148),Z1712,Z2647⟩,⟨⟨Z403,(R (R Z3918 u12 12) u76 76),Z403,Z403⟩,Z1193,(R u101 Z1895 101),(R u127 Z2837 127)⟩,⟨⟨Z660,Z4110,Z660,Z660⟩,(R (R Z1363 u28 28) u155 155),Z2057,(R u127 (R u121 Z3036 121) 127)⟩,⟨Z818,Z1533,(R u127 Z2414 127),Z3353⟩⟩,⟨⟨⟨Z174,Z3663,Z174,Z174⟩,(R u85 Z1066 85),Z1772,(R u60 Z2664 60)⟩,⟨⟨Z455,Z3946,Z455,Z455⟩,Z1219,Z1958,(R (R Z2884 u64 64) u184 184)⟩,⟨Z718,Z1421,(R (R Z2191 u44 44) u171 171),Z3158⟩,⟨Z920,Z1552,Z2467,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3496,(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,(R u127 Z1589 127),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z326 u5 5),Z3773,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1129,(R Z1815 u97 97),Z2765⟩,⟨⟨Z529,Z4027,Z529,Z529⟩,(R u121 Z1268 121),Z2011,(R u57 Z2927 57)⟩,⟨Z751,(R u85 Z1482 85),(R u46 (R u37 Z2284 37) 46),(R u127 Z3259 127)⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,(R Z988 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2616 u179 179)⟩,⟨⟨Z370,Z3870,Z370,Z370⟩,(R u85 Z1167 85),Z1861,Z2797⟩,⟨⟨Z621,Z4063,Z621,Z621⟩,Z1335,Z2044,(R u121 Z2943 121)⟩,⟨Z793,Z1516,Z2383,Z3317⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1036,(R u42 Z1729 42),Z2651⟩,⟨⟨(R u1 Z408 1),(R (R Z3924 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,(R u37 Z1908 37),(R u127 Z2841 127)⟩,⟨⟨(R Z670 u69 69),Z4126,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1372,(R u57 (R u42 Z2070 42) 57),(R u121 Z3040 121)⟩,⟨(R Z825 u76 76),Z1539,(R u127 Z2420 127),Z3376⟩⟩,⟨⟨⟨Z183,Z3670,Z183,Z183⟩,(R u21 Z1078 21),Z1782,Z2674⟩,⟨⟨(R u42 Z469 42),Z3954,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1223,(R u37 Z1962 37),Z2889⟩,⟨(R Z722 u110 110),(R (R Z1444 u76 76) u124 124),(R (R Z2195 u44 44) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z924,Z1558,(R Z2483 u110 110),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3503,(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,Z1596,Z2589⟩,⟨⟨Z334,Z3813,Z334,Z334⟩,(R u21 Z1133 21),Z1825,Z2771⟩,⟨⟨(R Z533 u12 12),Z4041,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u121 Z1280 121),Z2023,(R u121 Z2931 121)⟩,⟨Z761,Z1496,(R Z2325 u110 110),(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3560,(R u1 Z101 1),(R u1 Z101 1)⟩,Z993,Z1634,Z2627⟩,⟨⟨(R Z376 u136 136),Z3896,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1171 85),Z1868,(R Z2803 u117 117)⟩,⟨⟨(R Z642 u5 5),Z4071,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1339,Z2049,(R u121 Z2979 121)⟩,⟨(R Z800 u12 12),Z1521,Z2395,Z3322⟩⟩,⟨⟨⟨Z147,Z3637,Z147,Z147⟩,Z1040,Z1754,(R u60 Z2655 60)⟩,⟨⟨(R u1 Z420 1),(R (R Z3931 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1202,(R u46 (R u37 Z1914 37) 46),(R u127 Z2852 127)⟩,⟨⟨Z683,Z4137,Z683,Z683⟩,Z1381,(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨Z897,Z1543,(R u127 Z2427 127),Z3388⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3696,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1084 21),(R Z1788 u33 33),Z2680⟩,⟨⟨(R u42 Z479 42),Z3965,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1227,(R u37 Z1972 37),Z2906⟩,⟨Z728,(R u21 Z1449 21),Z2217,Z3206⟩,⟨Z928,Z1570,Z2488,Z3447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
